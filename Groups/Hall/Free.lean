import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
The quotient by the second derived subgroup and its universal property.
-/

universe u

/-- A free metabelian group is a quotient of a free group by its second
derived subgroup, up to isomorphism. -/
def IsFreeMetabelian (G : Type u) [Group G] : Prop :=
  ∃ X : Type u, Nonempty (G ≃* (FreeGroup X ⧸ derivedSeries (FreeGroup X) 2))

namespace Hall

noncomputable section

lemma metabelian_iff (G : Type*) [Group G] :
    derivedSeries G 2 = ⊥ ↔ IsMulCommutative (commutator G) := by
  change ⁅commutator G, commutator G⁆ = ⊥ ↔ _
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer,
    Subgroup.le_centralizer_iff_isMulCommutative]

lemma metabelian_image {G H : Type*} [Group G] [Group H]
    [IsMulCommutative (commutator G)] {f : G →* H} (hf : Function.Surjective f) :
    IsMulCommutative (commutator H) := by
  rw [← metabelian_iff, ← map_derivedSeries_eq hf, (metabelian_iff G).mpr inferInstance,
    Subgroup.map_bot]

lemma metabelian_subgroup {G : Type*} [Group G] [IsMulCommutative (commutator G)]
    (K : Subgroup G) : IsMulCommutative (commutator K) := by
  rw [← metabelian_iff, ← Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective]
  exact eq_bot_iff.mpr ((map_derivedSeries_le_derivedSeries K.subtype 2).trans
    ((metabelian_iff G).mpr inferInstance).le)

abbrev FreeMeta (X : Type*) := FreeGroup X ⧸ derivedSeries (FreeGroup X) 2

instance freeMeta_metabelian (X : Type*) : IsMulCommutative (commutator (FreeMeta X)) := by
  rw [← metabelian_iff, ← map_derivedSeries_eq
    (QuotientGroup.mk'_surjective (derivedSeries (FreeGroup X) 2)), Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']

namespace FreeMeta

variable {X G : Type*} [Group G]

def basis (x : X) : FreeMeta X := QuotientGroup.mk (FreeGroup.of x)

def lift [IsMulCommutative (commutator G)] (f : X → G) : FreeMeta X →* G :=
  QuotientGroup.lift _ (FreeGroup.lift f) <| (Subgroup.map_eq_bot_iff _).mp <|
    eq_bot_iff.mpr ((map_derivedSeries_le_derivedSeries _ 2).trans
      ((metabelian_iff G).mpr inferInstance).le)

@[simp] lemma lift_basis [IsMulCommutative (commutator G)] (f : X → G) (x : X) :
    lift f (basis x) = f x := FreeGroup.lift_apply_of

theorem induction {P : FreeMeta X → Prop} (x : FreeMeta X) (one : P 1)
    (gen : ∀ i, P (basis i)) (inv : ∀ a, P a → P a⁻¹)
    (mul : ∀ a b, P a → P b → P (a*b)) : P x := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    induction x using FreeGroup.induction_on with
    | C1 => exact one
    | of i => exact gen i
    | inv_of i hi => exact inv _ hi
    | mul a b ha hb => exact mul _ _ ha hb

theorem hom_ext {f g : FreeMeta X →* G} (h : ∀ i, f (basis i) = g (basis i)) : f = g := by
  apply MonoidHom.ext
  intro x
  induction x using FreeMeta.induction with
  | one => simp
  | gen i => exact h i
  | inv a ha => rw [map_inv, map_inv, ha]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]

end FreeMeta
end
end Hall
