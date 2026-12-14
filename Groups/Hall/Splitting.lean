import Groups.Hall.Wreath
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
For our group the kernel of the first projection is the commutator subgroup.
In a metabelian cover choose a lift of the free abelian quotient on
abelianizations. Restricting the cover over this lift makes its kernel over
the lattice abelian, without losing surjectivity.
-/

namespace Hall

open scoped MonoidAlgebra
noncomputable section

lemma map_commutator_surj {H G : Type*} [Group H] [Group G] {q : H →* G}
    (hq : Function.Surjective q) : (commutator H).map q = commutator G := by
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hq, commutator_def]

private lemma compatible_lift {I H : Type*} [Group H]
    (π : H →* BaseGroup I) (hπ : Function.Surjective π) :
    ∃ γ : BaseGroup I →* Abelianization H, ∀ a, ∃ h, π h = a ∧ Abelianization.of h = γ a := by
  choose s hs using hπ
  let γ := abLift fun i : I => Abelianization.of (s (gen i))
  have hg (a) : Abelianization.lift π (γ a) = a := by
    induction a using base_induction with
    | one => simp
    | basis i => simp [γ, hs]
    | inv a ha => rw [map_inv, map_inv, ha]
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  refine ⟨γ, fun a => ?_⟩
  have ho : Function.Surjective (Abelianization.of : H →* Abelianization H) :=
    QuotientGroup.mk'_surjective (commutator H)
  obtain ⟨h,hh⟩ := ho (γ a)
  exact ⟨h, by rw [← Abelianization.lift_apply_of π h, hh, hg], hh⟩

namespace Fiber

variable {I M : Type} [AddCommGroup M] [Module ℤ[BaseGroup I] M]
  [Module.Projective ℤ[BaseGroup I] M] {d : M →ₗ[ℤ[BaseGroup I]] ℤ[BaseGroup I]}
  (hs : ∀ a, ∃ v, d v = delta a) (ha : ∀ v, aug (d v) = 0)
  (hk : ∀ {B : Type} [AddCommGroup B] (f : M →+ B),
    (∀ a : BaseGroup I, ∀ v, f (t a • v) = f v) → ∀ v, d v = 0 → f v = 0)

include hs ha hk

local notation "G" => Fiber d

/-- The kernel calculation uses the coinvariants with values in Gᵃᵇ. -/
theorem mem_commutator {g : G} (hg : g.a = 1) : g ∈ commutator G := by
  let B := Additive (Abelianization G)
  letI : Module ℤ[BaseGroup I] B := Module.compHom B (aug (A := BaseGroup I)).toRingHom
  have hinv (a : BaseGroup I) (x : B) : t a • x = x := by
    change aug (t a) • x = x
    rw [aug_t, one_zsmul]
  let z (x : G) : B := Additive.ofMul (Abelianization.of x)
  have hz (x y : G) : z (x*y) = z x + t x.a • z y := by
    rw [hinv]
    exact congrArg Additive.ofMul (map_mul Abelianization.of x y)
  obtain ⟨F,hF⟩ := Fiber.linear_extension hs ha z hz
  have he : F g.v = 0 := hk F.toAddMonoidHom
    (fun a v => (F.map_smul (t a) v).trans (hinv a _)) g.v
    (by rw [g.compat, hg, delta_one])
  rw [hF] at he
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  exact congrArg Additive.toMul he

/-- Every surjective homomorphism to G from a metabelian group splits. -/
theorem split_cover {N : Type*} [Group N] [IsMulCommutative (commutator N)]
    (q : N →* G) (hq : Function.Surjective q) : ∃ j : G →* N, ∀ g, q (j g) = g := by
  let π := (Fiber.proj d).comp q
  obtain ⟨γ,hγ⟩ := compatible_lift π ((Fiber.proj_surjective hs).comp hq)
  let H := Abelianization.of.eqLocus (γ.comp π)
  let r := q.comp H.subtype
  have hr : Function.Surjective r := by
    intro g
    obtain ⟨x,hx,hx'⟩ := hγ g.a
    have hc : g * (q x)⁻¹ ∈ commutator G := by
      apply mem_commutator hs ha hk
      change g.a * (π x)⁻¹ = 1
      rw [hx, mul_inv_cancel]
    rw [← map_commutator_surj hq] at hc
    obtain ⟨y,hy,hy'⟩ := Subgroup.mem_map.mp hc
    have hyx : q (y*x) = g := by rw [map_mul, hy', inv_mul_cancel_right]
    refine ⟨⟨y*x, ?_⟩, hyx⟩
    change Abelianization.of (y*x) = γ ((q (y*x)).a)
    rw [← Abelianization.ker_of, MonoidHom.mem_ker] at hy
    rw [hyx, map_mul, hy, hx', one_mul]
  let p := (Fiber.proj d).comp r
  have hker (h : H) (hh : h ∈ p.ker) : h.val ∈ commutator N := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    have he : Abelianization.of h.val = γ (π h.val) := h.property
    change π h.val = 1 at hh
    rw [he, hh, map_one]
  have hc : IsMulCommutative p.ker := by
    rw [← Subgroup.le_centralizer_iff_isMulCommutative]
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    exact Subtype.ext ((commutator N).mul_comm_of_mem_isMulCommutative (hker y hy) (hker x hx))
  obtain ⟨j,hj⟩ := Fiber.split_abelian hs ha r hr hc
  exact ⟨H.subtype.comp j, hj⟩

end Fiber
end
end Hall
