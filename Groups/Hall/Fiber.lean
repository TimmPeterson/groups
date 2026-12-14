import Groups.Hall.GroupRing
import Mathlib.Algebra.Module.Projective
import Mathlib.GroupTheory.Solvable

/-!
The group of pairs (a,v) with d v = a - 1. Its second projection is a
crossed homomorphism, and its values generate the whole module additively
when d maps onto the augmentation ideal.
-/

namespace Hall

open scoped MonoidAlgebra
noncomputable section

variable {A M : Type*} [CommGroup A] [AddCommGroup M] [Module ℤ[A] M]

@[ext] structure Fiber (d : M →ₗ[ℤ[A]] ℤ[A]) where
  a : A
  v : M
  compat : d v = delta a

namespace Fiber

variable {d : M →ₗ[ℤ[A]] ℤ[A]}

instance : One (Fiber d) := ⟨⟨1,0,by simp⟩⟩
instance : Mul (Fiber d) := ⟨fun g h => ⟨g.a * h.a, g.v + t g.a • h.v, by
  rw [map_add, map_smul, g.compat, h.compat, smul_eq_mul, delta_mul]⟩⟩
instance : Inv (Fiber d) := ⟨fun g => ⟨g.a⁻¹, -(t g.a⁻¹ • g.v), by
  rw [map_neg, map_smul, g.compat, smul_eq_mul, delta_inv]⟩⟩

@[simp] lemma one_a : (1 : Fiber d).a = 1 := rfl
@[simp] lemma one_v : (1 : Fiber d).v = 0 := rfl
@[simp] lemma mul_a (g h : Fiber d) : (g * h).a = g.a * h.a := rfl
@[simp] lemma mul_v (g h : Fiber d) : (g * h).v = g.v + t g.a • h.v := rfl
@[simp] lemma inv_a (g : Fiber d) : g⁻¹.a = g.a⁻¹ := rfl
@[simp] lemma inv_v (g : Fiber d) : g⁻¹.v = -(t g.a⁻¹ • g.v) := rfl

instance : Group (Fiber d) where
  mul_assoc g h k := by ext <;> simp [mul_assoc, add_assoc, mul_smul, smul_add]
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by ext <;> simp

variable (d) in
def proj : Fiber d →* A := MonoidHom.mk' Fiber.a fun _ _ => rfl

@[simp] lemma proj_apply (g : Fiber d) : proj d g = g.a := rfl

instance : IsMulCommutative (commutator (Fiber d)) := by
  have ha (g : Fiber d) (hg : g ∈ commutator (Fiber d)) : g.a = 1 :=
    Abelianization.commutator_subset_ker (proj d) hg
  rw [← Subgroup.le_centralizer_iff_isMulCommutative]
  intro g hg
  apply Subgroup.mem_centralizer_iff.mpr
  intro h hh
  ext <;> simp [ha g hg, ha h hh, add_comm]

lemma proj_surjective (hs : ∀ a, ∃ v, d v = delta a) : Function.Surjective (proj d) := by
  intro a
  obtain ⟨v,hv⟩ := hs a
  exact ⟨⟨a,v,hv⟩, rfl⟩

lemma additive_induction (hs : ∀ a, ∃ v, d v = delta a) (ha : ∀ v, aug (d v) = 0)
    {P : M → Prop} (onPair : ∀ g : Fiber d, P g.v)
    (add : ∀ x y, P x → P y → P (x+y)) (neg : ∀ x, P x → P (-x)) (v : M) : P v := by
  choose w hw using hs
  have he (r : ℤ[A]) : P (extend w r) ∧ d (extend w r) = extend delta r := by
    induction r using ring_induction with
    | zero => rw [map_zero, map_zero, map_zero]; exact ⟨onPair 1, rfl⟩
    | basis a =>
      rw [extend_t, extend_t]
      exact ⟨onPair ⟨a,w a,hw a⟩, hw a⟩
    | add x y hx hy =>
      rw [map_add, map_add, map_add, hx.2, hy.2]
      exact ⟨add _ _ hx.1 hy.1, rfl⟩
    | neg x hx =>
      rw [map_neg, map_neg, map_neg, hx.2]
      exact ⟨neg _ hx.1, rfl⟩
  have hk : d (v - extend w (d v)) = delta 1 := by
    rw [map_sub, (he _).2, extend_delta_self, ha, zero_smul, sub_zero, sub_self, delta_one]
  simpa only [sub_add_cancel] using add _ _ (onPair ⟨1,_,hk⟩) (he (d v)).1

end Fiber
end
end Hall
