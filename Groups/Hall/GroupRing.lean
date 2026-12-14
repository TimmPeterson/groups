import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
Basic operations on the integral group ring. In particular, summing with
a function on the group uses its additive extension from the monomials.
-/

namespace Hall

open scoped MonoidAlgebra
noncomputable section

variable {A : Type*} [CommGroup A]

def t (a : A) : ℤ[A] := MonoidAlgebra.of ℤ A a
def delta (a : A) : ℤ[A] := t a - 1
def aug : ℤ[A] →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ A 1

@[simp] lemma t_one : t (1 : A) = 1 := map_one _
@[simp] lemma t_mul (a b : A) : t (a * b) = t a * t b := map_mul _ _ _
@[simp] lemma aug_t (a : A) : aug (t a) = 1 := MonoidAlgebra.lift_of _ _
@[simp] lemma aug_delta (a : A) : aug (delta a) = 0 := by simp [delta]
@[simp] lemma delta_one : delta (1 : A) = 0 := by simp [delta]

lemma delta_mul (a b : A) : delta (a * b) = delta a + t a * delta b := by
  simp only [delta, t_mul]
  ring

lemma delta_inv (a : A) : delta a⁻¹ = -(t a⁻¹ * delta a) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← delta_mul, inv_mul_cancel, delta_one]

lemma ring_induction {P : ℤ[A] → Prop} (x : ℤ[A]) (zero : P 0) (basis : ∀ a, P (t a))
    (add : ∀ a b, P a → P b → P (a + b)) (neg : ∀ a, P a → P (-a)) : P x := by
  refine MonoidAlgebra.induction_linear x zero add ?_
  intro a n
  induction n using Int.induction_on with
  | zero => rwa [MonoidAlgebra.single_zero]
  | succ n ih => rw [MonoidAlgebra.single_add]; exact add _ _ ih (basis a)
  | pred n ih =>
    rw [sub_eq_add_neg, MonoidAlgebra.single_add, MonoidAlgebra.single_neg _ 1]
    exact add _ _ ih (neg _ (basis a))

variable {B : Type*} [AddCommGroup B]

/-- Additive extension to the group ring. -/
def extend (w : A → B) : ℤ[A] →+ B :=
  (Finsupp.liftAddHom fun a => zmultiplesHom B (w a)).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap.toAddMonoidHom

@[simp] lemma extend_t (w : A → B) (a : A) : extend w (t a) = w a := by
  change Finsupp.liftAddHom (fun a => zmultiplesHom B (w a)) (Finsupp.single a 1) = _
  rw [Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

@[simp] lemma extend_one (w : A → B) : extend w 1 = w 1 := by
  simpa only [t_one] using extend_t w 1

lemma extend_delta (w : A → B) (a : A) : extend w (delta a) = w a - w 1 := by
  simp [delta]

lemma extend_delta_self (r : ℤ[A]) : extend delta r = r - aug r • (1 : ℤ[A]) := by
  induction r using ring_induction with
  | zero => simp
  | basis a => simp [delta]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul, sub_add_sub_comm]
  | neg x hx => rw [map_neg, hx, map_neg, neg_smul, neg_sub_neg, neg_sub]

lemma extend_delta_mul (f : A → B) (hf : ∀ a b, f (a * b) = f a + f b) (a : A) (r : ℤ[A]) :
    extend f (r * delta a) = aug r • f a := by
  induction r using ring_induction with
  | zero => simp
  | basis b => simp [delta, mul_sub, ← t_mul, hf]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_smul]
  | neg x hx => rw [neg_mul, map_neg, hx, map_neg, neg_smul]

lemma invariant_smul {M : Type*} [AddCommGroup M] [Module ℤ[A] M]
    (f : M →+ B) (hf : ∀ a : A, ∀ v, f (t a • v) = f v) (r : ℤ[A]) (v : M) :
    f (r • v) = aug r • f v := by
  induction r using ring_induction with
  | zero => simp
  | basis a => simp [hf]
  | add x y hx hy => rw [add_smul, map_add, hx, hy, map_add, add_smul]
  | neg x hx => rw [neg_smul, map_neg, map_neg, neg_smul, hx]

/-- The free abelian group on I, written multiplicatively. -/
abbrev BaseGroup (I : Type*) := Multiplicative (FreeAbelianGroup I)

variable {I : Type*}
def gen (i : I) : BaseGroup I := Multiplicative.ofAdd (FreeAbelianGroup.of i)

def abLift {C : Type*} [CommGroup C] (f : I → C) : BaseGroup I →* C :=
  AddMonoidHom.toMultiplicative (FreeAbelianGroup.lift (fun i => Additive.ofMul (f i)))

@[simp] lemma abLift_gen {C : Type*} [CommGroup C] (f : I → C) (i : I) :
    abLift f (gen i) = f i :=
  congrArg Additive.toMul (FreeAbelianGroup.lift_apply_of (fun i => Additive.ofMul (f i)) i)

lemma base_induction {P : BaseGroup I → Prop} (x : BaseGroup I) (one : P 1)
    (basis : ∀ i, P (gen i)) (inv : ∀ a, P a → P a⁻¹)
    (mul : ∀ a b, P a → P b → P (a * b)) : P x := by
  exact FreeAbelianGroup.induction_on (motive := fun a => P (Multiplicative.ofAdd a))
    x.toAdd one basis (fun i => inv (gen i)) (fun a b => mul _ _)

end
end Hall
