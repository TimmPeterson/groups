import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finitely supported functionals on free left modules

The coefficients of a row multiply on the right. Keeping rows as finitely
supported functions will make the transfinite choice of disjoint rows explicit.
-/

noncomputable section
namespace ZFModule

variable {R S I : Type*} [Ring R] [Ring S]

/-- Evaluation against a finitely supported family of coefficients. -/
def row (f : I →₀ R) : (I →₀ R) →ₗ[R] R := Finsupp.linearCombination R (fun i => f i)

lemma row_apply (f x : I →₀ R) : row f x = ∑ i ∈ x.support, x i * f i := rfl

@[simp] lemma row_single (f : I →₀ R) (i : I) (r : R) :
    row f (Finsupp.single i r) = r * f i := Finsupp.linearCombination_single R r i

lemma row_zero {f x : I →₀ R} (h : ∀ i ∈ x.support, f i = 0) : row f x = 0 := by
  rw [row_apply]
  exact Finset.sum_eq_zero fun i hi => by rw [h i hi, mul_zero]

lemma row_adjust (f h x : I →₀ R) (r : R) :
    row (f + h.mapRange (· * r) (zero_mul r)) x = row f x + row h x * r := by
  simp only [row_apply, Finsupp.add_apply, Finsupp.mapRange_apply, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc]

/-- Only the values of a functional at coordinates in the support of `x`
need to be lifted. A prescribed set of zero values remains zero. -/
theorem lift_row {σ : R →+* S} (A : Set I) (x : I →₀ R) (f : (I →₀ R) →ₛₗ[σ] S)
    (hf : ∀ i ∈ A, f (Finsupp.single i 1) = 0) (hx : f x = 1) (n : ℕ)
    (hl : ∀ i ∈ x.support, ∃ r : R, σ r = n • f (Finsupp.single i 1)) :
    ∃ t : I →₀ R, (∀ i ∈ A, t i = 0) ∧ σ (row t x) = n := by
  classical
  have chooseEntry (i) : ∃ r : R, (i ∉ x.support → r = 0) ∧ (i ∈ A → r = 0) ∧
      (i ∈ x.support → σ r = n • f (Finsupp.single i 1)) := by
    by_cases hi : i ∈ A
    · exact ⟨0, by simp [hf i hi]⟩
    by_cases h : i ∈ x.support
    · obtain ⟨r, hr⟩ := hl i h
      exact ⟨r, by simp [hi, h, hr]⟩
    · exact ⟨0, by simp [h]⟩
  choose t ht htA htσ using chooseEntry
  let T := Finsupp.onFinset x.support t (fun i h => by_contra (fun he => h (ht i he)))
  refine ⟨T, htA, ?_⟩
  have e : (∑ i ∈ x.support, σ (x i) * f (Finsupp.single i 1)) = f x := by
    calc
      _ = ∑ i ∈ x.support, f (Finsupp.single i (x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_eq_mul, ← LinearMap.map_smulₛₗ, Finsupp.smul_single, smul_eq_mul, mul_one]
      _ = f x := by rw [← map_sum]; exact congrArg f (Finsupp.sum_single x)
  calc
    σ (row T x) = n • ∑ i ∈ x.support, σ (x i) * f (Finsupp.single i 1) := by
      rw [row_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      change σ (x i * t i) = _
      rw [map_mul, htσ i hi, mul_smul_comm]
    _ = n := by rw [e, hx, nsmul_eq_mul, mul_one]

end ZFModule
