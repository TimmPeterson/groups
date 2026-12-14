import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Changing the coefficient ring

We use the coefficient maps on the ambient free module. In particular,
a lift of a rational vector in a span is obtained after multiplication
by a single positive integer.
-/

noncomputable section
namespace ZFModule

open Submodule
open scoped MonoidAlgebra

variable {F I : Type*} [Group F]

/-- Apply the canonical map out of the integers coefficient by coefficient. -/
def castCoeff (k : Type*) [Ring k] : ℤ[F] →+* k[F] :=
  MonoidAlgebra.mapRingHom F (Int.castRingHom k)

/-- Change coefficients in a free module, keeping the same indices. -/
def castVec (k : Type*) [Ring k] : (I →₀ ℤ[F]) →ₛₗ[castCoeff (F := F) k] (I →₀ k[F]) :=
  Finsupp.mapRange.linearMap (castCoeff (F := F) k).toSemilinearMap

variable (k : Type*) [Ring k]

@[simp] lemma castCoeff_apply (x : ℤ[F]) (g : F) : castCoeff k x g = (x g : k) := rfl

@[simp] lemma castVec_apply (x : I →₀ ℤ[F]) (i : I) :
    castVec k x i = castCoeff k (x i) := rfl

@[simp] lemma castVec_single (i : I) (r : ℤ[F]) :
    castVec k (Finsupp.single i r) = Finsupp.single i (castCoeff k r) := by
  unfold castVec
  rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  rfl

lemma castCoeff_injective [CharZero k] :
    Function.Injective (castCoeff (F := F) k) := by
  intro x y he
  exact MonoidAlgebra.ext fun g => Int.cast_injective (α := k) (congrArg (fun r : k[F] => r g) he)

lemma castVec_injective [CharZero k] :
    Function.Injective (castVec (I := I) (F := F) k) := by
  intro x y he
  exact Finsupp.ext fun i => castCoeff_injective k (DFunLike.congr_fun he i)

lemma nsmul_coeff_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun r : ℤ[F] => n • r) := by
  intro x y h
  exact MonoidAlgebra.ext fun g => nsmul_right_injective (M := ℤ) hn
    (congrArg (fun r : ℤ[F] => r g) h)

lemma nsmul_vec_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun x : I →₀ ℤ[F] => n • x) := by
  intro x y h
  exact Finsupp.ext fun i => nsmul_coeff_injective hn (DFunLike.congr_fun h i)

section Mod

variable {p : ℕ}

theorem mod_surjective (p : ℕ) :
    Function.Surjective (castCoeff (F := F) (ZMod p)) := by
  intro x
  obtain ⟨y, hy⟩ := Finsupp.mapRange_surjective (Int.cast : ℤ → ZMod p) (Int.cast_zero)
    ZMod.intCast_surjective x.coeff
  exact ⟨MonoidAlgebra.ofCoeff y, MonoidAlgebra.coeff_injective hy⟩

private lemma finsupp_divide {A : Type*} [AddCommGroup A] (x : I →₀ A)
    (h : ∀ i, ∃ y, x i = p • y) : ∃ y, x = p • y := by
  choose f hf using h
  refine ⟨∑ i ∈ x.support, Finsupp.single i (f i), ?_⟩
  rw [Finset.smul_sum]
  simp_rw [Finsupp.smul_single, ← hf]
  exact (Finsupp.sum_single x).symm

lemma mod_coeff_zero {x : ℤ[F]} (h : castCoeff (ZMod p) x = 0) :
    ∃ y, x = p • y := by
  suffices ∃ y, x.coeff = p • y by
    obtain ⟨y, hy⟩ := this
    exact ⟨MonoidAlgebra.ofCoeff y, MonoidAlgebra.coeff_injective hy⟩
  apply finsupp_divide
  intro g
  have he : (x g : ZMod p) = 0 := congrArg (fun r : (ZMod p)[F] => r g) h
  simpa only [nsmul_eq_mul] using (ZMod.intCast_zmod_eq_zero_iff_dvd (x g) p).mp he

lemma mod_vec_zero {x : I →₀ ℤ[F]} (h : castVec (ZMod p) x = 0) :
    ∃ y, x = p • y := by
  apply finsupp_divide
  exact fun i => mod_coeff_zero (DFunLike.congr_fun h i)

lemma lift_mod_span {S : Set (I →₀ ℤ[F])} {v : I →₀ (ZMod p)[F]}
    (hv : v ∈ span (ZMod p)[F] (castVec (ZMod p) '' S)) :
    ∃ x ∈ span ℤ[F] S, castVec (ZMod p) x = v := by
  letI : RingHomSurjective (castCoeff (F := F) (ZMod p)) := ⟨mod_surjective p⟩
  rw [← map_span] at hv
  exact hv

end Mod

/-- Clearing denominators of an element of the rational group algebra. -/
lemma clear_coeff (q : ℚ[F]) : ∃ n : ℕ, 0 < n ∧ ∃ x : ℤ[F], castCoeff ℚ x = n • q := by
  obtain ⟨q, rfl⟩ := MonoidAlgebra.coeffEquiv.symm.surjective q
  change ∃ n : ℕ, 0 < n ∧ ∃ x : ℤ[F], castCoeff ℚ x = n • MonoidAlgebra.ofCoeff q
  induction q using Finsupp.induction_linear with
  | zero => exact ⟨1, Nat.one_pos, 0, by simp⟩
  | add q r hq hr =>
    obtain ⟨n, hn, x, hx⟩ := hq
    obtain ⟨m, hm, y, hy⟩ := hr
    refine ⟨m * n, Nat.mul_pos hm hn, m • x + n • y, ?_⟩
    rw [MonoidAlgebra.ofCoeff_add, smul_add, map_add, map_nsmul, map_nsmul, hx, hy,
      ← mul_smul, ← mul_smul, Nat.mul_comm n m]
  | single g a =>
    refine ⟨a.den, a.den_pos, MonoidAlgebra.single g a.num, ?_⟩
    change MonoidAlgebra.mapRingHom _ _ _ = a.den • MonoidAlgebra.single g a
    rw [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.smul_single, nsmul_eq_mul, Rat.den_mul_eq_num]
    rfl

/-- Clearing denominators inside a span, including spans of infinite sets. -/
lemma clear_span {S : Set (I →₀ ℤ[F])} {v : I →₀ ℚ[F]}
    (hv : v ∈ span ℚ[F] (castVec ℚ '' S)) :
    ∃ n : ℕ, 0 < n ∧ ∃ x ∈ span ℤ[F] S, castVec ℚ x = n • v := by
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨x, hx, rfl⟩ := hv
    exact ⟨1, Nat.one_pos, x, subset_span hx, (one_smul _ _).symm⟩
  | zero => exact ⟨1, Nat.one_pos, 0, zero_mem _, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨n, hn, x, hx, he⟩ := hv
    obtain ⟨m, hm, y, hy, hf⟩ := hw
    refine ⟨m * n, Nat.mul_pos hm hn, m • x + n • y,
      add_mem (nsmul_mem hx _) (nsmul_mem hy _), ?_⟩
    rw [smul_add, map_add, map_nsmul, map_nsmul, he, hf, ← mul_smul, ← mul_smul, Nat.mul_comm n m]
  | smul a v _ hv =>
    obtain ⟨n, hn, x, hx, he⟩ := hv
    obtain ⟨m, hm, b, hb⟩ := clear_coeff a
    refine ⟨m * n, Nat.mul_pos hm hn, b • x, Submodule.smul_mem _ b hx, ?_⟩
    rw [LinearMap.map_smulₛₗ, hb, he, smul_assoc, smul_comm a n, mul_smul]

/-- A common positive multiple for a finite collection of divisibility conditions. -/
lemma common_multiple {A : Type*} (s : Finset A) (P : A → ℕ → Prop)
    (h : ∀ a ∈ s, ∃ n : ℕ, 0 < n ∧ P a n)
    (hm : ∀ a m n, P a n → P a (m * n)) :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ s, P a n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n, hn, hsn⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    obtain ⟨m, hm', ha⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨m * n, Nat.mul_pos hm' hn, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [Nat.mul_comm]; exact hm _ _ _ ha
    · exact hm _ _ _ (hsn b hb)

/-- The shared descent from a rational construction to an integral one.
In finite rank the witness is a free submodule containing `n • N`.
In infinite rank it is a functional attaining the value `n`. -/
lemma prime_descent {P : ℕ → Prop} (start : ∃ n, 0 < n ∧ P n)
    (step : ∀ p : ℕ, p.Prime → ∀ m, P (p * m) → P m) : P 1 := by
  obtain ⟨n, ⟨hn, h⟩, hmin⟩ :=
    (@wellFounded_lt ℕ _ _).has_min {n | 0 < n ∧ P n} start
  by_cases e : n = 1
  · exact e ▸ h
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd e
  have hm := Nat.pos_of_mul_pos_left hn
  have hlt : m < p * m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
  exact (hmin m ⟨hm, step p hp m h⟩ hlt).elim

end ZFModule
