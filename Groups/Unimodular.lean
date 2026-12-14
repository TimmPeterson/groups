import Groups.Coordinate
import Groups.Rows

/-!
# An integral unimodular pair avoiding prescribed indices

Use a rational coordinate to obtain a positive integral value, and a
coordinate in characteristic `p` to remove any prime factor of that value.
-/

namespace ZFModule

open Cardinal Submodule
open scoped MonoidAlgebra

variable {F I : Type*} [Group F] [IsFreeGroup F] [Infinite I]
  {N : Submodule ℤ[F] (I →₀ ℤ[F])}
  (E : (I →₀ ℤ[F]) →ₗ[ℤ[F]] N) (he : ∀ x : N, E x = x)
  (hlarge : ∀ A : Set I, #A < #I → ∃ i ∉ A, ∃ x ∈ N, x i ≠ 0)

include he hlarge in
private theorem positive_pair (A : Set I) (hA : #A < #I) :
    ∃ (n : ℕ), 0 < n ∧ ∃ x ∈ N, ∃ t : I →₀ ℤ[F], (∀ i ∈ A, t i = 0) ∧ row t x = n := by
  obtain ⟨J, b, hb⟩ := rational_basis N
  obtain ⟨x, hx, f, hf, heq⟩ := unused_coordinate E he hlarge b hb rational_support A hA
  obtain ⟨n, hn, hl⟩ := common_multiple x.support
    (fun i n => ∃ r : ℤ[F], castCoeff ℚ r = n • f (Finsupp.single i 1))
    (fun i _ => clear_coeff _) (by
      rintro i m n ⟨r, hr⟩
      exact ⟨m • r, by rw [map_nsmul, hr, mul_smul]⟩)
  obtain ⟨t, ht, ht'⟩ := lift_row A x f hf heq n hl
  exact ⟨n, hn, x, hx, t, ht, castCoeff_injective ℚ (ht'.trans (map_natCast _ _).symm)⟩

include he hlarge in
private theorem residue_pair (A : Set I) (hA : #A < #I) (p : ℕ) (hp : p.Prime) :
    ∃ x ∈ N, ∃ t : I →₀ ℤ[F], (∀ i ∈ A, t i = 0) ∧ castCoeff (ZMod p) (row t x) = 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨J, b, hb⟩ := residue_basis N p
  obtain ⟨x, hx, f, hf, heq⟩ := unused_coordinate E he hlarge b hb
    (residue_support hp (saturated E he p hp)) A hA
  obtain ⟨t, ht, ht'⟩ := lift_row A x f hf heq 1 (by
    intro i _
    exact mod_surjective p _)
  exact ⟨x, hx, t, ht, by simpa using ht'⟩

include he hlarge in
/-- Lemma 3 of the paper, with multiplication on the right of a row
because we work with left modules. -/
theorem unimodular_pair (A : Set I) (hA : #A < #I) :
    ∃ x ∈ N, ∃ t : I →₀ ℤ[F], (∀ i ∈ A, t i = 0) ∧ row t x = 1 := by
  have init := positive_pair E he hlarge A hA
  suffices ∃ x ∈ N, ∃ t : I →₀ ℤ[F], (∀ i ∈ A, t i = 0) ∧ row t x = (↑(1 : ℕ) : ℤ[F]) by
    simpa only [Nat.cast_one] using this
  refine prime_descent init ?_
  rintro p hp m ⟨u, hu, f, hf, hfu⟩
  obtain ⟨y, hy, t, ht, hty⟩ := residue_pair E he hlarge _
    (small_union_finset hA u.support) p hp
  let g := f + t.mapRange (· * (1 - row f y)) (zero_mul _)
  have hgu : row g u = ↑(p * m) := by
    have htu : row t u = 0 := row_zero (fun i hi => ht i (Or.inr hi))
    rw [row_adjust, hfu, htu, zero_mul, add_zero]
  have hgy : castCoeff (ZMod p) (row g y - 1) = 0 := by
    rw [row_adjust, map_sub, map_one, map_add, map_mul, hty, one_mul, map_sub, map_one,
      add_sub_cancel, sub_self]
  obtain ⟨z, hz⟩ := mod_coeff_zero hgy
  have e : row g y = p • z + 1 := sub_eq_iff_eq_add.mp hz
  refine ⟨m • y - z • u, sub_mem (nsmul_mem hy _) (N.smul_mem z hu), g, ?_, ?_⟩
  · intro i hi
    simp only [g, Finsupp.add_apply, Finsupp.mapRange_apply, hf i hi, ht i (Or.inl hi),
      zero_mul, add_zero]
  · rw [map_sub, map_nsmul, map_smul, smul_eq_mul, e, hgu, smul_add, ← mul_smul,
      Nat.mul_comm m p, nsmul_eq_mul, Nat.cast_comm, add_sub_cancel_left, nsmul_eq_mul, mul_one]

end ZFModule
