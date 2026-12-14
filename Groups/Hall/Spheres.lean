import Groups.Hall.Continuous
import Mathlib.Algebra.BigOperators.Fin

/-!
The hairy ball obstruction on a finite product of two-spheres.
Add a radial term to the tangential projection and cut off the projection
near the two boundary components. A zero in the shell must have radius one
in every block.
-/

namespace Hall

open Finset Grid
noncomputable section

variable {J : Type*}

def inner3 (x y : J × Fin 3 → ℝ) (j : J) : ℝ := ∑ k : Fin 3, x (j,k) * y (j,k)

lemma sq_le_inner3 (x : J × Fin 3 → ℝ) (j : J) (k : Fin 3) :
    x (j,k) ^ 2 ≤ inner3 x x j := by
  rw [sq]
  exact single_le_sum (f := fun i => x (j,i) * x (j,i))
    (fun i _ => mul_self_nonneg _) (mem_univ k)

private def cutoff (r : ℝ) := max 0 (r - 1 / 4) * max 0 (4 - r)

private def field (x y : J × Fin 3 → ℝ) (i : J × Fin 3) : ℝ :=
  let r := inner3 x x i.1
  (r - 1) * x i + cutoff r * (r * y i - inner3 x y i.1 * x i)

private lemma radial (x y : J × Fin 3 → ℝ) (j : J) :
    inner3 x (field x y) j = (inner3 x x j - 1) * inner3 x x j := by
  let r := inner3 x x j
  let d := inner3 x y j
  calc
    _ = (r - 1) * inner3 x x j + cutoff r * (r * inner3 x y j - d * inner3 x x j) := by
      unfold inner3
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      change x (j,k) * ((r - 1) * x (j,k) + cutoff r * (r * y (j,k) - d * x (j,k))) = _
      ring
    _ = _ := by dsimp [r, d]; ring

private lemma faces (i : J × Fin 3) (x y : J × Fin 3 → ℝ) (b : Bool)
    (hx : ∀ k, |x (i.1, k)| ≤ radius b) :
    (x i = -radius b → label (field x y i) = leftLabel b) ∧
    (x i = radius b → label (field x y i) = rightLabel b) := by
  have high (he : x i = -2 ∨ x i = 2) : 4 ≤ inner3 x x i.1 := by
    have hh : x i ^ 2 ≤ inner3 x x i.1 := sq_le_inner3 x i.1 i.2
    rcases he with h | h <;> rw [h] at hh <;> linarith
  cases b
  · have hh (he : x i = -2 ∨ x i = 2) :
        field x y i = (inner3 x x i.1 - 1) * x i := by
      simp [field, cutoff, max_eq_left (sub_nonpos.mpr (high he))]
    change (x i = -2 → _ = _) ∧ (x i = 2 → _ = _)
    constructor
    · intro he
      have h := high (.inl he)
      rw [hh (.inl he), label, he, if_neg (by linarith)]
      rfl
    · intro he
      have h := high (.inr he)
      rw [hh (.inr he), label, he, if_pos (by linarith)]
      rfl
  · have h : inner3 x x i.1 ≤ 1 / 4 := by
      have hh (k : Fin 3) : x (i.1,k) * x (i.1,k) ≤ 1 / 16 := by
        have hle : |x (i.1,k)| ≤ (1 : ℝ) / 4 := hx k
        nlinarith [sq_abs (x (i.1,k)), abs_nonneg (x (i.1,k))]
      unfold inner3
      rw [Fin.sum_univ_three]
      linarith [hh 0, hh 1, hh 2]
    have he : field x y i = (inner3 x x i.1 - 1) * x i := by
      simp only [field, cutoff, max_eq_left (sub_nonpos.mpr h), zero_mul, add_zero]
    rw [he, label]
    change (x i = -(1 / 4) → _ = _) ∧ (x i = 1 / 4 → _ = _)
    constructor
    · intro he'
      rw [he', if_pos (by linarith)]
      rfl
    · intro he'
      rw [he', if_neg (by linarith)]
      rfl

/-- Only the restriction of the given continuous map to the product of
spheres must be tangent there. -/
theorem tangent_zero [Fintype J] (v : (J × Fin 3 → ℝ) → J × Fin 3 → ℝ) (hv : Continuous v)
    (ht : ∀ x, (∀ j, inner3 x x j = 1) → ∀ j, inner3 x (v x) j = 0) :
    ∃ x, (∀ j, inner3 x x j = 1) ∧ v x = 0 := by
  let F (x) := field x (v x)
  have hc : Continuous F := by
    unfold F field cutoff inner3
    fun_prop
  obtain ⟨x, hx, hz⟩ := shell_zero F hc (fun i x => faces i x (v x))
  have hs (j : J) : inner3 x x j = 1 := by
    have hr : (inner3 x x j - 1) * inner3 x x j = 0 := by
      rw [← radial x (v x) j]
      change inner3 x (F x) j = 0
      simp [hz, inner3]
    obtain ⟨k, hk⟩ := hx j
    have hp : 0 < inner3 x x j := by
      apply lt_of_lt_of_le _ (sq_le_inner3 x j k)
      rw [← sq_abs]
      exact pow_pos (by linarith) _
    exact sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hp.ne')
  refine ⟨x, hs, ?_⟩
  ext i
  have he : field x (v x) i = 0 := congrFun hz i
  simp [field, hs, ht x hs] at he
  have hcut : cutoff 1 ≠ 0 := by norm_num [cutoff, max_def]
  exact he.resolve_left hcut

end
end Hall
