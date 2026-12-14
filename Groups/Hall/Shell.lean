import Groups.Hall.Cubical
import Mathlib.Data.Fintype.EquivFin

/-!
For each block take the difference of an outer box and an inner box.
The signs on the inner box are reversed in all three coordinates. Thus
each block contributes 1 - (-1)³ = 2 to the degree.
-/

namespace Hall.Grid

open Finset

variable {J : Type*} [Fintype J]

def low (n : ℕ) (b : Bool) := if b then 7 * n else 0
def high (n : ℕ) (b : Bool) := if b then 9 * n else 16 * n
def leftLabel (b : Bool) : ℤ := if b then 1 else 0
def rightLabel (b : Bool) : ℤ := if b then 0 else 1

private def sgn (b : Bool) : ℤ := if b then -1 else 1

private lemma sign_prod (b : J → Bool) :
    (∏ i : J × Fin 3, (rightLabel (b i.1) - leftLabel (b i.1))) = ∏ j, sgn (b j) := by
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro j hj
  cases h : b j <;> simp [h, sgn, rightLabel, leftLabel]

/-- In a product of cubical shells there is a cell on which every component
of the labelling changes. The lower corner lies outside each inner box. -/
theorem shell_cell (n : ℕ) (f : J × Fin 3 → (J × Fin 3 → ℕ) → ℤ)
    (hf : ∀ (b : J → Bool) (i : J × Fin 3) (x : J × Fin 3 → ℕ),
      (∀ k, low n (b k.1) ≤ x k ∧ x k ≤ high n (b k.1)) →
      (x i = low n (b i.1) → f i x = leftLabel (b i.1)) ∧
      (x i = high n (b i.1) → f i x = rightLabel (b i.1))) :
    ∃ x : J × Fin 3 → ℕ, (∀ i, x i < 16 * n) ∧
      (∀ j, ∃ k, x (j,k) < 7 * n ∨ 9 * n ≤ x (j,k)) ∧
      ∀ i, ∃ y, Corner univ x y ∧ f i y ≠ f i x := by
  classical
  let e := Fintype.equivFin (J × Fin 3)
  letI : LinearOrder (J × Fin 3) := LinearOrder.lift' e e.injective
  obtain ⟨l, hl, total⟩ := degree_box (univ : Finset (J × Fin 3))
  let D := degree f l univ
  let lo (b : J → Bool) (i : J × Fin 3) := low n (b i.1)
  let hi (b : J → Bool) (i : J × Fin 3) := high n (b i.1)
  let B (b : J → Bool) := cells univ (lo b) (hi b) (lo b)
  let C := B (fun _ => false)
  let w (x : J × Fin 3 → ℕ) (j : J) (t : Bool) :=
    if ∀ k, low n t ≤ x (j,k) ∧ x (j,k) < high n t then sgn t else 0
  have hc (x) : x ∈ C ↔ ∀ i, x i < 16 * n := by
    simp [C, B, lo, hi, low, high, mem_cells]
  have hw (b : J → Bool) (x : J × Fin 3 → ℕ) :
      ∏ j, w x j (b j) = if x ∈ B b then ∏ j, sgn (b j) else 0 := by
    unfold w
    rw [prod_ite_zero]
    simp [B, mem_cells, lo, hi, Prod.forall]
  have hb (b : J → Bool) : B b ⊆ C := by
    intro x hx
    apply (hc x).mpr
    intro i
    have hh := mem_cells.mp hx i
    simp [hi, high] at hh
    split at hh <;> omega
  -- Each product of boxes contributes one after weighting by its orientation.
  have each (b : J → Bool) : ∑ x ∈ C, (∏ j, w x j (b j)) * D x = 1 := by
    have ht : ∑ x ∈ B b, D x = ∏ j, sgn (b j) := by
      rw [← sign_prod]
      apply total f (lo b) (hi b) (lo b) (fun i => leftLabel (b i.1)) (fun i => rightLabel (b i.1))
      · refine ⟨le_rfl, fun i => ?_⟩
        dsimp [lo, hi, low, high]
        split <;> omega
      · exact fun i x hx => hf b i x (fun k => ⟨hx.1 k, hx.2 k⟩)
    rw [← sum_subset (hb b) (fun x _ hx => by rw [hw, if_neg hx, zero_mul])]
    calc
      _ = ∑ x ∈ B b, (∏ j, sgn (b j)) * D x :=
        sum_congr rfl fun x hx => by rw [hw, if_pos hx]
      _ = 1 := by
        rw [← mul_sum, ht, ← prod_mul_distrib]
        apply prod_eq_one
        intro j hj
        cases h : b j <;> simp [sgn]
  -- Sum first over the choices of boxes, so cells in the holes cancel.
  have hne : ∑ x ∈ C, (∏ j, ∑ t, w x j t) * D x ≠ 0 := by
    simp_rw [Fintype.prod_sum (w _), sum_mul]
    rw [sum_comm]
    simp_rw [each]
    simp
  obtain ⟨x, hx, hn⟩ := exists_ne_zero_of_sum_ne_zero hne
  refine ⟨x, (hc x).mp hx, ?_, ?_⟩
  · intro j
    by_contra! h
    have hz : ∑ t, w x j t = 0 := by
      have hout (k) := (hc x).mp hx (j,k)
      simp [w, low, high, h, hout, sgn]
    exact hn (by rw [prod_eq_zero (mem_univ j) hz, zero_mul])
  · intro i
    by_contra! h
    exact hn (mul_eq_zero_of_right _ (degree_zero f ((hl i).mpr (mem_univ i)) (f i x) h))

end Hall.Grid
