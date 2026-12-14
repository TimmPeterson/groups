import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
A discrete degree for a labelling of a rectangular lattice. We only need its
locality and its value when opposite faces carry opposite labels. The
cancellation of codimension two faces is the entire homological input.
-/

namespace Hall.Grid

open Finset Function

variable {ι : Type*} [LinearOrder ι]

/-- Vertices of the unit cell at x along the axes in S. -/
def Corner (S : Finset ι) (x y : ι → ℕ) : Prop :=
  ∀ i, y i = x i ∨ i ∈ S ∧ y i = x i + 1

def step (i : ι) (x : ι → ℕ) : ι → ℕ := update x i (x i + 1)

private lemma corner_lo {S : Finset ι} (i : ι) {x y : ι → ℕ}
    (h : Corner (S.erase i) x y) : Corner S x y := by
  intro j
  exact (h j).imp_right (fun ⟨hj, he⟩ => ⟨mem_of_mem_erase hj, he⟩)

private lemma corner_hi {S : Finset ι} {i : ι} (hi : i ∈ S) {x y : ι → ℕ}
    (h : Corner (S.erase i) (step i x) y) : Corner S x y := by
  intro j
  by_cases hj : j = i
  · subst j
    exact .inr ⟨hi, by simpa [step] using h i⟩
  · simpa [step, hj] using corner_lo i h j

private def orientation (S : Finset ι) (i : ι) : ℤ :=
  (-1) ^ (S.filter (· < i)).card

private lemma sign_lt {S : Finset ι} {i j : ι} (hi : i ∈ S) (h : i < j) :
    orientation S i * orientation (S.erase i) j =
    -(orientation S j * orientation (S.erase j) i) := by
  have he : j ∉ S.filter (· < i) := by simp [not_lt.mpr h.le]
  have hm : i ∈ S.filter (· < j) := mem_filter.mpr ⟨hi, h⟩
  unfold orientation
  rw [filter_erase, filter_erase, erase_eq_of_notMem he,
    ← card_erase_add_one hm, pow_succ]
  ring

private lemma sign_swap {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) :
    orientation S i * orientation (S.erase i) j =
    -(orientation S j * orientation (S.erase j) i) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact sign_lt hi h
  · rw [sign_lt hj h, neg_neg]

private def boundary (a : Finset ι → (ι → ℕ) → ℤ) (S : Finset ι) (x : ι → ℕ) : ℤ :=
  ∑ i ∈ S, orientation S i * (a (S.erase i) (step i x) - a (S.erase i) x)

private lemma boundary_boundary (a : Finset ι → (ι → ℕ) → ℤ) (S : Finset ι) (x : ι → ℕ) :
    boundary (boundary a) S x = 0 := by
  let t (i j : ι) := S.erase i |>.erase j
  let b (i j : ι) := (orientation S i * orientation (S.erase i) j) *
    (a (t i j) (step j (step i x)) - a (t i j) (step i x)
      - (a (t i j) (step j x) - a (t i j) x))
  have exp : boundary (boundary a) S x = ∑ i ∈ S, ∑ j ∈ S, if j = i then 0 else b i j := by
    unfold boundary
    apply sum_congr rfl
    intro i hi
    rw [← sum_erase S (a := i) (f := fun j => if j = i then 0 else b i j) (by simp),
      ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [if_neg (mem_erase.mp hj).1]
    dsimp [b, t]
    ring
  have h : boundary (boundary a) S x = -boundary (boundary a) S x := by
    rw [exp, ← sum_neg_distrib]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    by_cases hij : i = j
    · simp [hij]
    change i ≠ j at hij
    rw [if_neg hij, if_neg hij.symm]
    have hc : step i (step j x) = step j (step i x) := by
      simp only [step, update_of_ne hij, update_of_ne hij.symm, update_comm hij]
    have ht : t j i = t i j := erase_right_comm
    dsimp only [b]
    rw [sign_swap hj hi hij.symm, hc, ht]
    ring
  omega

/-- Iterate the coboundary after multiplying by the next label. -/
def degree (f : ι → (ι → ℕ) → ℤ) : List ι → Finset ι → (ι → ℕ) → ℤ
  | [] => fun _ _ => 1
  | k :: l => boundary fun S x => f k x * degree f l S x

lemma degree_zero (f : ι → (ι → ℕ) → ℤ) {k : ι} {l : List ι} (hk : k ∈ l)
    {S : Finset ι} {x : ι → ℕ} (c : ℤ) (hc : ∀ y, Corner S x y → f k y = c) :
    degree f l S x = 0 := by
  induction l generalizing S x with
  | nil => simp at hk
  | cons j l ih =>
    rw [degree]
    rcases List.mem_cons.mp hk with rfl | hk
    · have h : boundary (degree f l) S x = 0 := by
        cases l with
        | nil => simp [degree, boundary]
        | cons => rw [degree]; apply boundary_boundary
      rw [← mul_zero c, ← h]
      unfold boundary
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hlo : Corner (S.erase i) x x := fun _ => .inl rfl
      have hhi : Corner (S.erase i) (step i x) (step i x) := fun _ => .inl rfl
      dsimp only
      rw [hc _ (corner_hi hi hhi), hc _ (corner_lo i hlo)]
      ring
    · apply sum_eq_zero
      intro i hi
      dsimp only
      rw [ih hk (fun y hy => hc y (corner_hi hi hy)), ih hk (fun y hy => hc y (corner_lo i hy))]
      simp

variable [Fintype ι]

/-- Lower vertices of cells in a box. Axes outside S are fixed at b. -/
def cells (S : Finset ι) (lo hi b : ι → ℕ) :=
  Fintype.piFinset fun i => if i ∈ S then Ico (lo i) (hi i) else {b i}

lemma mem_cells {S : Finset ι} {lo hi b x : ι → ℕ} :
    x ∈ cells S lo hi b ↔
      ∀ i, if i ∈ S then lo i ≤ x i ∧ x i < hi i else x i = b i := by
  simp only [cells, Fintype.mem_piFinset]
  apply forall_congr'
  intro i
  split <;> simp

private lemma telescope {S : Finset ι} {lo hi : ι → ℕ} (b : ι → ℕ)
    (h : lo ≤ hi) {i : ι} (hiS : i ∈ S) (a : (ι → ℕ) → ℤ) :
    ∑ x ∈ cells S lo hi b, (a (step i x) - a x) =
    (∑ x ∈ cells (S.erase i) lo hi (update b i (hi i)), a x)
    - ∑ x ∈ cells (S.erase i) lo hi (update b i (lo i)), a x := by
  let T := cells (S.erase i) lo hi b
  have hT (x : ι → ℕ) (hx : x ∈ T) : x i = b i := by
    simpa using mem_cells.mp hx i
  have face (n : ℕ) : ∑ x ∈ T, a (update x i n) =
      ∑ x ∈ cells (S.erase i) lo hi (update b i n), a x := by
    refine sum_bij' (fun x _ => update x i n) (fun x _ => update x i (b i)) ?_ ?_ ?_ ?_
      (fun _ _ => rfl)
    · intro x hx
      rw [mem_cells]
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa [hj] using mem_cells.mp hx j
    · intro x hx
      apply mem_cells.mpr
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa [hj] using mem_cells.mp hx j
    · intro x hx
      simp [← hT x hx]
    · intro x hx
      have he : x i = n := by simpa using mem_cells.mp hx i
      simp [← he]
  rw [← face, ← face, ← sum_sub_distrib]
  calc
    _ = ∑ p ∈ T ×ˢ Ico (lo i) (hi i),
        (a (update p.1 i (p.2 + 1)) - a (update p.1 i p.2)) := by
      refine sum_bij' (fun x _ => (update x i (b i), x i))
        (fun p _ => update p.1 i p.2) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        refine mem_product.mpr ⟨mem_cells.mpr ?_, ?_⟩
        · intro j
          by_cases hj : j = i
          · subst j; simp
          · simpa [hj] using mem_cells.mp hx j
        · simpa [hiS] using mem_cells.mp hx i
      · rintro ⟨x,n⟩ hp
        obtain ⟨hx, hn⟩ := mem_product.mp hp
        rw [mem_cells]
        intro j
        by_cases hj : j = i
        · subst j; simpa [hiS] using hn
        · simpa [hj] using mem_cells.mp hx j
      · intro x hx
        simp
      · rintro ⟨x,n⟩ hp
        have he := hT x (mem_product.mp hp).1
        simp [← he]
      · intro x hx
        simp [step]
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro x hx
      exact sum_Ico_sub (fun n => a (update x i n)) (h i)

lemma corner_in_box {S : Finset ι} {lo hi b x y : ι → ℕ}
    (hb : lo ≤ b ∧ b ≤ hi) (hx : x ∈ cells S lo hi b) (hy : Corner S x y) :
    (lo ≤ y ∧ y ≤ hi) ∧ ∀ i, i ∉ S → y i = b i := by
  have h (i : ι) : (lo i ≤ y i ∧ y i ≤ hi i) ∧ (i ∉ S → y i = b i) := by
    have hi' := mem_cells.mp hx i
    have hc := hy i
    have h₁ : lo i ≤ b i := hb.1 i
    have h₂ : b i ≤ hi i := hb.2 i
    by_cases h : i ∈ S <;> simp [h] at hi' hc ⊢ <;> omega
  exact ⟨⟨fun i => (h i).1.1, fun i => (h i).1.2⟩, fun i => (h i).2⟩

/-- The box degree is the product of the changes of the labels across pairs
of opposite faces. The ordering of the labels is independent of the box. -/
theorem degree_box (S : Finset ι) :
    ∃ l : List ι, (∀ k, k ∈ l ↔ k ∈ S) ∧
      ∀ (f : ι → (ι → ℕ) → ℤ) (lo hi b : ι → ℕ) (L H : ι → ℤ),
      (lo ≤ b ∧ b ≤ hi) →
      (∀ i x, (lo ≤ x ∧ x ≤ hi) →
        (x i = lo i → f i x = L i) ∧ (x i = hi i → f i x = H i)) →
      ∑ x ∈ cells S lo hi b, degree f l S x = ∏ i ∈ S, (H i - L i) := by
  induction S using Finset.induction_on_min with
  | empty =>
    refine ⟨[], by simp, ?_⟩
    intro f lo hi b L H hb hf
    have h : cells ∅ lo hi b = {b} := by
      ext x
      simp [mem_cells, funext_iff]
    simp [h, degree]
  | insert k S hmin ih =>
    obtain ⟨l, hl, ih⟩ := ih
    refine ⟨k :: l, by simp [hl], ?_⟩
    intro f lo hi b L H hb hf
    have hk : k ∉ S := fun h => lt_irrefl _ (hmin k h)
    let T := insert k S
    let a (U : Finset ι) (x : ι → ℕ) := f k x * degree f l U x
    have hbox (i : ι) (n : ℕ) (hn : lo i ≤ n ∧ n ≤ hi i) :
        lo ≤ update b i n ∧ update b i n ≤ hi := by
      constructor <;> intro j <;> by_cases he : j = i
      · subst j; simpa using hn.1
      · simpa [he] using hb.1 j
      · subst j; simpa using hn.2
      · simpa [he] using hb.2 j
    have hle : lo ≤ hi := le_trans hb.1 hb.2
    have hlb (i : ι) := hbox i (lo i) ⟨le_rfl, hle i⟩
    have hhb (i : ι) := hbox i (hi i) ⟨hle i, le_rfl⟩
    have off {i : ι} (hiS : i ∈ S) (n : ℕ) (hn : lo ≤ update b i n ∧ update b i n ≤ hi)
        (c : ℤ) (hc : ∀ y, (lo ≤ y ∧ y ≤ hi) → y i = n → f i y = c) :
        ∑ x ∈ cells (T.erase i) lo hi (update b i n), a (T.erase i) x = 0 := by
      apply sum_eq_zero
      intro x hx
      apply mul_eq_zero_of_right
      apply degree_zero f ((hl i).mpr hiS) c
      intro y hy
      obtain ⟨hy', hyi⟩ := corner_in_box hn hx hy
      exact hc y hy' (by simpa using hyi i (notMem_erase i T))
    have top (n : ℕ) (hn : lo ≤ update b k n ∧ update b k n ≤ hi)
        (c : ℤ) (hc : ∀ y, (lo ≤ y ∧ y ≤ hi) → y k = n → f k y = c) :
        ∑ x ∈ cells S lo hi (update b k n), a S x = c * ∏ i ∈ S, (H i - L i) := by
      rw [← ih f lo hi _ L H hn hf, mul_sum]
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx', hxk⟩ := corner_in_box hn hx (y := x) (fun _ => .inl rfl)
      dsimp only [a]
      rw [hc x hx' (by simpa using hxk k hk)]
    change ∑ x ∈ cells T lo hi b, boundary a T x = _
    unfold boundary
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [sum_eq_single_of_mem k (mem_insert_self _ _)]
    · rw [telescope b hle (mem_insert_self _ _)]
      have hs : orientation T k = 1 := by
        have h : T.filter (· < k) = ∅ := by
          refine filter_eq_empty_iff.mpr fun i hi' => ?_
          rcases mem_insert.mp hi' with rfl | hi'
          · exact lt_irrefl _
          · exact not_lt.mpr (hmin i hi').le
        simp [orientation, h]
      have he : T.erase k = S := erase_insert hk
      rw [hs, he, top _ (hhb k) _ (fun y hy => (hf k y hy).2),
        top _ (hlb k) _ (fun y hy => (hf k y hy).1), prod_insert hk]
      ring
    · intro i hi' hik
      have hiS := (mem_insert.mp hi').resolve_left hik
      rw [telescope b hle hi',
        off hiS _ (hhb i) _ (fun y hy => (hf i y hy).2),
        off hiS _ (hlb i) _ (fun y hy => (hf i y hy).1)]
      simp

end Hall.Grid
