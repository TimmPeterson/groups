import Groups.Presentation
import Groups.Rows
import Mathlib.SetTheory.Ordinal.Basic

/-!
# From one unimodular pair to an epimorphism

Well-order the indices with small initial segments. At each step the new
row avoids both the earlier rows and their test vectors. Disjointness makes
each column finitely supported. Triangularity gives surjectivity.
-/

namespace ZFModule

open Cardinal

variable {I R : Type*} [Ring R]

section Ordered
variable [LinearOrder I]

private lemma select_rows [Infinite I] [WellFoundedLT I] (hI : ∀ i : I, #(Set.Iio i) < #I)
    (N : Submodule R (I →₀ R))
    (h : ∀ A : Set I, #A < #I →
      ∃ x ∈ N, ∃ t : I →₀ R, (∀ i ∈ A, t i = 0) ∧ row t x = 1) :
    ∃ (u : I → N) (f : I → I →₀ R), (∀ i, row (f i) (u i).val = 1) ∧
      (∀ j i, j < i → row (f i) (u j).val = 0) ∧
      ∀ j i, j < i → ∀ l ∈ (f j).support, f i l = 0 := by
  let X := N × (I →₀ R)
  have pick (A : Set I) (ha : #A < #I) :
      ∃ t : X, (∀ i ∈ A, t.2 i = 0) ∧ row t.2 t.1.val = 1 := by
    obtain ⟨x, hx, f, hf, he⟩ := h A ha
    exact ⟨(⟨x, hx⟩, f), hf, he⟩
  choose p hp he using pick
  let used (t : X) := t.1.val.support ∪ t.2.support
  let step (i : I) (prev : ∀ j, j < i → X) : X :=
    p _ (small_union (hI i) (fun j => used (prev j.val j.property)))
  let t : I → X := wellFounded_lt.fix step
  let A (i : I) := ⋃ j : Set.Iio i, (used (t j.val) : Set I)
  have ha (i : I) : #(A i) < #I := small_union (hI i) (fun j => used (t j.val))
  have eq (i : I) : t i = p (A i) (ha i) :=
    WellFounded.fix_eq wellFounded_lt step i
  have hz (j i : I) (hji : j < i) (l : I) (hl : l ∈ used (t j)) : (t i).2 l = 0 := by
    rw [eq i]
    exact hp _ _ l (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hl⟩)
  refine ⟨fun i => (t i).1, fun i => (t i).2, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [eq i]
    exact he _ _
  · intro j i hji
    exact row_zero fun l hl => hz j i hji l (Finset.mem_union.mpr (.inl hl))
  · intro j i hji l hl
    exact hz j i hji l (Finset.mem_union.mpr (.inr hl))

private lemma column (f : I → I →₀ R)
    (hd : ∀ j i, j < i → ∀ l ∈ (f j).support, f i l = 0) (l : I) :
    ∃ c : I →₀ R, ∀ i, c i = f i l := by
  by_cases h : ∃ j, f j l ≠ 0
  · obtain ⟨j, hj⟩ := h
    refine ⟨Finsupp.single j (f j l), ?_⟩
    intro i
    rcases lt_trichotomy j i with lt | rfl | gt
    · rw [Finsupp.single_eq_of_ne lt.ne', hd j i lt l (Finsupp.mem_support_iff.mpr hj)]
    · exact Finsupp.single_eq_same
    · rw [Finsupp.single_eq_of_ne gt.ne]
      exact Eq.symm (by_contra fun hn => hj (hd i j gt l (Finsupp.mem_support_iff.mpr hn)))
  · push Not at h
    exact ⟨0, fun i => (h i).symm⟩

private lemma triangular [WellFoundedLT I] {M : Type*} [AddCommGroup M] [Module R M]
    (T : M →ₗ[R] (I →₀ R))
    (h : ∀ i, ∃ u, T u i = 1 ∧ ∀ j, i < j → T u j = 0) : Function.Surjective T := by
  let L := LinearMap.range T
  have inside (x : I →₀ R) (hx : ∀ i ∈ x.support, Finsupp.single i 1 ∈ L) : x ∈ L := by
    have e : (∑ i ∈ x.support, Finsupp.single i (x i)) = x := Finsupp.sum_single x
    refine e ▸ ?_
    exact L.sum_mem fun i hi => by
      simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using L.smul_mem (x i) (hx i hi)
  have diag (i : I) : Finsupp.single i 1 ∈ L := by
    induction i using (@wellFounded_lt I _ _).induction with
    | h i ih =>
      obtain ⟨u, hu, hz⟩ := h i
      have hy : T u - Finsupp.single i 1 ∈ L := by
        apply inside
        intro j hj
        apply ih
        by_contra hn
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hj
        rcases lt_or_eq_of_le (le_of_not_gt hn) with hlt | rfl
        · exact hj (by rw [hz j hlt, Finsupp.single_eq_of_ne hlt.ne', sub_zero])
        · exact hj (by rw [hu, Finsupp.single_eq_same, sub_self])
      simpa only [sub_sub_cancel] using L.sub_mem (show T u ∈ L from ⟨u, rfl⟩) hy
  exact fun x => inside x fun i _ => diag i

end Ordered

theorem epimorphism [Infinite I] (N : Submodule R (I →₀ R))
    (h : ∀ A : Set I, #A < #I →
      ∃ x ∈ N, ∃ t : I →₀ R, (∀ i ∈ A, t i = 0) ∧ row t x = 1) :
    ∃ T : N →ₗ[R] (I →₀ R), Function.Surjective T := by
  obtain ⟨ord, wo, hI⟩ := exists_ord_eq_type_lt I
  obtain ⟨u, f, hdiag, htri, hd⟩ := select_rows (fun i => mk_Iio_lt i hI) N h
  choose c hc using column f hd
  let T := Finsupp.linearCombination R c
  have ht (x : I →₀ R) (j : I) : T x j = row (f j) x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy]
    | single i r =>
      rw [Finsupp.linearCombination_single, Finsupp.smul_apply, hc, row_single, smul_eq_mul]
  refine ⟨T.domRestrict N, triangular _ ?_⟩
  exact fun i => ⟨u i, (ht _ _).trans (hdiag i), fun j hlt => (ht _ _).trans (htri i j hlt)⟩

end ZFModule
