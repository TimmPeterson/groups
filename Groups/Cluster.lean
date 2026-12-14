import Groups.Tree
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Prod.Lex

/-!
# Cancellation on the outer sphere

Choose a translate meeting the outermost sphere, breaking ties by diameter
and finally by the given order on the vectors. On this sphere the condition
of being at distance at most the chosen diameter is transitive. All translates
meeting the resulting class can be grouped together.
-/

noncomputable section
namespace ZFModule

open Finset
open scoped Classical

variable {F J : Type*} [Group F] [IsFreeGroup F]

/-- Diameter plus one, with value zero on the empty set. -/
def width (A : Finset F) : ℕ := (A ×ˢ A).sup fun p => treeDist p.1 p.2 + 1

lemma dist_lt_width {A : Finset F} {x y : F} (hx : x ∈ A) (hy : y ∈ A) :
    treeDist x y < width A :=
  Nat.lt_of_succ_le <| le_sup (f := fun p : F × F => treeDist p.1 p.2 + 1)
    (b := (x, y)) (mem_product.mpr ⟨hx, hy⟩)

lemma width_attained {A : Finset F} (h : A.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ A, width A = treeDist a b + 1 := by
  obtain ⟨⟨a, b⟩, h', e⟩ := exists_mem_eq_sup (A ×ˢ A) (h.product h)
    (fun p : F × F => treeDist p.1 p.2 + 1)
  exact ⟨a, (mem_product.mp h').1, b, (mem_product.mp h').2, e⟩

lemma width_le {A : Finset F} {n : ℕ} (h : ∀ x ∈ A, ∀ y ∈ A, treeDist x y < n) :
    width A ≤ n := by
  refine Finset.sup_le fun ⟨x, y⟩ hxy => ?_
  exact Nat.succ_le_of_lt (h x (mem_product.mp hxy).1 y (mem_product.mp hxy).2)

def shift (g : F) (A : Finset F) : Finset F := A.image (g * ·)

omit [IsFreeGroup F] in
lemma mem_shift {A : Finset F} {g x : F} :
    x ∈ shift g A ↔ ∃ a ∈ A, g * a = x := mem_image

lemma dist_lt_width_shift {A : Finset F} {g x y : F}
    (hx : x ∈ shift g A) (hy : y ∈ shift g A) : treeDist x y < width A := by
  obtain ⟨a, ha, rfl⟩ := mem_shift.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_shift.mp hy
  rw [treeDist_mul]
  exact dist_lt_width ha hb

private lemma unique_shift {A : Finset F} (hA : A.Nonempty) {g g' : F}
    (h : ∀ x ∈ shift g A, ∀ y ∈ shift g' A, treeDist x y < width A) : g = g' := by
  obtain ⟨a, ha, b, hb, e⟩ := width_attained hA
  have hh (u v : F) (hu : u ∈ A) (hv : v ∈ A) : treeDist u ((g⁻¹ * g') * v) ≤ treeDist a b := by
    have H := h _ (mem_shift.mpr ⟨u, hu, rfl⟩) _ (mem_shift.mpr ⟨v, hv, rfl⟩)
    rw [e, ← treeDist_mul g⁻¹, inv_mul_cancel_left, ← mul_assoc] at H
    exact Nat.le_of_lt_succ H
  exact (inv_mul_eq_one.mp <| translate_eq_one rfl (hh a a ha ha) (hh a b ha hb)
    (hh b a hb ha) (hh b b hb hb))

variable [LinearOrder J]

/-- A tie-breaking order which puts every smaller support diameter first. -/
def priority (A : J → Finset F) (j : J) : ℕ ×ₗ J := toLex (width (A j), j)

lemma priority_lt_of_width_lt {A : J → Finset F} {i j : J} (h : width (A i) < width (A j)) :
    priority A i < priority A j := Prod.Lex.lt_iff.mpr (.inl h)

theorem cluster (A : J → Finset F) (hA : ∀ j, (A j).Nonempty)
    (s : Finset (Σ _ : J, F)) (hs : s.Nonempty) :
    ∃ t ∈ s, ∃ U ⊆ s, t ∈ U ∧
      (∀ u ∈ U, u ≠ t → priority A u.1 < priority A t.1) ∧
      ∀ W : Finset F,
        (∀ x ∈ W, ∃ u ∈ U, x ∈ shift u.2 (A u.1)) →
        (∀ x ∈ W, ∃ u ∈ s, u ∉ U ∧ x ∈ shift u.2 (A u.1)) →
        width W < width (A t.1) := by
  let V (t : Σ _ : J, F) := shift t.2 (A t.1)
  let H (t : Σ _ : J, F) := (V t).sup wordLength
  obtain ⟨t, ht, hmax⟩ := s.exists_max_image (fun u => toLex (H u, priority A u.1)) hs
  have hV : (V t).Nonempty := (hA t.1).image _
  obtain ⟨z, hz, he⟩ := exists_mem_eq_sup (V t) hV wordLength
  change H t = wordLength z at he
  have compare (u) (hu : u ∈ s) (x : F) (hx : x ∈ V u) :
      wordLength x ≤ wordLength z ∧
      (wordLength x = wordLength z → priority A u.1 ≤ priority A t.1) := by
    have hx' : wordLength x ≤ H u := le_sup hx
    have hm : H u < H t ∨ H u = H t ∧ priority A u.1 ≤ priority A t.1 :=
      Prod.Lex.le_iff.mp (hmax u hu)
    rcases hm with h | ⟨h, h'⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun _ => h'⟩
  let n := width (A t.1)
  let C (x : F) := wordLength x = wordLength z ∧ treeDist x z < n
  let U := s.filter fun u => ∃ x ∈ V u, C x
  have hU (u) : u ∈ U ↔ u ∈ s ∧ ∃ x ∈ V u, C x := mem_filter
  have hn : 0 < n := by simpa [n] using dist_lt_width_shift hz hz
  have htU : t ∈ U := (hU t).mpr ⟨ht, z, hz, rfl, by simpa⟩
  have small (u) (hu : u ∈ U) : priority A u.1 ≤ priority A t.1 := by
    obtain ⟨hus, x, hx, ex, _⟩ := (hU u).mp hu
    exact (compare u hus x hx).2 ex
  have bounds (u) (hu : u ∈ U) (x : F) (hx : x ∈ V u) :
      wordLength x ≤ wordLength z ∧ treeDist x z < n := by
    obtain ⟨hus, y, hy, ey, dy⟩ := (hU u).mp hu
    have hx' := (compare u hus x hx).1
    have dxy := dist_lt_width_shift hx hy
    have hw : width (A u.1) ≤ n := by
      rcases Prod.Lex.le_iff.mp (small u hu) with h | ⟨h, _⟩
      · exact le_of_lt h
      · exact le_of_eq h
    have h := treeDist_root x z y
    rw [treeDist_symm z y] at h
    exact ⟨hx', by omega⟩
  refine ⟨t, ht, U, filter_subset _ _, htU, ?_, ?_⟩
  · intro u hu hne
    refine lt_of_le_of_ne (small u hu) fun eq => hne ?_
    have e : u.1 = t.1 := congr_arg (fun p : ℕ ×ₗ J => (ofLex p).2) eq
    have e' : u.2 = t.2 := by
      apply unique_shift (hA t.1)
      intro x hx y hy
      rw [← e] at hx
      obtain ⟨hx₁, hx₂⟩ := bounds u hu x hx
      obtain ⟨hy₁, hy₂⟩ := bounds t htU y hy
      have h := treeDist_root x y z
      change treeDist x y < n
      omega
    exact Sigma.ext e (heq_of_eq e')
  · intro W h₁ h₂
    have inner (x) (hx : x ∈ W) : wordLength x < wordLength z ∧ treeDist x z < n := by
      obtain ⟨u, hu, hxu⟩ := h₁ x hx
      obtain ⟨lx, dx⟩ := bounds u hu x hxu
      obtain ⟨v, hv, hv', hxv⟩ := h₂ x hx
      exact ⟨lt_of_le_of_ne lx fun e => hv' ((hU v).mpr ⟨hv, x, hxv, e, dx⟩), dx⟩
    refine (Finset.sup_lt_iff (show (⊥ : ℕ) < n from hn)).mpr ?_
    rintro ⟨x, y⟩ hxy
    obtain ⟨lx, dx⟩ := inner x (mem_product.mp hxy).1
    obtain ⟨ly, dy⟩ := inner y (mem_product.mp hxy).2
    have h := treeDist_root x y z
    change treeDist x y + 1 < n
    omega

end ZFModule
