import Groups.Reduction
import Mathlib.SetTheory.Cardinal.Order

/-!
# Lifting elementary reductions

Given a finite independent family and a semilinear map onto coefficients
over a field, we can change basis in its span until the nonzero images are
independent. Only the map on scalars needs to be surjective.
-/

namespace ZFModule

open Finset Submodule
open scoped MonoidAlgebra

variable {R M J : Type*} [Ring R] [AddCommGroup M] [Module R M] [Fintype J]

/-- Add a linear combination of the other vectors to a member of a basis. -/
private lemma shear [DecidableEq J] {v : J → M} (hv : LinearIndependent R v)
    (i : J) {w : M} (hw : w ∈ span R (v '' (Set.univ \ {i}))) :
    LinearIndependent R (Function.update v i (v i + w)) ∧
    span R (Set.range (Function.update v i (v i + w))) = span R (Set.range v) := by
  let u := Function.update v i (v i + w)
  have ui : u i = v i + w := Function.update_self ..
  have uj (j) (hj : j ≠ i) : u j = v j := Function.update_of_ne hj _ _
  let L := span R (v '' (Set.univ \ {i}))
  have hu : L ≤ span R (Set.range u) := by
    refine span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact subset_span ⟨j, uj j hj.2⟩
  have hv' : L ≤ span R (Set.range v) := span_mono (Set.image_subset_range _ _)
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    change ∑ j, a j • u j = 0 at ha
    have hs : ∑ j ∈ univ.erase i, a j • u j ∈ L := by
      refine L.sum_mem fun j hj => L.smul_mem _ ?_
      have hn := (mem_erase.mp hj).1
      rw [uj j hn]
      exact subset_span ⟨j, ⟨Set.mem_univ _, hn⟩, rfl⟩
    rw [sum_erase_eq_sub (mem_univ i), ha, zero_sub, neg_mem_iff, ui, smul_add] at hs
    have hi : a i = 0 := hv.eq_zero_of_smul_mem_span i _ ((L.add_mem_iff_left
      (L.smul_mem (a i) hw)).mp hs)
    apply Fintype.linearIndependent_iff.mp hv a
    rw [← ha]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · simp [hj, hi]
    · rw [uj j hj]
  · apply le_antisymm <;> refine span_le.mpr ?_ <;> rintro _ ⟨j, rfl⟩
    · change u j ∈ _
      by_cases hj : j = i
      · rw [hj, ui]
        exact add_mem (subset_span (Set.mem_range_self _)) (hv' hw)
      · rw [uj j hj]
        exact subset_span (Set.mem_range_self _)
    · by_cases hj : j = i
      · subst j
        have h : v i + w ∈ span R (Set.range u) := subset_span ⟨i, ui⟩
        exact (Submodule.add_mem_iff_left _ (hu hw)).mp h
      · exact subset_span ⟨j, uj j hj⟩

variable {F I k : Type*} [Group F] [IsFreeGroup F] [Field k]

private lemma reduce_nonzero (v : J → I →₀ k[F]) (a : J → k[F])
    (ha : ∑ j, a j • v j = 0) (i : J) (hi : v i ≠ 0) (hai : a i ≠ 0) :
    ∃ j, ∃ w ∈ span k[F] (v '' (Set.univ \ {j})),
      width (vertices (v j + w)) < width (vertices (v j)) := by
  classical
  let s := univ.filter (fun j => v j ≠ 0)
  have hs (j) : j ∈ s ↔ v j ≠ 0 := by simp [s]
  have hd : ¬ LinearIndepOn k[F] v (s : Set J) := by
    intro h
    apply hai
    apply linearIndepOn_finset_iff.mp h a _ i ((hs i).mpr hi)
    rw [← ha]
    refine sum_subset (subset_univ _) ?_
    intro j _ hj
    have he := not_not.mp (mt (hs j).mpr hj)
    rw [he, smul_zero]
  let f : s → I →₀ k[F] := fun j => v j
  obtain ⟨ord, _⟩ := exists_wellOrder s
  obtain ⟨j, w, hw, hlt⟩ := shorten f (fun j => (hs j).mp j.property) hd
  refine ⟨j, w, span_mono ?_ hw, hlt⟩
  rintro _ ⟨l, hl, rfl⟩
  refine ⟨l, ⟨Set.mem_univ _, ?_⟩, rfl⟩
  intro e
  have : l = j := Subtype.ext e
  subst l
  exact lt_irrefl (priority (vertices ∘ f) j) hl

/-- Choose a basis adapted to the kernel, by minimizing total width. -/
theorem adapted_basis {σ : R →+* k[F]} [RingHomSurjective σ]
    (π : M →ₛₗ[σ] (I →₀ k[F])) (v : J → M) (hv : LinearIndependent R v) :
    ∃ w : J → M, LinearIndependent R w ∧ span R (Set.range w) = span R (Set.range v) ∧
      ∀ a : J → k[F], ∑ j, a j • π (w j) = 0 → ∀ j, π (w j) ≠ 0 → a j = 0 := by
  classical
  let B := {w : J → M | LinearIndependent R w ∧ span R (Set.range w) = span R (Set.range v)}
  let cost (w : J → M) := ∑ j, width (vertices (π (w j)))
  obtain ⟨w, ⟨hw, hsp⟩, hmin⟩ := (measure cost).wf.has_min B ⟨v, hv, rfl⟩
  refine ⟨w, hw, hsp, ?_⟩
  intro a ha i hi
  by_contra hai
  obtain ⟨j, y, hy, hlt⟩ := reduce_nonzero (π ∘ w) a ha i hi hai
  rw [Set.image_comp, ← map_span] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨h₁, h₂⟩ := shear hw j hx
  let u := Function.update w j (w j + x)
  apply hmin u ⟨h₁, h₂.trans hsp⟩
  have hj : width (vertices (π (u j))) < width (vertices (π (w j))) := by
    simpa only [u, Function.update_self, map_add, Function.comp_apply] using hlt
  change cost u < cost w
  refine sum_lt_sum ?_ ⟨j, mem_univ j, hj⟩
  intro l _
  by_cases h : l = j
  · subst l; exact hj.le
  · simp [u, Function.update_of_ne h]

end ZFModule
