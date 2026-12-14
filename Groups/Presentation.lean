import Mathlib.Algebra.Module.Projective
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Presentations of minimal cardinality and support estimates
-/

namespace ZFModule

universe u v
open Cardinal Submodule

/-- This bound also holds when the ambient cardinal is singular.
The finite index case is needed when the ambient cardinal is countable. -/
lemma small_union {I J : Type v} [Infinite I] (h : #J < #I) (f : J → Finset I) :
    #(⋃ j, (f j : Set I)) < #I := by
  cases finite_or_infinite J with
  | inl hfin =>
    exact (Set.finite_iUnion (fun j => (f j).finite_toSet)).lt_aleph0.trans_le (aleph0_le_mk I)
  | inr hinf =>
    calc
      _ ≤ sum (fun j => #(f j : Set I)) := mk_iUnion_le_sum_mk
      _ ≤ sum (fun _ : J => ℵ₀) :=
        sum_le_sum _ _ (fun j => (finset_card_lt_aleph0 (f j)).le)
      _ = #J := by simp
      _ < #I := h

lemma small_union_finset {I : Type v} [Infinite I] {A : Set I} (h : #A < #I) (s : Finset I) :
    #(A ∪ (s : Set I) : Set I) < #I :=
  (mk_union_le _ _).trans_lt <| add_lt_of_lt (aleph0_le_mk I) h
    ((finset_card_lt_aleph0 _).trans_le (aleph0_le_mk I))

/-- Present a projective module as a summand of a free module such that
no set of fewer coordinates supports the whole summand. -/
theorem presentation (R : Type u) (P : Type v) [Ring R] [AddCommMonoid P] [Module R P]
    [Module.Projective R P] :
    ∃ (I : Type v) (N : Submodule R (I →₀ R)) (_ : P ≃ₗ[R] N)
      (E : (I →₀ R) →ₗ[R] N), (∀ x : N, E x = x) ∧
        ∀ A : Set I, #A < #I → ∃ i ∉ A, ∃ x ∈ N, x i ≠ 0 := by
  let G := {s : Set P | span R s = ⊤}
  obtain ⟨S, hS, hmin⟩ := (InvImage.wf (fun s : Set P => #s) wellFounded_lt).has_min G
    ⟨Set.univ, span_univ⟩
  let q := Finsupp.linearCombination R (Subtype.val : S → P)
  have hq : Function.Surjective q := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_val]
    exact hS
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q (LinearMap.id : P →ₗ[R] P) hq
  have inv : Function.LeftInverse q s := fun x => DFunLike.congr_fun hs x
  let e := LinearEquiv.ofInjective s inv.injective
  refine ⟨S, LinearMap.range s, e, e.toLinearMap.comp q, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change e (q (s y)) = e y
    rw [inv y]
  · intro A hA
    by_contra! h
    have hgen : span R (Subtype.val '' A) = ⊤ := by
      refine eq_top_iff.mpr fun x _ => ?_
      refine (Finsupp.mem_span_image_iff_linearCombination R).mpr ⟨s x, ?_, inv x⟩
      exact (Finsupp.mem_supported' R (s x)).mpr fun i hi => h i hi (s x) ⟨x, rfl⟩
    exact hmin _ hgen (mk_image_le.trans_lt hA)

end ZFModule
