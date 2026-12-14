import Groups.Reduction
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# The free ideal ring property

Greedy selection in order of increasing diameter produces a basis of any
submodule of a free module over the group algebra of a free group over a field.
-/

namespace ZFModule

open Submodule
open scoped MonoidAlgebra

variable {F I k : Type*} [Group F] [IsFreeGroup F] [Field k]

/-- Cohn–Lewin, by the support reduction argument. -/
theorem field_free (N : Submodule k[F] (I →₀ k[F])) : Module.Free k[F] N := by
  obtain ⟨ord, hwf⟩ := exists_wellOrder (I →₀ k[F])
  let p := priority (vertices (I := I) (k := k) (F := F))
  let earlier (v : I →₀ k[F]) := {w | w ∈ N ∧ p w < p v}
  let B := {v | v ∈ N ∧ v ∉ span k[F] (earlier v)}
  let b : B → I →₀ k[F] := Subtype.val
  have sp : span k[F] (Set.range b) = N := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact i.property.1
    · intro v
      induction v using (InvImage.wf p wellFounded_lt).induction with
      | h v ih =>
        intro hv
        by_cases he : v ∈ span k[F] (earlier v)
        · have incl : span k[F] (earlier v) ≤ span k[F] (Set.range b) :=
            span_le.mpr fun w hw => ih w hw.2 hw.1
          exact incl he
        · exact subset_span ⟨⟨v, hv, he⟩, rfl⟩
  have li : LinearIndependent k[F] b := by
    by_contra hd
    have hne (i : B) : b i ≠ 0 := by
      intro he
      apply i.property.2
      change b i ∈ _
      rw [he]
      exact zero_mem _
    obtain ⟨i, w, hw, hlt⟩ := shorten b hne hd
    have hw' : w ∈ span k[F] (earlier (b i)) := by
      refine span_mono ?_ hw
      rintro _ ⟨j, hj, rfl⟩
      change priority (vertices ∘ b) j < priority (vertices ∘ b) i at hj
      have h := Prod.Lex.lt_iff.mp hj
      exact ⟨j.property.1, Prod.Lex.lt_iff.mpr h⟩
    have hwN : w ∈ N := (span_le.mpr (fun _ hv => hv.1) :
      span k[F] (earlier (b i)) ≤ N) hw'
    have hsum : b i + w ∈ span k[F] (earlier (b i)) :=
      subset_span ⟨N.add_mem i.property.1 hwN, priority_lt_of_width_lt hlt⟩
    exact i.property.2 (by simpa using sub_mem hsum hw')
  rw [← sp]
  exact Module.Free.of_basis (Module.Basis.span li)

end ZFModule
