import Groups.Hall.GroupRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.Tactic.FinCases

/-!
The split operator of Hall_short, §1. The distinguished free summand from §3
is already included as coordinate `none`. Blocks are indexed starting at zero.
-/

namespace Hall.Construction

open scoped MonoidAlgebra
open Finsupp hiding some
noncomputable section

abbrev I := Option (ℕ × Fin 2)
abbrev A := BaseGroup I
abbrev R := ℤ[A]
abbrev C := Option (ℕ × Fin 3)
abbrev V := C →₀ R
abbrev W := ℕ →₀ R

def X (i : I) := delta (gen i)
def u := X none

/-- Distinct variables used for the three coordinates of each block. -/
def index (n : ℕ) (k : Fin 3) : I := some (3 * n + k.val, 0)
def pole (k : Fin 3) : R := if k = 2 then 1 else 0

/-- The diagonal coefficient in block n uses s n. Its squared length is s (n+1). -/
def s : ℕ → R
  | 0 => 1
  | n+1 => ∑ k : Fin 3, (pole k + u * s n * X (index n k)) ^ 2

def h (n : ℕ) (k : Fin 3) : R := pole k + u * s n * X (index n k)

lemma s_succ (n : ℕ) : s (n+1) = ∑ k, h n k ^ 2 := rfl
lemma h_last (n : ℕ) : h n 2 = 1 + u * s n * X (index n 2) := rfl

def E (i : C) : V := single i 1
def e (n : ℕ) : W := single n 1

def prev : ℕ → W
  | 0 => 0
  | n+1 => (1 - s (n+1)) • e n

def col : C → W
  | none => 0
  | some (n, k) => h n k • e n + (if k = 0 then prev n else 0)

def T : V →ₗ[R] W := linearCombination R col

@[simp] lemma T_E (i : C) : T (E i) = col i := by
  rw [E, T, linearCombination_single, one_smul]

/-- Eliminate the next block using its first and last columns. Together with
s (n+1) times the current basis vector this gives the basis vector itself. -/
private lemma in_range (n : ℕ) (hprev : prev n ∈ LinearMap.range T) :
    e n ∈ LinearMap.range T := by
  let U := LinearMap.range T
  have hc (i : C) : col i ∈ U := ⟨E i, T_E i⟩
  have hh (k : Fin 3) : h n k • e n ∈ U := by
    have hc' := hc (some (n,k))
    rw [col] at hc'
    by_cases hk : k = 0
    · rw [if_pos hk] at hc'
      exact (U.add_mem_iff_left hprev).mp hc'
    · simpa [hk] using hc'
  have hs : s (n+1) • e n ∈ U := by
    rw [s_succ, Finset.sum_smul]
    apply U.sum_mem
    intro k _
    rw [sq, mul_smul]
    exact U.smul_mem _ (hh k)
  have last : h (n+1) 2 • e (n+1) ∈ U := by
    simpa [col] using hc (some (n+1, 2))
  have first : h (n+1) 0 • e (n+1) + (1 - s (n+1)) • e n ∈ U := by
    simpa [col, prev] using hc (some (n+1, 0))
  have hm := U.sub_mem (U.smul_mem (h (n+1) 2) first) (U.smul_mem (h (n+1) 0) last)
  rw [smul_add, smul_comm (h (n+1) 2) (h (n+1) 0), add_sub_cancel_left] at hm
  have hall := U.add_mem hm (U.smul_mem (h (n+1) 2) hs)
  rw [← smul_add, ← add_smul, sub_add_cancel, one_smul, h_last] at hall
  rw [add_smul, one_smul, mul_right_comm, mul_smul] at hall
  exact (U.add_mem_iff_left (U.smul_mem _ hs)).mp hall

lemma T_surjective : Function.Surjective T := by
  have he (n : ℕ) : e n ∈ LinearMap.range T := by
    induction n with
    | zero => exact in_range 0 (Submodule.zero_mem _)
    | succ n ih => exact in_range (n+1) (Submodule.smul_mem _ _ ih)
  intro x
  change x ∈ LinearMap.range T
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add v w hv hw => exact Submodule.add_mem _ hv hw
  | single n r =>
    rw [← smul_single_one]
    exact Submodule.smul_mem _ r (he n)

/-- L includes the free coordinate and the kernel on the triples. -/
abbrev L := LinearMap.ker T

lemma splitting : ∃ p : V →ₗ[R] L, (∀ v : L, p v.val = v) ∧
    ∀ v w, T v = u • w → ∃ z, (p v).val = v - u • z := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property T (LinearMap.id : W →ₗ[R] W) T_surjective
  let p := (LinearMap.id - σ.comp T).codRestrict L (by
    intro v
    change T (v - σ (T v)) = 0
    rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self])
  refine ⟨p, ?_, ?_⟩
  · intro v
    apply Subtype.ext
    change v.val - σ (T v.val) = v.val
    rw [show T v.val = 0 from v.property, map_zero, sub_zero]
  · intro v w hw
    exact ⟨σ w, by change v - σ (T v) = _; rw [hw, map_smul]⟩

instance : Module.Projective R L := by
  obtain ⟨p, hp, _⟩ := splitting
  exact Module.Projective.of_split L.subtype p (LinearMap.ext hp)

end
end Hall.Construction
