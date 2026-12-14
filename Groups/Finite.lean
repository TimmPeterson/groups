import Groups.Lattice
import Groups.AdaptedBasis

/-!
# Removing denominators in finite rank

Let a free submodule with basis `v` contain `n • N`. For a prime divisor
`p` of `n`, adapt the basis modulo `p`, then divide the vectors that vanish
modulo `p` by `p`. The new free submodule contains `(n / p) • N`.
Only saturation of `N` with respect to the rational primes is needed here.
-/

namespace ZFModule

open Finset Submodule
open scoped MonoidAlgebra

variable {F I J : Type*} [Group F] [Fintype J]

private lemma divide_independent {p : ℕ} (hp : p ≠ 0)
    {v w : J → I →₀ ℤ[F]} (hv : LinearIndependent ℤ[F] v)
    (h : ∀ j, v j = p • w j ∨ v j = w j) : LinearIndependent ℤ[F] w := by
  classical
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro a ha i
  let c (j) := if v j = p • w j then a j else p • a j
  have hc : ∑ j, c j • v j = 0 := by
    refine Eq.trans ?_ (show p • (∑ j, a j • w j) = 0 by rw [ha, smul_zero])
    rw [Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [c]
    split
    · next e => rw [e, smul_comm]
    · next e => rw [(h j).resolve_left e, smul_assoc]
  have hi := hv c hc i
  dsimp only [c] at hi
  split at hi
  · exact hi
  · apply nsmul_coeff_injective hp
    simpa using hi

variable [IsFreeGroup F]

private theorem enlarge {N : Submodule ℤ[F] (I →₀ ℤ[F])} {p : ℕ} (hp : p.Prime)
    (hsat : ∀ x, p • x ∈ N → x ∈ N)
    (v : J → I →₀ ℤ[F]) (hv : LinearIndependent ℤ[F] v) (hle : span ℤ[F] (Set.range v) ≤ N) :
    ∃ w : J → I →₀ ℤ[F], LinearIndependent ℤ[F] w ∧ span ℤ[F] (Set.range w) ≤ N ∧
      ∀ x, p • x ∈ span ℤ[F] (Set.range v) → x ∈ span ℤ[F] (Set.range w) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : RingHomSurjective (castCoeff (F := F) (ZMod p)) := ⟨mod_surjective p⟩
  obtain ⟨u, hu, heq, hind⟩ := adapted_basis (castVec (ZMod p) (I := I)) v hv
  rw [← heq] at hle ⊢
  have divide (j) : ∃ y, (castVec (ZMod p) (u j) = 0 ∧ u j = p • y) ∨
      (castVec (ZMod p) (u j) ≠ 0 ∧ u j = y) := by
    by_cases h : castVec (ZMod p) (u j) = 0
    · obtain ⟨y, hy⟩ := mod_vec_zero h
      exact ⟨y, .inl ⟨h, hy⟩⟩
    · exact ⟨u j, .inr ⟨h, rfl⟩⟩
  choose w hw using divide
  refine ⟨w, divide_independent hp.ne_zero hu (fun j => (hw j).imp And.right And.right),
    span_le.mpr ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    have hj : u j ∈ N := hle (subset_span ⟨j, rfl⟩)
    rcases hw j with ⟨_, e⟩ | ⟨_, e⟩
    · apply hsat; rwa [← e]
    · rwa [← e]
  · intro x hx
    obtain ⟨a, ha⟩ := (mem_span_range_iff_exists_fun _).mp hx
    have hzero : (∑ j, castCoeff (ZMod p) (a j) • castVec (ZMod p) (u j)) = 0 := by
      have hh := congrArg (castVec (ZMod p)) ha
      rw [map_sum, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,
        zero_smul] at hh
      simpa only [LinearMap.map_smulₛₗ] using hh
    have divideTerms (j) : ∃ r : ℤ[F], a j • u j = p • (r • w j) := by
      rcases hw j with ⟨_, e⟩ | ⟨hj, e⟩
      · exact ⟨a j, by rw [e, smul_comm]⟩
      · obtain ⟨r, hr⟩ := mod_coeff_zero (hind _ hzero j hj)
        exact ⟨r, by rw [hr, e, smul_assoc]⟩
    choose b hb using divideTerms
    refine (mem_span_range_iff_exists_fun _).mpr ⟨b, ?_⟩
    apply nsmul_vec_injective hp.ne_zero
    dsimp only
    rw [Finset.smul_sum, ← ha]
    exact sum_congr rfl fun j _ => (hb j).symm

/-- Finite generation and prime saturation suffice for freeness. -/
theorem finite_free (N : Submodule ℤ[F] (I →₀ ℤ[F])) (hfg : N.FG)
    (hsat : ∀ p : ℕ, p.Prime → ∀ x, p • x ∈ N → x ∈ N) : Module.Free ℤ[F] N := by
  obtain ⟨K, hK, v, n, hn, hv, hle, hall⟩ := rational_lattice N hfg
  letI := Fintype.ofFinite K
  let good (d : ℕ) := ∃ w : K → I →₀ ℤ[F], LinearIndependent ℤ[F] w ∧
    span ℤ[F] (Set.range w) ≤ N ∧ ∀ x ∈ N, d • x ∈ span ℤ[F] (Set.range w)
  have init : ∃ d, 0 < d ∧ good d := ⟨n, hn, v, hv, hle, hall⟩
  have step (p : ℕ) (hp : p.Prime) (m) : good (p * m) → good m := by
    rintro ⟨u, hu, hsub, hmul⟩
    obtain ⟨w, hw, hle', hinc⟩ := enlarge hp (hsat p hp) u hu hsub
    exact ⟨w, hw, hle', fun x hx => hinc _ (by rw [← mul_smul]; exact hmul x hx)⟩
  obtain ⟨w, hw, hsub, hmul⟩ := prime_descent init step
  have e : span ℤ[F] (Set.range w) = N :=
    le_antisymm hsub (fun x hx => by simpa using hmul x hx)
  rw [← e]
  exact Module.Free.of_basis (Module.Basis.span hw)

end ZFModule
