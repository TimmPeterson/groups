import Groups.Lattice
import Groups.Presentation

/-!
# Finding an unused basis coordinate after change of coefficients

There is no need to compare cardinals of bases in different universes.
Each excluded index uses finitely many basis vectors. Take the union of
the supports of their integral representatives in the original free module.
An index outside this small union detects an unused basis vector.
-/

namespace ZFModule

open Cardinal Submodule Module
open scoped MonoidAlgebra

variable {F I J : Type*} [Group F] {N : Submodule ℤ[F] (I →₀ ℤ[F])}

lemma saturated (E : (I →₀ ℤ[F]) →ₗ[ℤ[F]] N) (he : ∀ x : N, E x = x)
    (p : ℕ) (hp : p.Prime) (x : I →₀ ℤ[F]) (hx : p • x ∈ N) : x ∈ N := by
  have eq : p • (E x).val = p • x := by
    change (p • E x).val = p • x
    rw [← map_nsmul]
    exact congrArg Subtype.val (he ⟨p • x, hx⟩)
  rw [← nsmul_vec_injective hp.ne_zero eq]
  exact (E x).property

private lemma zero_in_span {R : Type*} [Ring R] {v : J → I →₀ R} {i : I} (h : ∀ j, v j i = 0)
    {x : I →₀ R} (hx : x ∈ span R (Set.range v)) : x i = 0 := by
  have le : span R (Set.range v) ≤ LinearMap.ker (Finsupp.lapply i) := by
    refine span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact h j
  exact le hx

/-- Rational generators cannot miss a coordinate of the integral module. -/
lemma rational_support (v : J → I →₀ ℤ[F]) (_ : ∀ j, v j ∈ N)
    (hs : ∀ x ∈ N, castVec ℚ x ∈ span ℚ[F] (castVec ℚ '' Set.range v))
    (i : I) (x) (hx : x ∈ N) (hi : x i ≠ 0) : ∃ j, v j i ≠ 0 := by
  by_contra! h
  obtain ⟨n, hn, y, hy, e⟩ := clear_span (S := Set.range v) (v := castVec ℚ x) (hs x hx)
  rw [← map_nsmul] at e
  rw [castVec_injective ℚ e] at hy
  exact hi (nsmul_coeff_injective hn.ne' ((zero_in_span h hy).trans (smul_zero n).symm))

/-- The same assertion modulo a prime. If all lifts miss a coordinate,
its smallest positive absolute coefficient would be divisible by the prime
with a smaller nonzero quotient occurring in the same coordinate. -/
lemma residue_support {p : ℕ} (hp : p.Prime)
    (hsat : ∀ x, p • x ∈ N → x ∈ N)
    (v : J → I →₀ ℤ[F]) (hv : ∀ j, v j ∈ N)
    (hs : ∀ x ∈ N, castVec (ZMod p) x ∈ span (ZMod p)[F] (castVec (ZMod p) '' Set.range v))
    (i : I) (x) (hx : x ∈ N) (hi : x i ≠ 0) : ∃ j, v j i ≠ 0 := by
  by_contra! h
  obtain ⟨g, hg⟩ : ∃ g, x i g ≠ 0 := by
    by_contra! hall
    exact hi (MonoidAlgebra.ext hall)
  let d (u : I →₀ ℤ[F]) := (u i g).natAbs
  obtain ⟨u, ⟨hu, hpos⟩, hmin⟩ := (measure d).wf.has_min {u | u ∈ N ∧ 0 < d u}
    ⟨x, hx, Int.natAbs_pos.mpr hg⟩
  obtain ⟨y, hy, e⟩ := lift_mod_span (S := Set.range v) (p := p) (v := castVec (ZMod p) u)
    (hs u hu)
  have hyN : y ∈ N := by
    refine (span_le.mpr ?_ : span ℤ[F] (Set.range v) ≤ N) hy
    rintro _ ⟨j, rfl⟩
    exact hv j
  obtain ⟨z, hz⟩ := mod_vec_zero (x := u - y) (p := p) (by rw [map_sub, e, sub_self])
  have hzN : z ∈ N := hsat z (by rw [← hz]; exact sub_mem hu hyN)
  have hi' := DFunLike.congr_fun hz i
  rw [Finsupp.sub_apply, zero_in_span h hy, sub_zero, Finsupp.smul_apply] at hi'
  have ed : d u = p * d z := by
    unfold d
    rw [hi', MonoidAlgebra.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [ed] at hpos
  have hpos' := Nat.pos_of_mul_pos_left hpos
  apply hmin z ⟨hzN, hpos'⟩
  change d z < d u
  rw [ed]
  simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos'

variable [Infinite I] {k : Type*} [Field k]

/-- Pull a coordinate of a field basis back along the projection to the
summand. Its values on the excluded coordinate vectors are all zero. -/
theorem unused_coordinate
    (E : (I →₀ ℤ[F]) →ₗ[ℤ[F]] N) (he : ∀ x : N, E x = x)
    (hlarge : ∀ A : Set I, #A < #I → ∃ i ∉ A, ∃ x ∈ N, x i ≠ 0)
    (b : Basis J k[F] (over k N)) (hb : ∀ j, ∃ x ∈ N, castVec k x = (b j).val)
    (hdet : ∀ v : J → I →₀ ℤ[F], (∀ j, v j ∈ N) →
      (∀ x ∈ N, castVec k x ∈ span k[F] (castVec k '' Set.range v)) →
      ∀ i x, x ∈ N → x i ≠ 0 → ∃ j, v j i ≠ 0)
    (A : Set I) (hA : #A < #I) :
    ∃ x ∈ N, ∃ f : (I →₀ ℤ[F]) →ₛₗ[castCoeff (F := F) k] k[F],
      (∀ i ∈ A, f (Finsupp.single i 1) = 0) ∧ f x = 1 := by
  classical
  choose v hv hvb using hb
  have sp := (ambient_basis b).2
  have ev : castVec k ∘ v = (over k N).subtype ∘ b := funext hvb
  rw [← ev, Set.range_comp] at sp
  have hs (x) (hx : x ∈ N) : castVec k x ∈ span k[F] (castVec k '' Set.range v) := by
    rw [sp]
    exact castVec_mem k hx
  let L : (I →₀ ℤ[F]) →ₛₗ[castCoeff (F := F) k] (over k N) :=
    LinearMap.codRestrict _ ((castVec k).comp (N.subtype.comp E))
      (fun x => castVec_mem k (E x).property)
  let used (i : A) := (b.repr (L (Finsupp.single i.val 1))).support
  let cover (i : A) := (used i).biUnion fun j => (v j).support
  obtain ⟨i, hi, x, hx, hxi⟩ := hlarge _ (small_union hA cover)
  obtain ⟨j, hj⟩ := hdet v hv hs i x hx hxi
  refine ⟨v j, hv j, (b.coord j).comp L, ?_, ?_⟩
  · intro l hl
    apply Finsupp.notMem_support_iff.mp
    intro hm
    exact hi (Set.mem_iUnion.mpr ⟨⟨l, hl⟩, Finset.mem_biUnion.mpr
      ⟨j, hm, Finsupp.mem_support_iff.mpr hj⟩⟩)
  · have eq : L (v j) = b j := by
      apply Subtype.ext
      change castVec k (E (v j)).val = _
      rw [show E (v j) = ⟨v j, hv j⟩ from he ⟨v j, hv j⟩]
      exact hvb j
    rw [LinearMap.comp_apply, eq, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same]

end ZFModule
