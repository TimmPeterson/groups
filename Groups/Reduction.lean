import Groups.Cluster
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Reduction of a relation over a free group algebra

A nontrivial relation between nonzero vectors allows a single elementary
column operation that strictly decreases the width of one vector. The
operation only uses vectors earlier in the order by width, with arbitrary
tie-breaking. This last assertion is important for infinite families.
-/

noncomputable section
namespace ZFModule

open Finset Submodule
open scoped Classical MonoidAlgebra

variable {F I J k : Type*} [Group F] [Field k]

/-- The vertices at which at least one coordinate has nonzero coefficient. -/
def vertices (v : I →₀ k[F]) : Finset F :=
  v.support.biUnion fun i => (v i).coeff.support

lemma mem_vertices {v : I →₀ k[F]} {x : F} :
    x ∈ vertices v ↔ ∃ i, (v i) x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact ⟨i, Finsupp.mem_support_iff.mp hi⟩
  · rintro ⟨i, hi⟩
    refine mem_biUnion.mpr ⟨i, Finsupp.mem_support_iff.mpr ?_, Finsupp.mem_support_iff.mpr hi⟩
    intro he
    rw [he] at hi
    exact hi rfl

lemma vertices_nonempty {v : I →₀ k[F]} (hv : v ≠ 0) : (vertices v).Nonempty := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hv
  have hn : (v i).coeff ≠ 0 := by simpa using Finsupp.mem_support_iff.mp hi
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hn
  exact ⟨x, mem_vertices.mpr ⟨i, Finsupp.mem_support_iff.mp hx⟩⟩

lemma vertices_single_smul (v : I →₀ k[F]) (g : F) (c : k) :
    vertices (MonoidAlgebra.single g c • v) ⊆ shift g (vertices v) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_vertices.mp hx
  rw [Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.single_mul_apply] at hi
  exact mem_shift.mpr ⟨g⁻¹ * x, mem_vertices.mpr ⟨i, right_ne_zero_of_mul hi⟩,
    mul_inv_cancel_left g x⟩

private lemma in_sum {L : Type*} {w : L → I →₀ k[F]} {U : Finset L} {x : F}
    (hx : x ∈ vertices (∑ u ∈ U, w u)) : ∃ u ∈ U, x ∈ vertices (w u) := by
  obtain ⟨i, hi⟩ := mem_vertices.mp hx
  let f : (I →₀ k[F]) →+ k :=
    (Finsupp.applyAddHom x).comp (MonoidAlgebra.coeffAddEquiv.toAddMonoidHom.comp
      (Finsupp.applyAddHom i))
  change f (∑ u ∈ U, w u) ≠ 0 at hi
  rw [map_sum] at hi
  obtain ⟨u, hu, he⟩ := exists_ne_zero_of_sum_ne_zero hi
  exact ⟨u, hu, mem_vertices.mpr ⟨i, he⟩⟩

private lemma expand_relation (v : J → I →₀ k[F]) (hd : ¬ LinearIndependent k[F] v) :
    ∃ (s : Finset (Σ _ : J, F)) (c : (Σ _ : J, F) → k), s.Nonempty ∧
      (∀ u ∈ s, c u ≠ 0) ∧ ∑ u ∈ s, MonoidAlgebra.single u.2 (c u) • v u.1 = 0 := by
  rw [linearIndependent_iff'] at hd
  push Not at hd
  obtain ⟨s, r, h, i, hi, hne⟩ := hd
  refine ⟨s.sigma (fun i => (r i).coeff.support), fun u => (r u.1) u.2, ?_, ?_, ?_⟩
  · have hn : (r i).coeff ≠ 0 := by simpa using hne
    obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr hn
    exact ⟨⟨i, g⟩, mem_sigma.mpr ⟨hi, hg⟩⟩
  · exact fun u hu => Finsupp.mem_support_iff.mp (mem_sigma.mp hu).2
  · rw [sum_sigma, ← h]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [← sum_smul, show (∑ g ∈ (r j).coeff.support, MonoidAlgebra.single g (r j g)) =
      r j from MonoidAlgebra.sum_single _]

variable [IsFreeGroup F]

theorem shorten [LinearOrder J] (v : J → I →₀ k[F]) (hne : ∀ i, v i ≠ 0)
    (hd : ¬ LinearIndependent k[F] v) :
    ∃ i, ∃ w ∈ span k[F] (v '' {j | priority (vertices ∘ v) j < priority (vertices ∘ v) i}),
      width (vertices (v i + w)) < width (vertices (v i)) := by
  obtain ⟨s, c, hs, hc, hsum⟩ := expand_relation v hd
  obtain ⟨t, ht, U, hU, htU, hlt, hwidth⟩ :=
    cluster (vertices ∘ v) (fun i => vertices_nonempty (hne i)) s hs
  let f (u : Σ _ : J, F) := MonoidAlgebra.single u.2 (c u) • v u.1
  let a := MonoidAlgebra.single t.2⁻¹ (c t)⁻¹
  have hsmall : width (vertices (∑ u ∈ U, f u)) < width (vertices (v t.1)) := by
    apply hwidth
    · intro x hx
      obtain ⟨u, hu, hxu⟩ := in_sum hx
      exact ⟨u, hu, vertices_single_smul _ _ _ hxu⟩
    · intro x hx
      have he : ∑ u ∈ s \ U, f u = -(∑ u ∈ U, f u) :=
        eq_neg_of_add_eq_zero_left ((sum_sdiff (f := f) hU).trans hsum)
      have hx' : x ∈ vertices (∑ u ∈ s \ U, f u) := by
        rw [he]
        obtain ⟨i, hi⟩ := mem_vertices.mp hx
        exact mem_vertices.mpr ⟨i, by simpa [MonoidAlgebra.neg_apply] using hi⟩
      obtain ⟨u, hu, hxu⟩ := in_sum hx'
      exact ⟨u, (mem_sdiff.mp hu).1, (mem_sdiff.mp hu).2, vertices_single_smul _ _ _ hxu⟩
  refine ⟨t.1, a • ∑ u ∈ U.erase t, f u, ?_, ?_⟩
  · apply Submodule.smul_mem
    refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
    exact subset_span ⟨u.1, hlt u (mem_erase.mp hu).2 (mem_erase.mp hu).1, rfl⟩
  · have e : a • f t = v t.1 := by
      unfold f
      rw [smul_smul]
      simp [a, hc t ht, ← MonoidAlgebra.one_def]
    rw [← e, ← smul_add, add_sum_erase U f htU, e]
    apply lt_of_le_of_lt _ hsmall
    exact width_le fun x hx y hy => dist_lt_width_shift
      (vertices_single_smul _ _ _ hx) (vertices_single_smul _ _ _ hy)

end ZFModule
