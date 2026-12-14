import Groups.Hall.Shell
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
Pass from labelled cells to a common zero by uniform continuity.
The two cubes in each block have radii 1/4 and 2 in the maximum norm.
-/

namespace Hall.Grid

noncomputable section

def radius (b : Bool) : ℝ := if b then 1 / 4 else 2
def label (r : ℝ) : ℤ := if 0 < r then 1 else 0
private def mesh (n k : ℕ) : ℝ := k / (4 * (n : ℝ)) - 2

private lemma mono_mesh {n : ℕ} (hn : 0 < (n : ℝ)) : Monotone (mesh n) :=
  fun _ _ h => sub_le_sub_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) _

private lemma mesh_low {n : ℕ} (hn : 0 < (n : ℝ)) (b : Bool) :
    mesh n (low n b) = -radius b := by
  cases b <;> simp [mesh, low, radius]
  field_simp
  ring

private lemma mesh_high {n : ℕ} (hn : 0 < (n : ℝ)) (b : Bool) :
    mesh n (high n b) = radius b := by
  cases b <;> simp [mesh, high, radius] <;> field_simp <;> ring

private lemma label_ne {r s : ℝ} (h : label s ≠ label r) : dist r 0 ≤ dist r s := by
  rw [Real.dist_0_eq_abs, Real.dist_eq]
  unfold label at h
  split at h <;> split at h <;> first | contradiction |
    (rw [abs_le]; constructor <;> linarith [le_abs_self (r-s), neg_le_abs (r-s)])

variable {J : Type*} [Fintype J]

/-- A multidimensional intermediate value theorem with a hole in each block. -/
theorem shell_zero (F : (J × Fin 3 → ℝ) → J × Fin 3 → ℝ) (hc : Continuous F)
    (hf : ∀ (i : J × Fin 3) (x : J × Fin 3 → ℝ) (b : Bool),
      (∀ k, |x (i.1, k)| ≤ radius b) →
      (x i = -radius b → label (F x i) = leftLabel b) ∧
      (x i = radius b → label (F x i) = rightLabel b)) :
    ∃ x, (∀ j, ∃ k, (1 : ℝ) / 4 ≤ |x (j,k)|) ∧ F x = 0 := by
  let C := Set.Icc (fun _ : J × Fin 3 => (-2 : ℝ)) (fun _ => 2)
  let K := C ∩ {x | ∀ j, ∃ k, (1 : ℝ) / 4 ≤ |x (j,k)|}
  have hC : IsCompact C := isCompact_Icc
  have hK : IsCompact K := by
    apply hC.inter_right
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro j
    rw [Set.setOf_exists]
    exact isClosed_iUnion_of_finite fun k => isClosed_le continuous_const (continuous_apply _).abs
  by_contra! h
  obtain ⟨ε, hε, hlower⟩ := hK.exists_forall_le' (hc.dist (continuous_const (y := 0))).continuousOn
    (a := 0) (fun x hx => dist_pos.mpr (h x hx.2))
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hC.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let n := m + 1
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hnδ : 1 / (4 * (n : ℝ)) < δ := by
    apply lt_of_le_of_lt _ hm
    apply one_div_le_one_div_of_le (by positivity)
    dsimp [n]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) m)]
  let p (x : J × Fin 3 → ℕ) := fun i => mesh n (x i)
  let f (i : J × Fin 3) (x : J × Fin 3 → ℕ) := label (F (p x) i)
  have hface (b : J → Bool) (i : J × Fin 3) (x : J × Fin 3 → ℕ)
      (hx : ∀ k, low n (b k.1) ≤ x k ∧ x k ≤ high n (b k.1)) :
      (x i = low n (b i.1) → f i x = leftLabel (b i.1)) ∧
      (x i = high n (b i.1) → f i x = rightLabel (b i.1)) := by
    have hh := hf i (p x) (b i.1) fun k => by
      apply abs_le.mpr
      rw [← mesh_low hn, ← mesh_high hn]
      exact ⟨mono_mesh hn (hx (i.1,k)).1, mono_mesh hn (hx (i.1,k)).2⟩
    exact ⟨fun he => hh.1 (by simp only [p, he, mesh_low hn]),
      fun he => hh.2 (by simp only [p, he, mesh_high hn])⟩
  obtain ⟨x, hx, hout, hall⟩ := shell_cell n f hface
  have hmem (y) (hy : ∀ i, y i ≤ 16 * n) : p y ∈ C := by
    constructor
    · intro i
      exact (mesh_low hn false).symm.le.trans (mono_mesh hn (Nat.zero_le (y i)))
    · intro i
      exact (mono_mesh hn (hy i)).trans (mesh_high hn false).le
  have hpx : p x ∈ K := by
    refine ⟨hmem x (fun i => (hx i).le), fun j => ?_⟩
    obtain ⟨k, hk⟩ := hout j
    use k
    rcases hk with hk | hk
    · have hle : p x (j,k) ≤ -radius true := (mono_mesh hn hk.le).trans (mesh_low hn true).le
      change p x (j,k) ≤ -(1 / 4 : ℝ) at hle
      linarith [neg_le_abs (p x (j,k))]
    · exact (mesh_high hn true).symm.le.trans ((mono_mesh hn hk).trans (le_abs_self _))
  apply (not_lt.mpr (hlower (p x) hpx))
  apply (dist_pi_lt_iff hε).mpr
  intro i
  obtain ⟨y, hy, hne⟩ := hall i
  have hpy := hmem y fun j => by
    have h₁ := hy j
    have h₂ := hx j
    omega
  have hd : dist (p x) (p y) < δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro j
    rcases hy j with hj | ⟨_, hj⟩
    · simpa [p, hj] using hδ
    · have hle : x j ≤ y j := by omega
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (mono_mesh hn hle))]
      dsimp [p, mesh]
      rw [hj, Nat.cast_add, Nat.cast_one, add_div]
      linarith
  exact lt_of_le_of_lt (label_ne hne) ((dist_pi_lt_iff hε).mp (hu _ hpx.1 _ hpy hd) i)

end
end Hall.Grid
