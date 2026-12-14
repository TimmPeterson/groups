import Groups.Hall.Augmentation
import Groups.Hall.Spheres

/-!
Simultaneous vanishing of the coordinates on all triples (§2). We use u = 4,
and truncate the values of generators below at 1/4 to have an everywhere
continuous family of ring maps. The truncation is inactive on unit spheres.
-/

namespace Hall.Construction

open scoped MonoidAlgebra
noncomputable section

variable {m : ℕ}

private def raw (p : Fin m × Fin 3 → ℝ) : I → ℝ
  | none => 5
  | some (a,_) =>
    if ha : a / 3 < m then
      1 + (p (⟨a/3,ha⟩, ⟨a%3, Nat.mod_lt _ (by decide)⟩) -
        (if a % 3 = 2 then 1 else 0)) / 4
    else 1

private def value (p : Fin m × Fin 3 → ℝ) (i : I) : ℝˣ :=
  Units.mk0 (max (1 / 4) (raw p i)) (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))

private def ev (p : Fin m × Fin 3 → ℝ) : R →ₐ[ℤ] ℝ :=
  MonoidAlgebra.lift ℤ ℝ A ((Units.coeHom ℝ).comp (abLift (value p)))

private lemma ev_t (p : Fin m × Fin 3 → ℝ) (a : A) :
    ev p (t a) = ↑(abLift (value p) a) := MonoidAlgebra.lift_of _ _

private lemma ev_X (p : Fin m × Fin 3 → ℝ) (i : I) :
    ev p (X i) = max (1 / 4) (raw p i) - 1 := by
  rw [X, delta, map_sub, map_one, ev_t, abLift_gen]
  rfl

private lemma continuous_ev (r : R) : Continuous fun p : Fin m × Fin 3 → ℝ => ev p r := by
  induction r using ring_induction with
  | zero => simp [continuous_const]
  | add r s hr hs => simp only [map_add]; exact hr.add hs
  | neg r hr => simp only [map_neg]; exact hr.neg
  | basis a =>
    simp only [ev_t]
    induction a using base_induction with
    | one => simp [continuous_const]
    | basis i =>
      simp only [abLift_gen, value, Units.val_mk0]
      apply Continuous.max continuous_const
      cases i with
      | none => exact continuous_const
      | some q =>
        obtain ⟨a,k⟩ := q
        by_cases ha : a / 3 < m <;> simp only [raw, ha, dite_true, dite_false] <;> fun_prop
    | inv a ha =>
      simp only [map_inv, Units.val_inv_eq_inv_val]
      exact ha.inv₀ (fun _ => Units.ne_zero _)
    | mul a b ha hb => simp only [map_mul, Units.val_mul]; exact ha.mul hb

private lemma ev_step (p : Fin m × Fin 3 → ℝ) (hp : ∀ j, inner3 p p j = 1)
    (n : ℕ) (hn : n < m) (hs : ev p (s n) = 1) (k : Fin 3) :
    ev p (h n k) = p (⟨n,hn⟩,k) := by
  have hu : ev p u = 4 := by rw [u, ev_X, raw]; norm_num [max_def]
  have hraw : raw p (index n k) = 1 + (p (⟨n,hn⟩,k) - (if k = 2 then 1 else 0)) / 4 := by
    have hd : (3*n + k.val) / 3 = n := by omega
    have hr : (3*n + k.val) % 3 = k.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    simp [index, raw, hd, hr, hn, Fin.ext_iff]
  have hk := sq_le_inner3 p ⟨n,hn⟩ k
  rw [hp] at hk
  have hle : (1:ℝ) / 4 ≤ raw p (index n k) := by
    rw [hraw]
    split <;> nlinarith
  rw [h, map_add, map_mul, map_mul, hs, hu, ev_X, max_eq_right hle, hraw, pole]
  split <;> simp only [map_one, map_zero] <;> ring

private lemma ev_s (p : Fin m × Fin 3 → ℝ) (hp : ∀ j, inner3 p p j = 1)
    (n : ℕ) (hn : n ≤ m) : ev p (s n) = 1 := by
  induction n with
  | zero => exact map_one _
  | succ n ih =>
    have hnm : n < m := hn
    rw [s_succ, map_sum, ← hp ⟨n,hnm⟩, inner3]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_pow, ev_step p hp n hnm (ih hnm.le) j, sq]

private lemma finite_zero (v : L) (m : ℕ) :
    ∃ φ : R →ₐ[ℤ] ℝ, ∀ n < m, ∀ k, φ (v.val (some (n,k))) = 0 := by
  let w (p : Fin m × Fin 3 → ℝ) (i : Fin m × Fin 3) :=
    ev p (v.val (some (i.1.val, i.2)))
  have ht (p) (hp : ∀ j, inner3 p p j = 1) (j : Fin m) : inner3 p (w p) j = 0 := by
    have he := T_coord v.val j.val
    rw [show T v.val = 0 from v.property, Finsupp.zero_apply] at he
    have ha := congrArg (ev p) he
    rw [map_zero, map_add, map_mul, map_sub, map_one, ev_s p hp _ j.isLt,
      sub_self, zero_mul, add_zero, map_sum] at ha
    rw [ha]
    unfold inner3
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, ev_step p hp j.val j.isLt (ev_s p hp _ j.isLt.le) k]
  obtain ⟨p, _, hz⟩ := tangent_zero w (continuous_pi (fun i => continuous_ev _)) ht
  exact ⟨ev p, fun n hn k => congrFun hz (⟨n,hn⟩, k)⟩

def block : C → ℕ
  | none => 0
  | some (n,_) => n

/-- All coordinates except the distinguished one vanish at a common real point. -/
theorem common_zero (v : L) :
    ∃ φ : R →ₐ[ℤ] ℝ, ∀ n k, φ (v.val (some (n,k))) = 0 := by
  obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range (v.val.support.image block)
  obtain ⟨φ, hφ⟩ := finite_zero v m
  refine ⟨φ, fun n k => ?_⟩
  by_cases hv : some (n,k) ∈ v.val.support
  · exact hφ n (Finset.mem_range.mp (hm (Finset.mem_image_of_mem block hv))) k
  · rw [Finsupp.notMem_support_iff.mp hv, map_zero]

end
end Hall.Construction
