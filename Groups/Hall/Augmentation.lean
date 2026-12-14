import Groups.Hall.Operator

/-!
The boundary map onto the augmentation ideal (§4). On the first two
coordinates in each block, the obstruction to lifting a basis vector is
divisible by u. The last coordinate disappears after augmentation.
-/

namespace Hall.Construction

open Finsupp hiding some
noncomputable section

lemma T_coord (v : V) (n : ℕ) :
    T v n = (∑ k, h n k * v (some (n,k))) + (1 - s (n+1)) * v (some (n+1,0)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, coe_add, Pi.add_apply, hv, hw, mul_add, Finset.sum_add_distrib]
    ring
  | single i r =>
    rw [T, linearCombination_single]
    cases i with
    | none => simp [col]
    | some p =>
      obtain ⟨m, k⟩ := p
      have main : ∑ j : Fin 3, h n j * single (some (m,k)) r (some (n,j)) =
          if m = n then h n k * r else 0 := by
        by_cases he : m = n
        · subst m
          simp [single_apply]
        · simp [he]
      rw [main, col, smul_apply, add_apply, smul_apply]
      have hprev : prev m n = if m = n + 1 then 1 - s (n + 1) else 0 := by
        cases m with
        | zero => simp [prev]
        | succ m =>
          by_cases he : m = n
          · subst m; simp [prev, e]
          · simp [prev, e, he]
      simp only [e, single_apply, smul_eq_mul, Option.some.injEq, Prod.mk.injEq,
        apply_ite (fun x : W => x n), hprev, zero_apply]
      split_ifs <;> first | ring1 | grind

def good : I → C
  | none => none
  | some (n, k) => some (n, k.castSucc)

def D : C → R
  | none => u
  | some (n,k) => if hk : k.val < 2 then X (some (n,⟨k.val,hk⟩)) else 0

def boundary : V →ₗ[R] R := linearCombination R D

def d : L →ₗ[R] R := boundary.comp L.subtype

@[simp] lemma D_good (i : I) : D (good i) = X i := by
  cases i with
  | none => rfl
  | some p =>
    obtain ⟨n,k⟩ := p
    simp [good, D, k.isLt]

@[simp] lemma boundary_good (i : I) : boundary (E (good i)) = X i := by
  simp [boundary, E]

@[simp] lemma aug_X (i : I) : aug (X i) = 0 := aug_delta _
@[simp] lemma aug_u : aug u = 0 := aug_X _

lemma aug_d (v : L) : aug (d v) = 0 := by
  change aug (boundary v.val) = 0
  generalize v.val = w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
  | single i r =>
    have hd : aug (D i) = 0 := by
      cases i with
      | none => exact aug_u
      | some p => obtain ⟨n,k⟩ := p; simp [D, apply_dite]
    simp [boundary, smul_eq_mul, hd]

private lemma prev_div (n : ℕ) : ∃ w, prev n = u • w := by
  cases n with
  | zero => exact ⟨0, (smul_zero _).symm⟩
  | succ n =>
    have hh : ∃ r, 1 - s (n+1) = u * r := by
      refine ⟨-(u * s n ^ 2 * (X (index n 0) ^ 2 + X (index n 1) ^ 2 + X (index n 2) ^ 2)
        + 2 * s n * X (index n 2)), ?_⟩
      simp only [s_succ, Fin.sum_univ_three, h, pole, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, if_false, if_true]
      ring
    obtain ⟨r, hr⟩ := hh
    exact ⟨r • e n, by rw [prev, hr, mul_smul]⟩

lemma lift_good (i : I) : ∃ v : L, ∃ z, v.val = E (good i) - u • z := by
  have hc : ∃ w, T (E (good i)) = u • w := by
    rw [T_E]
    cases i with
    | none => exact ⟨0, (smul_zero _).symm⟩
    | some p =>
      obtain ⟨n,k⟩ := p
      obtain ⟨w, hw⟩ := prev_div n
      refine ⟨(s n * X (index n k.castSucc)) • e n +
        (if k.castSucc = 0 then w else 0), ?_⟩
      have hk : k.castSucc ≠ (2 : Fin 3) := by fin_cases k <;> decide
      simp only [good, col, h, pole, if_neg hk, zero_add, hw, smul_add, mul_smul]
      split <;> simp
  obtain ⟨p, _, hp⟩ := splitting
  obtain ⟨w, hw⟩ := hc
  exact ⟨p _, hp _ w hw⟩

def distinguished : L := ⟨E none, T_E none⟩

@[simp] lemma d_distinguished : d distinguished = u := boundary_good none

lemma d_surj (a : A) : ∃ v, d v = delta a := by
  induction a using base_induction with
  | one => exact ⟨0, by simp⟩
  | basis i =>
    obtain ⟨v, z, hv⟩ := lift_good i
    refine ⟨v + boundary z • distinguished, ?_⟩
    have he : d v = X i - u * boundary z := by
      change boundary v.val = _
      rw [hv, map_sub, boundary_good, map_smul, smul_eq_mul]
    rw [map_add, he, map_smul, d_distinguished, smul_eq_mul, mul_comm (boundary z),
      sub_add_cancel]
    rfl
  | inv a ha =>
    obtain ⟨v, hv⟩ := ha
    exact ⟨(-t a⁻¹) • v, by rw [map_smul, hv, smul_eq_mul, neg_mul, delta_inv]⟩
  | mul a b ha hb =>
    obtain ⟨v, hv⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨v + t a • w, by rw [map_add, map_smul, hv, hw, smul_eq_mul, delta_mul]⟩

end
end Hall.Construction
