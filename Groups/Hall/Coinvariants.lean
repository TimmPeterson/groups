import Groups.Hall.Augmentation

/-!
The kernel condition of §4 in its universal form. Every additive map on
L invariant under translations by A kills the kernel of d. The first
moment on the group ring replaces an explicit identification of I/I².
-/

namespace Hall.Construction

open Finsupp hiding some
noncomputable section

private lemma aug_last (v : L) (n : ℕ) : aug (v.val (some (n,2))) = 0 := by
  have he := T_coord v.val n
  rw [show T v.val = 0 from v.property, zero_apply] at he
  have hs : aug (s (n+1)) = 1 := by
    simp [s_succ, Fin.sum_univ_three, h, pole]
  have ha := congrArg aug he
  rw [map_zero, map_add, map_mul, map_sub, hs, map_one, sub_self, zero_mul, add_zero] at ha
  simpa [Fin.sum_univ_three, h, pole] using ha.symm

private lemma good_or_last (i : C) :
    (∃ j, i = good j) ∨ ∃ n, i = some (n,2) := by
  rcases i with _ | ⟨n,k⟩
  · exact .inl ⟨none, rfl⟩
  · fin_cases k
    · exact .inl ⟨some (n,0), rfl⟩
    · exact .inl ⟨some (n,1), rfl⟩
    · exact .inr ⟨n, rfl⟩

theorem kills_kernel {B : Type*} [AddCommGroup B] (f : L →+ B)
    (hf : ∀ a : A, ∀ v, f (t a • v) = f v) (v : L) (hv : d v = 0) : f v = 0 := by
  obtain ⟨p, hp, _⟩ := splitting
  let w := fun i : I => f (p (E (good i)))
  let φ : A → B := fun a => FreeAbelianGroup.lift w a.toAdd
  have hφ (a b : A) : φ (a*b) = φ a + φ b := (FreeAbelianGroup.lift w).map_add _ _
  have coord (i : C) : f (p (single i (v.val i))) =
      extend φ (boundary (single i (v.val i))) := by
    rw [← smul_single_one, map_smul, invariant_smul f hf, boundary.map_smul, smul_eq_mul]
    rcases good_or_last i with ⟨j,rfl⟩ | ⟨n,rfl⟩
    · change aug _ • w j = extend φ (_ * boundary (E (good j)))
      rw [boundary_good, X, extend_delta_mul φ hφ]
      exact congrArg (fun y => aug (v.val (good j)) • y)
        (FreeAbelianGroup.lift_apply_of w j).symm
    · rw [aug_last, zero_smul]
      simp [boundary, D]
  have hsum : f (p v.val) = extend φ (boundary v.val) := by
    calc
      _ = f (p (v.val.sum Finsupp.single)) := by rw [sum_single]
      _ = extend φ (boundary (v.val.sum Finsupp.single)) := by
        simp only [Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => coord i
      _ = _ := by rw [sum_single]
  rw [hp, show boundary v.val = 0 from hv, map_zero] at hsum
  exact hsum

end
end Hall.Construction
