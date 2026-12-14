import Groups.Hall.Evaluation

/-!
No basis exists for L (§3). If a basis existed then every basis vector
would occur in the expansion of the distinguished vector. We contradict
this directly using a coordinate outside the support of those vectors.
-/

namespace Hall.Construction

open Finsupp hiding some
noncomputable section

/-- A functional killing the distinguished vector cannot take the value one. -/
lemma no_unit (f : L →ₗ[R] R) (hf : f distinguished = 0) (v : L) : f v ≠ 1 := by
  obtain ⟨p,hp,_⟩ := splitting
  obtain ⟨φ,hφ⟩ := common_zero v
  have he (i : C) : φ (f (p (single i (v.val i)))) = 0 := by
    rw [← smul_single_one, p.map_smul, f.map_smul, smul_eq_mul, map_mul]
    rcases i with _ | ⟨n,k⟩
    · change _ * φ (f (p distinguished.val)) = 0
      rw [hp, hf, map_zero, mul_zero]
    · rw [hφ, zero_mul]
  have hz : φ (f (p (v.val.sum Finsupp.single))) = 0 := by
    simp only [Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => he i
  intro hv
  rw [sum_single, hp, hv, map_one] at hz
  exact one_ne_zero hz

theorem not_free : ¬ Module.Free R L := by
  classical
  intro hfree
  let b := Module.Free.chooseBasis R L
  let S := (b.repr distinguished).support
  have hall (j) : j ∈ S := by
    by_contra hj
    have hz : b.coord j distinguished = 0 := notMem_support_iff.mp hj
    exact no_unit _ hz (b j) (by rw [Module.Basis.coord_apply, b.repr_self, single_eq_same])
  obtain ⟨n, hn⟩ := (S.biUnion fun j => (b j).val.support.image block).exists_notMem
  let i : I := some (n,0)
  let coord : L →ₗ[R] R := (lapply (good i)).comp L.subtype
  have hz : coord = 0 := by
    apply b.ext
    intro j
    change (b j).val (good i) = 0
    exact notMem_support_iff.mp fun hj => hn (Finset.mem_biUnion.mpr
      ⟨j, hall j, Finset.mem_image_of_mem block hj⟩)
  obtain ⟨v,z,hv⟩ := lift_good i
  have h0 : v.val (good i) = 0 := DFunLike.congr_fun hz v
  rw [hv, sub_apply, E, single_eq_same, smul_apply, smul_eq_mul] at h0
  have := congrArg aug h0
  simp at this

end
end Hall.Construction
