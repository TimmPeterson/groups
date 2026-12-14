import Groups.Hall.Lifting
import Groups.Hall.Free
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
If a group of pairs is free metabelian then the vectors of its free
generators form a module basis. Generation follows from the crossed
homomorphism law. For independence, send the generators to the standard
basis in a split extension and apply the linear extension lemma.
-/

namespace Hall.Fiber

open scoped MonoidAlgebra
open Finsupp hiding some
noncomputable section

variable {A M Y : Type*} [CommGroup A] [AddCommGroup M] [Module ℤ[A] M]
  [Module.Projective ℤ[A] M] {d : M →ₗ[ℤ[A]] ℤ[A]}

theorem module_free_of_equiv (hs : ∀ a, ∃ v, d v = delta a) (ha : ∀ v, aug (d v) = 0)
    (e : FreeMeta Y ≃* Fiber d) : Module.Free ℤ[A] M := by
  let b (i : Y) := e (FreeMeta.basis i)
  let f := linearCombination ℤ[A] (fun i => (b i).v)
  have he (i : Y) : f (single i 1) = (b i).v := by simp [f]
  have hsurj : Function.Surjective f := by
    intro x
    change x ∈ f.range
    refine additive_induction (P := fun y => y ∈ f.range) hs ha ?_
      (fun _ _ => f.range.add_mem) (fun _ => f.range.neg_mem) x
    intro g
    obtain ⟨y,rfl⟩ := e.surjective g
    induction y using FreeMeta.induction with
    | one => rw [map_one, one_v]; exact f.range.zero_mem
    | gen i => exact ⟨single i 1, he i⟩
    | inv a ha' =>
      rw [map_inv, inv_v]
      exact f.range.neg_mem (f.range.smul_mem _ ha')
    | mul a b ha' hb' =>
      rw [map_mul, mul_v]
      exact f.range.add_mem ha' (f.range.smul_mem _ hb')
  let d' := LinearMap.fst ℤ[A] ℤ[A] (Y →₀ ℤ[A])
  let g (i : Y) : Fiber d' := ⟨(b i).a, (delta (b i).a, single i 1), rfl⟩
  let j := FreeMeta.lift g
  have hj (i : Y) : j (FreeMeta.basis i) = g i := FreeMeta.lift_basis g i
  have heq : (proj d').comp j = (proj d).comp e.toMonoidHom := by
    apply FreeMeta.hom_ext
    intro i
    rw [MonoidHom.comp_apply, hj]
    rfl
  let ψ := j.comp e.symm.toMonoidHom
  have hψ (x : Fiber d) : (ψ x).a = x.a := by
    have := DFunLike.congr_fun heq (e.symm x)
    simpa [ψ] using this
  let z (x : Fiber d) := (ψ x).v.2
  have hz (x y : Fiber d) : z (x*y) = z x + t x.a • z y := by
    unfold z
    rw [map_mul, mul_v, hψ]
    rfl
  obtain ⟨F,hF⟩ := linear_extension hs ha z hz
  have hleft : F.comp f = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    change F (f (single i 1)) = single i 1
    rw [he, hF]
    change (j (e.symm (e (FreeMeta.basis i)))).v.2 = _
    rw [e.symm_apply_apply, hj]
  have hinj : Function.Injective f :=
    (show Function.LeftInverse F f from fun x => DFunLike.congr_fun hleft x).injective
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)

end
end Hall.Fiber
