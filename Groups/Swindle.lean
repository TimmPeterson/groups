import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Prod
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The Eilenberg swindle for an infinite free module

All equivalences in this argument work over a possibly noncommutative ring.
-/

namespace ZFModule

open Cardinal

variable {R I M K : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup K] [Module R K]

private lemma split_surjection (r : M →ₗ[R] K) (s : K →ₗ[R] M) (h : ∀ x, r (s x) = x) :
    Nonempty (M ≃ₗ[R] K × LinearMap.ker r) := by
  let f := s.coprod (LinearMap.ker r).subtype
  suffices Function.Bijective f from ⟨(LinearEquiv.ofBijective f this).symm⟩
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ he
    change s x + y.val = 0 at he
    have hx : x = 0 := by
      simpa only [map_add, h, r.map_coe_ker, map_zero, add_zero] using congrArg r he
    rw [hx, map_zero, zero_add] at he
    exact Prod.ext hx (Subtype.ext he)
  · intro x
    have hx : x - s (r x) ∈ LinearMap.ker r := by
      rw [LinearMap.mem_ker, map_sub, h, sub_self]
    exact ⟨(r x, ⟨_, hx⟩), add_sub_cancel _ _⟩

private lemma split_copies (R M K : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup K] [Module R K] :
    Nonempty ((ℕ →₀ M × K) ≃ₗ[R] (ℕ →₀ M) × (ℕ →₀ K)) := by
  let f : (ℕ →₀ M × K) →ₗ[R] (ℕ →₀ M) × (ℕ →₀ K) :=
    (Finsupp.mapRange.linearMap (LinearMap.fst R M K)).prod
      (Finsupp.mapRange.linearMap (LinearMap.snd R M K))
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro x y he
    exact Finsupp.ext fun i => Prod.ext
      (DFunLike.congr_fun (congrArg Prod.fst he) i) (DFunLike.congr_fun (congrArg Prod.snd he) i)
  · rintro ⟨x, y⟩
    refine ⟨Finsupp.mapRange.linearMap (LinearMap.inl R M K) x +
      Finsupp.mapRange.linearMap (LinearMap.inr R M K) y, ?_⟩
    apply Prod.ext
    · exact Finsupp.ext fun i => add_zero (x i)
    · exact Finsupp.ext fun i => zero_add (y i)

private lemma absorb [Infinite I] (e : (I →₀ R) ≃ₗ[R] M × K) :
    Nonempty (((I →₀ R) × K) ≃ₗ[R] (I →₀ R)) := by
  have hc : #I = #(ℕ × I) := by simp [mk_prod]
  obtain ⟨indices⟩ := Cardinal.eq.mp hc
  obtain ⟨split⟩ := split_copies R M K
  let copies : (I →₀ R) ≃ₗ[R] (ℕ →₀ M) × (ℕ →₀ K) :=
    Finsupp.mapDomain.linearEquiv R R indices ≪≫ₗ Finsupp.curryLinearEquiv R ≪≫ₗ
      Finsupp.mapRange.linearEquiv e ≪≫ₗ split
  let shift : ((ℕ →₀ K) × K) ≃ₗ[R] (ℕ →₀ K) :=
    (LinearEquiv.refl R _).prodCongr (Finsupp.LinearEquiv.finsuppUnique R K PUnit.{1}).symm ≪≫ₗ
      (Finsupp.sumFinsuppLEquivProdFinsupp R).symm ≪≫ₗ
      Finsupp.mapDomain.linearEquiv K R Equiv.natSumPUnitEquivNat
  exact ⟨copies.prodCongr (LinearEquiv.refl R K) ≪≫ₗ LinearEquiv.prodAssoc R _ _ _ ≪≫ₗ
    (LinearEquiv.refl R _).prodCongr shift ≪≫ₗ copies.symm⟩

/-- A summand of an infinite free module which maps onto the entire
free module is itself free. -/
theorem swindle [Infinite I] (N : Submodule R (I →₀ R)) (E : (I →₀ R) →ₗ[R] N)
    (he : ∀ x : N, E x = x) (T : N →ₗ[R] (I →₀ R)) (ht : Function.Surjective T) :
    Module.Free R N := by
  obtain ⟨s, hs⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
  obtain ⟨e⟩ := split_surjection T s (fun x => DFunLike.congr_fun hs x)
  obtain ⟨d⟩ := split_surjection E N.subtype he
  let c : (I →₀ R) ≃ₗ[R] ((LinearMap.ker E) × (I →₀ R)) × LinearMap.ker T :=
    d ≪≫ₗ LinearEquiv.prodComm R _ _ ≪≫ₗ (LinearEquiv.refl R _).prodCongr e ≪≫ₗ
      (LinearEquiv.prodAssoc R _ _ _).symm
  obtain ⟨a⟩ := absorb (M := LinearMap.ker E × (I →₀ R)) (K := LinearMap.ker T) c
  exact Module.Free.of_equiv (e ≪≫ₗ a).symm

end ZFModule
