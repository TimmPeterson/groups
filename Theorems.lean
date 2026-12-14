import Groups.Finite
import Groups.Swindle
import Groups.Triangular
import Groups.Unimodular
import Groups.Hall.Category
import Groups.Hall.Counterexample

open ZFModule
open scoped MonoidAlgebra

/-- Every projective module over the integral group ring of a free group
is free, with no restriction on the number of generators of either object. -/
theorem Module.Projective.free_of_isFreeGroup (F : Type*) [Group F] [IsFreeGroup F]
    (P : Type*) [AddCommMonoid P] [Module ℤ[F] P] [Module.Projective ℤ[F] P] :
    Module.Free ℤ[F] P := by
  obtain ⟨I, N, e, E, he, hlarge⟩ := presentation ℤ[F] P
  suffices Module.Free ℤ[F] N from Module.Free.of_equiv e.symm
  cases finite_or_infinite I with
  | inl hfin =>
    letI : Module.Finite ℤ[F] (I →₀ ℤ[F]) := Module.Finite.of_basis Finsupp.basisSingleOne
    have hfg : N.FG := Module.Finite.iff_fg.mp
      (Module.Finite.of_surjective E (fun x => ⟨x.val, he x⟩))
    exact finite_free N hfg (saturated E he)
  | inr hinf =>
    obtain ⟨T, ht⟩ := epimorphism N (unimodular_pair E he hlarge)
    exact swindle N E he T ht

universe u v

/-- Every free metabelian group of infinite rank contains a retract which
is not a free metabelian group. The isomorphism specifies the rank by X. -/
theorem exists_nonfree_metabelian_retract (X : Type u) [Infinite X]
    (G : Type v) [Group G]
    (e : G ≃* (FreeGroup X ⧸ derivedSeries (FreeGroup X) 2)) :
    ∃ H : Subgroup G, IsMulCommutative (commutator H) ∧ ¬ IsFreeMetabelian H ∧
      ∃ r : G →* H, ∀ h : H, r h.val = h := by
  obtain ⟨P, _, q, j, hj, hn⟩ := Hall.split_example.{u,v} X
  let i := e.symm.toMonoidHom.comp j
  let p := q.comp e.toMonoidHom
  have hp (x : P) : p (i x) = x := by
    change q (e (e.symm (j x))) = x
    rw [e.apply_symm_apply, hj]
  letI : IsMulCommutative (commutator G) :=
    Hall.metabelian_image (f := e.symm.toMonoidHom) e.symm.surjective
  refine ⟨i.range, Hall.metabelian_subgroup _, ?_, i.rangeRestrict.comp p, ?_⟩
  · rintro ⟨Y, ⟨a⟩⟩
    have hi : Function.Injective i := (show Function.LeftInverse p i from hp).injective
    let b := MulEquiv.ofBijective i.rangeRestrict
      ⟨fun _ _ h => hi (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
    exact hn Y (a.symm.trans b.symm)
  · rintro ⟨_,x,rfl⟩
    apply Subtype.ext
    change i (p (i x)) = i x
    rw [hp]

/-- There is a projective object in the category of metabelian groups
whose underlying group is not free metabelian. -/
theorem exists_projective_nonfree_metabelian :
    ∃ G : MetabelianGrp.{u}, CategoryTheory.Projective G ∧ ¬ IsFreeMetabelian G.obj := by
  let X := ULift.{u} ℕ
  obtain ⟨H, hH, hn, r, hr⟩ := exists_nonfree_metabelian_retract X
    (Hall.FreeMeta X) (MulEquiv.refl _)
  exact ⟨⟨GrpCat.of H, hH⟩, Hall.projective_retract H hH r hr, hn⟩
