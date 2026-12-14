import Groups.Hall.Epimorphism
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
Projectivity in the full subcategory of metabelian groups, with categorical
epimorphisms. First prove their surjectivity, then lift the free generators.
-/

open CategoryTheory

/-- The full subcategory of groups with abelian commutator subgroup. -/
abbrev MetabelianGrp :=
  ObjectProperty.FullSubcategory
    (fun G : GrpCat => IsMulCommutative (commutator G))

namespace Hall

universe u

variable {X Y : MetabelianGrp.{u}}

private lemma hom_ext {f g : X ⟶ Y} (h : ∀ x, f.hom.hom x = g.hom.hom x) : f = g :=
  ObjectProperty.hom_ext _ (GrpCat.hom_ext (MonoidHom.ext h))

private def hom {X Y : MetabelianGrp.{u}} (f : X.obj →* Y.obj) : X ⟶ Y :=
  ObjectProperty.homMk (GrpCat.ofHom f)

theorem surjective_of_epi (f : X ⟶ Y) [Epi f] : Function.Surjective f.hom.hom := by
  letI : IsMulCommutative (commutator Y.obj) := Y.property
  apply surjective_of_cancel
  intro T _ ht g h he
  let Z : MetabelianGrp := ⟨GrpCat.of T, ht⟩
  let a : Y ⟶ Z := hom g
  let b : Y ⟶ Z := hom h
  have hab : a = b := (cancel_epi f).mp (hom_ext fun x => DFunLike.congr_fun he x)
  exact congrArg (fun k : Y ⟶ Z => k.hom.hom) hab

/-- Free metabelian groups are projective for all categorical epimorphisms. -/
theorem projective_free (S : Type u) :
    Projective (⟨GrpCat.of (FreeMeta S), freeMeta_metabelian S⟩ : MetabelianGrp) := by
  constructor
  intro E X f e he
  letI : IsMulCommutative (commutator E.obj) := E.property
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp (surjective_of_epi e)
  let a (i : S) := s (f.hom.hom (FreeMeta.basis i))
  refine ⟨hom (FreeMeta.lift a), ?_⟩
  apply hom_ext
  have hm : e.hom.hom.comp (FreeMeta.lift a) = f.hom.hom := by
    refine FreeMeta.hom_ext fun i => ?_
    rw [MonoidHom.comp_apply, FreeMeta.lift_basis]
    exact hs _
  exact DFunLike.congr_fun hm

theorem projective_retract {S : Type u} (H : Subgroup (FreeMeta S))
    (hH : IsMulCommutative (commutator H))
    (r : FreeMeta S →* H) (hr : ∀ h : H, r h.val = h) :
    Projective (⟨GrpCat.of H, hH⟩ : MetabelianGrp) := by
  let F : MetabelianGrp := ⟨GrpCat.of (FreeMeta S), freeMeta_metabelian S⟩
  let P : MetabelianGrp := ⟨GrpCat.of H, hH⟩
  letI : Projective F := projective_free S
  let h : Retract P F := ⟨hom H.subtype, hom r, hom_ext hr⟩
  exact h.projective

end Hall
