import Groups.Hall.Example
import Groups.Hall.Obstruction
import Groups.Hall.Splitting

/-!
The obstruction is countable. Hence one copy is enough for all infinite
ranks, even if the group, the set of generators and the obstruction live
in different universes.
-/

namespace Hall

open Construction

universe u v

private lemma free_cover (X : Type u) [Infinite X] (G : Type*) [Group G]
    [IsMulCommutative (commutator G)] [Countable G] :
    ∃ q : FreeMeta X →* G, Function.Surjective q := by
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  let i := Infinite.natEmbedding X
  obtain ⟨g,hg⟩ := i.injective.surjective_comp_right f
  refine ⟨FreeMeta.lift g, fun x => ?_⟩
  obtain ⟨n,rfl⟩ := hf x
  exact ⟨FreeMeta.basis (i n), (FreeMeta.lift_basis g _).trans (congrFun hg n)⟩

/-- A countable nonfree group with a split presentation on any infinite set. -/
theorem split_example (X : Type u) [Infinite X] :
    ∃ (G : Type) (_ : Group G) (q : FreeMeta X →* G) (j : G →* FreeMeta X),
      (∀ g, q (j g) = g) ∧ ∀ Y : Type v, (FreeMeta Y ≃* G) → False := by
  obtain ⟨M, _, _, d, hc, hp, hn, hs, ha, hk⟩ := example_module
  letI : Countable A := inferInstanceAs (Countable (FreeAbelianGroup I))
  letI : Countable (Fiber d) := Function.Injective.countable
    (f := fun g : Fiber d => (g.a, g.v)) fun _ _ h =>
      Fiber.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  obtain ⟨q,hq⟩ := free_cover X (Fiber d)
  obtain ⟨j,hj⟩ := Fiber.split_cover hs ha hk q hq
  exact ⟨Fiber d, inferInstance, q, j, hj, fun _ e => hn (Fiber.module_free_of_equiv hs ha e)⟩

end Hall
