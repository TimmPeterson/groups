import Groups.Hall.Fiber

/-!
A lifting argument in place of the Magnus representation.

For a crossed homomorphism z on an extension of A, assume that z comes
with a linear boundary taking z(h) to the monomial of h minus one.
In the linear span of the values of z, all vectors over such a boundary
are already values of z. Indeed one can subtract the additive extension
of a set-theoretic section and work inside the kernel. Applying this
to a graph and splitting a linear surjection gives the main lifting lemma.
-/

namespace Hall

open scoped MonoidAlgebra
open Submodule
noncomputable section

variable {A M N H : Type*} [CommGroup A] [AddCommGroup M] [Module ℤ[A] M]
  [AddCommGroup N] [Module ℤ[A] N] [Group H]

private lemma span_fiber (π : H →* A) (hs : Function.Surjective π)
    (z : H → M) (hz : ∀ g h, z (g*h) = z g + t (π g) • z h)
    (b : M →ₗ[ℤ[A]] ℤ[A]) (hb : ∀ g, b (z g) = delta (π g))
    (v : M) (hv : v ∈ span ℤ[A] (Set.range z)) (a : A) (ha : b v = delta a) :
    ∃ g, π g = a ∧ z g = v := by
  classical
  have hz1 : z 1 = 0 := by
    have := hz 1 1
    simpa using this.symm
  have hzi (g : H) (hg : π g = 1) : z g⁻¹ = -z g := by
    have he := hz g⁻¹ g
    simp only [inv_mul_cancel, hz1, map_inv, hg, inv_one, t_one, one_smul] at he
    exact eq_neg_of_add_eq_zero_left he.symm
  let s := Function.update (Function.surjInv hs) 1 1
  have hs1 : s 1 = 1 := Function.update_self _ _ _
  have hπ (x : A) : π (s x) = x := by
    by_cases h : x = 1
    · rw [h, hs1, map_one]
    · rw [show s x = _ from Function.update_of_ne h _ _, Function.surjInv_eq hs]
  let ρ := extend (z ∘ s)
  let diff : M →+ M := AddMonoidHom.id M - ρ.comp b.toAddMonoidHom
  have diff_eq (x : M) : diff x = x - ρ (b x) := rfl
  -- The crossed homomorphism is additive on the kernel of π.
  let K : AddSubgroup M :=
    { carrier := {x | ∃ g, π g = 1 ∧ z g = x}
      zero_mem' := ⟨1, map_one _, hz1⟩
      add_mem' := by
        rintro _ _ ⟨g,hg,rfl⟩ ⟨k,hk,rfl⟩
        exact ⟨g*k, by simp [hg,hk], by rw [hz, hg, t_one, one_smul]⟩
      neg_mem' := by
        rintro _ ⟨g,hg,rfl⟩
        exact ⟨g⁻¹, by simp [hg], hzi g hg⟩ }
  have hval (g : H) : diff (z g) ∈ K := by
    refine ⟨g * (s (π g))⁻¹, by simp [hπ], ?_⟩
    have hmul := hz (g * (s (π g))⁻¹) (s (π g))
    rw [inv_mul_cancel_right, map_mul, map_inv, hπ, mul_inv_cancel, t_one, one_smul] at hmul
    rw [diff_eq, hb]
    simp only [ρ, extend_delta, Function.comp_apply, hs1, hz1, sub_zero]
    exact eq_sub_of_add_eq hmul.symm
  -- Translates of z(g) are differences of two values of z.
  have hd : ∀ r : ℤ[A], diff (r • v) ∈ K := by
    clear ha
    induction hv using span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      intro r
      induction r using ring_induction with
      | zero => simp
      | basis a =>
        have he : t a • z g = z (s a * g) - z (s a) := by
          rw [hz, hπ, add_sub_cancel_left]
        rw [he, map_sub]
        exact K.sub_mem (hval _) (hval _)
      | add r t hr ht => rw [add_smul, map_add]; exact K.add_mem hr ht
      | neg r hr => rw [neg_smul, map_neg]; exact K.neg_mem hr
    | zero => intro r; simp
    | add x y _ _ hx hy => intro r; rw [smul_add, map_add]; exact K.add_mem (hx r) (hy r)
    | smul r x _ hx => intro t; rw [← mul_smul]; exact hx _
  obtain ⟨k, hk, hkv⟩ := hd 1
  rw [one_smul, diff_eq, ha] at hkv
  simp only [ρ, extend_delta, Function.comp_apply, hs1, hz1, sub_zero] at hkv
  exact ⟨k*s a, by simp [hk,hπ], by rw [hz, hk, t_one, one_smul, hkv, sub_add_cancel]⟩

namespace Fiber

variable {d : M →ₗ[ℤ[A]] ℤ[A]}

/-- Lift a crossed homomorphism through a surjection onto the group of pairs.
In the result the second coordinate is given by a linear map on M. -/
theorem lift_graph [Module.Projective ℤ[A] M]
    (hs : ∀ a, ∃ v, d v = delta a) (ha : ∀ v, aug (d v) = 0)
    (q : H →* Fiber d) (hq : Function.Surjective q)
    (z : H → N) (hz : ∀ g h, z (g*h) = z g + t (q g).a • z h) :
    ∃ F : M →ₗ[ℤ[A]] N, ∀ g : Fiber d, ∃ h, q h = g ∧ z h = F g.v := by
  let φ (g : H) : M × N := ((q g).v, z g)
  let π := (proj d).comp q
  have hπ : Function.Surjective π := (proj_surjective hs).comp hq
  have hφ (g h : H) : φ (g*h) = φ g + t (π g) • φ h := by
    apply Prod.ext
    · change (q (g*h)).v = (q g).v + t (q g).a • (q h).v
      rw [map_mul, mul_v]
    · exact hz g h
  let U := span ℤ[A] (Set.range φ)
  let p := (LinearMap.fst ℤ[A] M N).comp U.subtype
  have hp : Function.Surjective p := by
    intro x
    change x ∈ LinearMap.range p
    refine additive_induction (P := fun y => y ∈ p.range) hs ha ?_
      (fun _ _ => Submodule.add_mem _) (fun _ => Submodule.neg_mem _) x
    intro g
    obtain ⟨h,rfl⟩ := hq g
    exact ⟨⟨φ h, subset_span ⟨h,rfl⟩⟩, rfl⟩
  obtain ⟨σ,hσ⟩ := Module.projective_lifting_property p (LinearMap.id : M →ₗ[ℤ[A]] M) hp
  have hfst (x : M) : (σ x).val.1 = x := DFunLike.congr_fun hσ x
  let b := d.comp (LinearMap.fst ℤ[A] M N)
  have hb (g : H) : b (φ g) = delta (π g) := (q g).compat
  refine ⟨(LinearMap.snd ℤ[A] M N).comp (U.subtype.comp σ), fun g => ?_⟩
  have he : b (σ g.v).val = delta g.a := by
    change d (σ g.v).val.1 = _
    rw [hfst, g.compat]
  obtain ⟨h,h₁,h₂⟩ := span_fiber π hπ φ hφ b hb _ (σ g.v).property _ he
  exact ⟨h, Fiber.ext h₁ ((congrArg Prod.fst h₂).trans (hfst _)), congrArg Prod.snd h₂⟩

theorem linear_extension [Module.Projective ℤ[A] M]
    (hs : ∀ a, ∃ v, d v = delta a) (ha : ∀ v, aug (d v) = 0)
    (z : Fiber d → N) (hz : ∀ g h, z (g*h) = z g + t g.a • z h) :
    ∃ F : M →ₗ[ℤ[A]] N, ∀ g : Fiber d, F g.v = z g := by
  obtain ⟨F,hF⟩ := lift_graph hs ha (MonoidHom.id _) Function.surjective_id z hz
  refine ⟨F, fun g => ?_⟩
  obtain ⟨h, he, hh⟩ := hF g
  change h = g at he
  exact he ▸ hh.symm

end Fiber
end
end Hall
