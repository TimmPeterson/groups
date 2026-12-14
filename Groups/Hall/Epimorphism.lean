import Groups.Hall.Free
import Mathlib.Tactic.Group

/-!
Epimorphisms among metabelian groups are surjective.

Write S for the image in G. First S maps onto Gᵃᵇ by cancellation
against an abelian quotient. Now D = S ∩ G' is normal since G = S G'
and G' is abelian. Modulo D, the image of S is a complement to G'/D.
Its projection and the quotient map agree on S, so they agree on G.
-/

namespace Hall

universe u

variable {H G : Type u} [Group H] [Group G] [IsMulCommutative (commutator G)]

theorem surjective_of_cancel (f : H →* G)
    (cancel : ∀ (T : Type u) [Group T] [IsMulCommutative (commutator T)] (g h : G →* T),
      g.comp f = h.comp f → g = h) : Function.Surjective f := by
  let α : G →* Abelianization G := Abelianization.of
  have hab (x : G) : ∃ y, α (f y) = α x := by
    let B := (α.comp f).range
    let β := (QuotientGroup.mk' B).comp α
    have hz : β = 1 := by
      apply cancel
      apply MonoidHom.ext
      intro y
      exact (QuotientGroup.eq_one_iff _).mpr ⟨y,rfl⟩
    exact (QuotientGroup.eq_one_iff (N := B) (α x)).mp (DFunLike.congr_fun hz x)
  choose s hs using hab
  have diff {x y : G} (h : α x = α y) : x⁻¹ * y ∈ commutator G := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact h
  let D := f.range ⊓ commutator G
  letI : D.Normal := by
    constructor
    intro x hx g
    refine ⟨?_, Subgroup.Normal.conj_mem (inferInstance : (commutator G).Normal) x hx.2 g⟩
    have he := (commutator G).mul_comm_of_mem_isMulCommutative (diff (hs g)) hx.2
    have hc : g * x * g⁻¹ = f (s g) * x * (f (s g))⁻¹ := by
      calc
        _ = f (s g) * ((f (s g))⁻¹ * g * x) * g⁻¹ := by group
        _ = _ := by rw [he]; group
    rw [hc]
    have hm : f (s g) ∈ f.range := ⟨_,rfl⟩
    exact f.range.mul_mem (f.range.mul_mem hm hx.1) (f.range.inv_mem hm)
  let p := QuotientGroup.mk' D
  letI : IsMulCommutative (commutator (G ⧸ D)) :=
    metabelian_image (QuotientGroup.mk'_surjective D)
  have he {x y : G} (hx : x ∈ f.range) (hy : y ∈ f.range) (h : α x = α y) :
      p x = p y :=
    QuotientGroup.eq.mpr ⟨f.range.mul_mem (f.range.inv_mem hx) hy, diff h⟩
  have hm (x : G) : f (s x) ∈ f.range := ⟨_,rfl⟩
  let r : G →* G ⧸ D := MonoidHom.mk' (fun x => p (f (s x))) (by
    intro x y
    rw [← map_mul]
    exact he (hm _) (f.range.mul_mem (hm x) (hm y)) (by rw [hs, map_mul, map_mul, hs, hs]))
  have hpr : r = p := by
    apply cancel
    exact MonoidHom.ext fun x => he (hm _) ⟨x,rfl⟩ (hs (f x))
  intro x
  have hx : (f (s x))⁻¹ * x ∈ D := QuotientGroup.eq.mp (DFunLike.congr_fun hpr x)
  exact (f.range.mul_mem_cancel_left (f.range.inv_mem (hm x))).mp hx.1

end Hall
