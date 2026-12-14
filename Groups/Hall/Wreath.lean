import Groups.Hall.Lifting
import Mathlib.Tactic.Group

/-!
For an extension with abelian kernel, the usual wreath product coordinates
give a crossed homomorphism separating the points over each element of A.
A linear lift through its graph therefore gives a group section.
-/

namespace Hall

open scoped MonoidAlgebra
noncomputable section

variable {A M H : Type*} [CommGroup A] [Group H]

private def shift (A B : Type*) [CommGroup A] [AddCommGroup B] :
    A →* Module.End ℤ (A → B) where
  toFun a := (AddMonoidHom.mk' (fun f : A → B => fun b => f (b*a)) (fun _ _ => rfl)).toIntLinearMap
  map_one' := by ext f b; change f (b * 1) = f b; rw [mul_one]
  map_mul' a b := by ext f x; change f (x*(a*b)) = f (x*a*b); rw [mul_assoc]

private abbrev shiftModule (A B : Type*) [CommGroup A] [AddCommGroup B] : Module ℤ[A] (A → B) :=
  Module.compHom _ (MonoidAlgebra.lift ℤ (Module.End ℤ (A → B)) A (shift A B)).toRingHom

private lemma shift_t {B : Type*} [AddCommGroup B] (a b : A) (f : A → B) :
    letI := shiftModule A B
    (t a • f) b = f (b*a) := by
  change MonoidAlgebra.lift ℤ (Module.End ℤ (A → B)) A (shift A B)
    (MonoidAlgebra.of ℤ A a) f b = _
  rw [MonoidAlgebra.lift_of]
  rfl

variable [AddCommGroup M] [Module ℤ[A] M]

theorem Fiber.split_abelian [Module.Projective ℤ[A] M] {d : M →ₗ[ℤ[A]] ℤ[A]}
    (hs : ∀ a, ∃ v, d v = delta a) (ha : ∀ v, aug (d v) = 0)
    (q : H →* Fiber d) (hq : Function.Surjective q)
    (hk : IsMulCommutative ((Fiber.proj d).comp q).ker) :
    ∃ j : Fiber d →* H, ∀ g, q (j g) = g := by
  let π := (proj d).comp q
  have hπ : Function.Surjective π := (proj_surjective hs).comp hq
  choose s hsπ using hπ
  letI : CommGroup π.ker := CommGroup.ofIsMulCommutative
  let B := Additive π.ker
  letI := shiftModule A B
  let z (g : H) (a : A) : B := Additive.ofMul
    (⟨s a * g * (s (a * π g))⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hsπ, hsπ, mul_inv_cancel]⟩ : π.ker)
  have hz (g h : H) : z (g*h) = z g + t (q g).a • z h := by
    funext a
    rw [Pi.add_apply, shift_t]
    apply Additive.toMul.injective
    apply Subtype.ext
    change s a * (g * h) * (s (a * π (g*h)))⁻¹ =
      (s a * g * (s (a * π g))⁻¹) * (s (a * π g) * h * (s (a * π g * π h))⁻¹)
    rw [map_mul, ← mul_assoc a]
    group
  have inj (g h : H) (he : q g = q h) (he' : z g = z h) : g = h := by
    have hπ' : π g = π h := congrArg (proj d) he
    have hz' := congrArg (fun x : B => x.toMul.val) (congrFun he' 1)
    change s 1 * g * (s (1 * π g))⁻¹ = s 1 * h * (s (1 * π h))⁻¹ at hz'
    rw [hπ'] at hz'
    exact mul_left_cancel (mul_right_cancel hz')
  obtain ⟨F,hF⟩ := lift_graph hs ha q hq z hz
  choose j hj hj' using hF
  have hmul (g h : Fiber d) : j (g*h) = j g * j h := by
    apply inj
    · rw [map_mul, hj, hj, hj]
    · rw [hz, hj, hj', hj', hj', mul_v, map_add, map_smul]
  exact ⟨MonoidHom.mk' j hmul, hj⟩

end
end Hall
