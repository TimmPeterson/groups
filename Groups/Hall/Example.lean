import Groups.Hall.Coinvariants
import Groups.Hall.Nonfree
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Data.Finsupp.Encodable

/-!
The countable module with the properties needed in the group construction.
-/

namespace Hall.Construction

open scoped MonoidAlgebra

theorem example_module :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (d : M →ₗ[R] R),
      Countable M ∧ Module.Projective R M ∧ ¬ Module.Free R M ∧
      (∀ a, ∃ v, d v = delta a) ∧ (∀ v, aug (d v) = 0) ∧
      (∀ {B : Type} [AddCommGroup B] (f : M →+ B),
        (∀ a : A, ∀ v, f (t a • v) = f v) → ∀ v, d v = 0 → f v = 0) := by
  letI : Countable A := inferInstanceAs (Countable (FreeAbelianGroup I))
  letI : Countable R := inferInstanceAs (Countable (A →₀ ℤ))
  exact ⟨↥L, inferInstance, inferInstance, d, inferInstance, inferInstance, not_free,
    d_surj, aug_d, kills_kernel⟩

end Hall.Construction
