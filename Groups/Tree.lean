import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Four points in the Cayley tree

We work with natural distances throughout. The four-point inequality replaces
the closed balls centred at vertices or edge midpoints in the geometric proof.
-/

noncomputable section

namespace ZFModule

section Words

open FreeGroup
variable {α : Type*} [DecidableEq α]

private lemma peel {x : FreeGroup α} {a : α × Bool} {l : List (α × Bool)}
    (hx : x.toWord = a :: l) :
    x = mk [a] * mk l ∧ norm x = norm (mk l) + 1 := by
  have hr : IsReduced (a :: l) := hx ▸ isReduced_toWord (x := x)
  have ht : IsReduced l := hr.infix ⟨[a], [], by simp⟩
  constructor
  · rw [mul_mk, List.singleton_append, ← hx, mk_toWord]
  · simp [norm, hx, ht.reduce_eq]

private lemma peel_or_far (x : FreeGroup α) {z : FreeGroup α} {a : α × Bool}
    {l : List (α × Bool)} (hz : z.toWord = a :: l) :
    (∃ x', x = mk [a] * x' ∧ norm x = norm x' + 1) ∨
      norm (x⁻¹ * z) = norm x + norm z := by
  cases hx : x.toWord with
  | nil => right; simp [toWord_eq_nil_iff.mp hx]
  | cons b t =>
    by_cases h : b = a
    · subst b; exact .inl ⟨_, peel hx⟩
    right
    have hr : IsReduced (x⁻¹.toWord ++ z.toWord) := by
      refine List.IsChain.append (isReduced_toWord (x := x⁻¹)) (isReduced_toWord (x := z)) ?_
      rw [toWord_inv, hx, hz, invRev_cons]
      change ∀ u ∈ (invRev t ++ [(b.1, !b.2)]).getLast?, ∀ v ∈ (a :: l).head?,
        u.1 = v.1 → u.2 = v.2
      simp only [List.getLast?_concat, List.head?_cons, Option.mem_def, Option.some.injEq,
        forall_eq']
      intro e
      have hne : b.2 ≠ a.2 := fun e' => h (Prod.ext e e')
      cases hb : b.2 <;> cases ha : a.2 <;> simp_all
    rw [norm, toWord_mul, hr.reduce_eq, List.length_append, toWord_inv, invRev_length]
    rfl

private lemma rooted_four (x y z : FreeGroup α) :
    norm (x⁻¹ * y) + norm z ≤
      max (norm (x⁻¹ * z) + norm y) (norm (y⁻¹ * z) + norm x) := by
  have hxy := norm_mul_le x⁻¹ y
  rw [norm_inv_eq] at hxy
  cases hz : z.toWord with
  | nil => simp [toWord_eq_nil_iff.mp hz, hxy, add_comm (norm y)]
  | cons a t =>
    obtain ⟨x', ex, nx⟩ | fx := peel_or_far x hz
    · obtain ⟨y', ey, ny⟩ | fy := peel_or_far y hz
      · obtain ⟨ez, nz⟩ := peel hz
        have ih := rooted_four x' y' (mk t)
        rw [nx, ny, nz, ex, ey, ez]
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        omega
      · omega
    · omega
termination_by norm z
decreasing_by omega

private lemma norm_pow_ge {x : FreeGroup α} (hx : x ≠ 1) (n : ℕ) :
    n ≤ norm (x ^ n) := by
  have hp : 0 < (reduceCyclically x.toWord).length := by
    refine List.length_pos_iff.mpr fun h => hx ?_
    have e := congr_arg mk (reduceCyclically.conj_conjugator_reduceCyclically x.toWord)
    simpa [h, ← mul_mk, ← inv_mk, mk_toWord] using e.symm
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have h := Nat.le_mul_of_pos_right (n + 1) hp
    simp [norm, toWord_pow, reduceCyclically.reduce_flatten_replicate_succ, isReduced_toWord]
    omega

end Words

variable {F : Type*} [Group F] [IsFreeGroup F]

open scoped Classical

/-- Word length for the chosen free basis. -/
def wordLength (x : F) : ℕ := FreeGroup.norm (IsFreeGroup.toFreeGroup F x)

/-- Distance in the Cayley tree, invariant under left translations. -/
def treeDist (x y : F) : ℕ := wordLength (x⁻¹ * y)

@[simp] lemma treeDist_self (x : F) : treeDist x x = 0 := by
  simp [treeDist, wordLength]

lemma treeDist_symm (x y : F) : treeDist x y = treeDist y x := by
  have h : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by simp
  unfold treeDist wordLength
  rw [h, map_inv, FreeGroup.norm_inv_eq]

@[simp] lemma treeDist_mul (g x y : F) : treeDist (g * x) (g * y) = treeDist x y := by
  simp [treeDist, mul_assoc]

lemma treeDist_root (x y z : F) :
    treeDist x y + wordLength z ≤
      max (treeDist x z + wordLength y) (treeDist y z + wordLength x) := by
  simp only [treeDist, wordLength, map_mul, map_inv]
  exact rooted_four _ _ _

lemma four_point (x y z w : F) :
    treeDist x y + treeDist w z ≤
      max (treeDist x z + treeDist w y) (treeDist y z + treeDist w x) := by
  have h := treeDist_root (w⁻¹ * x) (w⁻¹ * y) (w⁻¹ * z)
  simp only [treeDist_mul] at h
  exact h

/-- The intersection of the two closed balls of radius `n` about endpoints
at distance `n` has diameter at most `n`. -/
lemma cross_bound {a b x y : F} {n : ℕ} (e : treeDist a b = n)
    (hxa : treeDist x a ≤ n) (hxb : treeDist x b ≤ n)
    (hya : treeDist y a ≤ n) (hyb : treeDist y b ≤ n) :
    treeDist x y ≤ n := by
  have h := four_point x y b a
  rw [treeDist_symm a y, treeDist_symm a x] at h
  omega

/-- A nontrivial translation of a diametral pair increases the diameter
of the union. This also covers odd distances, without subdividing edges. -/
lemma translate_eq_one {a b g : F} {n : ℕ} (e : treeDist a b = n)
    (haa : treeDist a (g * a) ≤ n) (hab : treeDist a (g * b) ≤ n)
    (hba : treeDist b (g * a) ≤ n) (hbb : treeDist b (g * b) ≤ n) : g = 1 := by
  have eg : treeDist (g * a) (g * b) = n := by rw [treeDist_mul, e]
  have bounded (k : ℕ) : treeDist a (g ^ k * a) ≤ n ∧ treeDist b (g ^ k * a) ≤ n := by
    induction k with
    | zero => simp [treeDist_symm b a, e]
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      have h₁ : treeDist (g * (g ^ k * a)) (g * a) ≤ n := by
        rw [treeDist_mul, treeDist_symm]; exact ih.1
      have h₂ : treeDist (g * (g ^ k * a)) (g * b) ≤ n := by
        rw [treeDist_mul, treeDist_symm]; exact ih.2
      exact ⟨cross_bound eg haa hab h₁ h₂, cross_bound eg hba hbb h₁ h₂⟩
  by_contra hg
  have hne : IsFreeGroup.toFreeGroup F (a⁻¹ * g * a) ≠ 1 := by
    rw [ne_eq, map_eq_one_iff _ (IsFreeGroup.toFreeGroup F).injective]
    intro he
    apply hg
    calc g = a * (a⁻¹ * g * a) * a⁻¹ := by group
         _ = 1 := by rw [he]; simp
  have h := norm_pow_ge hne (n + 1)
  have hp (k : ℕ) : (a⁻¹ * g * a) ^ k = a⁻¹ * (g ^ k * a) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ]; group
  rw [← map_pow, hp] at h
  exact Nat.not_succ_le_self n (h.trans (bounded (n + 1)).1)

end ZFModule
