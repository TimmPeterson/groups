# Projective modules and metabelian groups

This repository formalizes proofs of the following three theorems in Lean 4.

## 1. Projective modules over integral group rings

Let $F$ be a free group of arbitrary rank. Every projective left module over the
integral group ring $\mathbb{Z}[F]$ is free, with no restriction on the number
of generators of the module.

```lean
theorem Module.Projective.free_of_isFreeGroup (F : Type*) [Group F] [IsFreeGroup F]
    (P : Type*) [AddCommMonoid P] [Module ℤ[F] P] [Module.Projective ℤ[F] P] :
    Module.Free ℤ[F] P
```

[Proof in `Theorems.lean`, line 13](Theorems.lean#L13)

## 2. Nonfree retracts of free metabelian groups

Let $G$ be a free metabelian group of infinite rank, so that
$G \cong F(X)/F(X)''$ for some infinite set $X$, where $F(X)$ is the free
group on $X$ and $F(X)''$ is its second derived subgroup. Then $G$ has a
retract $H \leq G$ that is not free metabelian. The retraction is a
homomorphism $r \colon G \to H$ satisfying $r(h) = h$ for every $h \in H$.

```lean
theorem exists_nonfree_metabelian_retract (X : Type u) [Infinite X]
    (G : Type v) [Group G]
    (e : G ≃* (FreeGroup X ⧸ derivedSeries (FreeGroup X) 2)) :
    ∃ H : Subgroup G, IsMulCommutative (commutator H) ∧ ¬ IsFreeMetabelian H ∧
      ∃ r : G →* H, ∀ h : H, r h.val = h
```

[Proof in `Theorems.lean`, line 32](Theorems.lean#L32)

## 3. A projective metabelian group that is not free metabelian

There exists a projective object $G$ in the category of metabelian groups
such that $G \not\cong F(Y)/F(Y)''$ for every set $Y$. Projectivity means
that for every epimorphism $p \colon E \to B$ and every morphism
$f \colon G \to B$ in this category, there is a morphism $s \colon G \to E$
such that $p \circ s = f$.

```lean
theorem exists_projective_nonfree_metabelian :
    ∃ G : MetabelianGrp.{u}, CategoryTheory.Projective G ∧ ¬ IsFreeMetabelian G.obj
```

[Proof in `Theorems.lean`, line 58](Theorems.lean#L58)

All PDF files are in the [`papers/`](papers/) directory.
