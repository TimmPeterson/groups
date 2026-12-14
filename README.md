# Projective modules and metabelian groups

This repository formalizes proofs of the following theorems in Lean 4.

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

There exists a non-free projective metabelian group $G$ (in the category of metabelian groups)
such that $G \not\cong F(Y)/F(Y)''$ for every set $Y$. 

```lean
theorem exists_projective_nonfree_metabelian :
    ∃ G : MetabelianGrp.{u}, CategoryTheory.Projective G ∧ ¬ IsFreeMetabelian G.obj
```

[Proof in `Theorems.lean`, line 58](Theorems.lean#L58)

All PDF files are in the [`papers/`](papers/) directory.
