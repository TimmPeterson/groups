# Group theory and projective modules

This repository collects four results in group theory and module theory.
The first two have formal proofs in Lean 4.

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

## 2. Non-free projective metabelian group

There exists a non-free projective metabelian group $G$ (in the category of metabelian groups).

```lean
theorem exists_projective_nonfree_metabelian :
    ∃ G : MetabelianGrp.{u}, CategoryTheory.Projective G ∧ ¬ IsFreeMetabelian G.obj
```

[Proof in `Theorems.lean`, line 58](Theorems.lean#L58)

## 3. Homology of the pronilpotent completion of a free group

Let $F$ be a free group of arbitrary rank and let $\widehat{F}$ be its integral
pronilpotent completion, viewed as a discrete group. Then
$H_2(\widehat{F};\mathbb{Z})$ is torsion-free. If $F$ has rank at least $2$,
the integral homological dimension of $\widehat{F}$ is $2$. For ranks $0$
and $1$, the dimension is $0$ and $1$, respectively.

[Paper (PDF)](papers/Pronilpotent-Homology.pdf) · A Lean 4 formalization is planned but not yet available.

## 4. Kernel of coordinatewise abelianization

Let $F$ be a free group of rank at least $2$ and let $\lambda = |F|^{\aleph_0}$.
The coordinate projections $F^\omega \to F$ induce a map on first integral
homology whose kernel is

$$
K = \ker\bigl(H_1(F^\omega) \to H_1(F)^\omega\bigr)
\cong (\mathbb{Z}/2\mathbb{Z})^{(\lambda)}
\oplus \frac{H_1(F)^\omega}{H_1(F)^{(\omega)}}.
$$

Parenthesized exponents denote direct sums.

[Paper (PDF)](papers/Abelnization-free-omega.pdf) · A Lean 4 formalization is planned but not yet available.

All TeX sources and PDFs are in the [`papers/`](papers/) directory.
