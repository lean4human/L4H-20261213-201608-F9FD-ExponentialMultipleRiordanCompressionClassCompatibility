# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Compatibility of finite-order compression classes in exponential multiple Riordan groups

## Original statement

    For each residue $r$, choose a conjugacy class of finite-order elements in $R^{(r)}$ and write $(G_r,F_r)$ for the symbol of any representative. Prove that there exists a finite-order array $D\in\mathrm{EMR}_{\ell}$ whose $r$th compression belongs to the chosen class for every $r$ if and only if there exists $\omega\in\mathbb C$ such that $[x]F_r(x)=\omega$ for every $r$.

## Source or original work

    Tian-Xiao He. Exponential Double and Multiple Riordan Arrays as Fiber Products. arXiv first version, 2026. Page 27, Section 6, Question 6.2, clause relating the conjugacy classes to those of the generalized Riordan groups.

## Definitions and assumptions

    Work over $\mathbb C$ and let $\ell\ge 2$ be an integer. An element of $\mathrm{EMR}_{\ell}$ has residue blocks indexed by $0\le r<\ell$, with row and column indices $\ell n+r$ and $\ell k+r$. For each block the generalized Riordan group $R^{(r)}$ uses weights $w_{r,n}=(\ell n+r)!$. With symbols $(G_r,F)$, the block entry is
    $$
    \frac{w_{r,n}}{w_{r,k}}[x^n]\bigl(G_r(x)F(x)^k\bigr).
    $$
    Entries between distinct residue classes vanish. The formal series satisfy $G_r(0)\ne 0$ for every $r$, $F(0)=0$, and $[x]F(x)\ne 0$. The substitution $F$ is shared across all residue blocks of one element. Multiplication in each block follows $(G,F)(H,J)=(G\,H(F),J(F))$ in symbol coordinates.
