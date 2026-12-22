# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Coefficients of Ramanujan's mock theta function omega are not eventually periodic modulo odd primes

## Original statement

    Let $\omega(q)=\sum_{n\ge0}\frac{q^{2n(n+1)}}{(q;q^2)_{n+1}^2}$ be Ramanujan's third-order mock theta function and write $q\,\omega(q)=\sum_{n\ge0}a(n)q^n$. For every odd prime $p$, the sequence $a(n)$ is not eventually periodic modulo $p$: there are no integers $T\ge1$ and $N_0\ge0$ such that $a(n+T)\equiv a(n)\pmod p$ for all $n\ge N_0$.

## Source or original work

    George E. Andrews and Mohamed El Bachraoui, Periodicity of two-color partitions and their limits, arXiv version 1, Section 6, Conjecture 1.

## Definitions and assumptions

    $(a;q)_n=\prod_{j=0}^{n-1}(1-aq^j)$, and $\omega(q)$ is expanded as a formal power series in $q$ with integer coefficients.
