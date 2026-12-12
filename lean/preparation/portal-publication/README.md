# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Proposed seventh minimum for reciprocal divisor-sum totals

## Original statement

    For a positive integer $k$, define
    
    $$\sigma(d)=\sum_{e\mid d}e,\qquad g(k)=\sum_{d\mid k}\frac{1}{\sigma(d)}.$$
    
    Write $x^{\#}=\prod_{p\le x,\ p\ \mathrm{prime}}p$ for the product of all primes at most $x$. Set
    
    $$N=349^{\#}\cdot 23^{\#}\cdot 7^{\#}\cdot 5^{\#}\cdot (3^{\#})^2\cdot (2^{\#})^3.$$
    
    Is $N$ the least positive integer $k$ with $\lfloor g(k)\rfloor=7$, as Hiroaki Yamanouchi proposed?

## Source or original work

    OEIS A265714, entry by Jaroslav Krizek, internal text, Comments. Comments, Hiroaki Yamanouchi’s comment of December 31, 2015, proposing the seventh term.

## Definitions and assumptions

    All arguments and divisors in these sums are positive integers, and the reciprocal sum is taken in the rational numbers.
