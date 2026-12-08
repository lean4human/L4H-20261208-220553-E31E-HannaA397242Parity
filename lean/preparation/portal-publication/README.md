# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s parity conjecture for OEIS A397242

## Original statement

    Let $a(n)$ be the ordinary generating-function coefficients of OEIS A397242, defined by
    
    $$A(x)=\sum_{n\ge 0}a(n)x^n=\exp\!\left(x+\sum_{n\ge 2}\frac{n^2-1}{n^2}a(n)x^n\right).$$
    
    Paul D. Hanna conjectured that for every nonnegative integer $n$,
    
    $$a(n)\text{ is odd}\quad\Longleftrightarrow\quad \exists\, k\in\mathbb N,\ n+1=2^k.$$

## Source or original work

    Paul D. Hanna, OEIS A397242, first item under COMMENTS. Hanna added the conjecture on June 19, 2026 in revision #2. The public entry is revision #23, dated June 27, 2026.

## Definitions and assumptions

    The equation is in $\mathbb Q[[x]]$. Formal exponentiation means substituting the displayed exponent, whose term of degree zero is zero, into $\sum_{j\ge 0}x^j/j!$. The Lean target states that the defining equation has a unique solution $A$ and that its coefficients are the images of integers $a(n)$ with the stated parity. Both $n$ and $k$ range over $\mathbb N=\{0,1,2,\ldots\}$, so the assertion includes $a(0)=1$ and $2^0=1$.
