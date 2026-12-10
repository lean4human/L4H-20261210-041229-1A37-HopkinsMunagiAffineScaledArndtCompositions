# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Uniform enumeration of affine scaled Arndt compositions (Hopkins–Munagi)

## Original statement

    Let $s,t$ be relatively prime positive integers, let $k\in\mathbb{Z}$, and let $n$ be a nonnegative integer. Write $A_{s,t,k}(n)$ for the number of ordered lists of positive integers $(c_1,\ldots,c_\ell)$ of sum $n$. For every $1\le i\le\lfloor\ell/2\rfloor$, the list must satisfy $sc_{2i-1}>tc_{2i}+k$. Hopkins and Munagi ask for a unified treatment of these compositions. Set
    
    $$
    L=s+t,\qquad B=\max\left(0,\left\lfloor\frac{s-k-1}{t}\right\rfloor\right),\qquad
    b_r=B+r,\qquad d_r=b_r+\left\lfloor\frac{tb_r+k}{s}\right\rfloor+1\quad(1\le r\le s).
    $$
    
    Prove the following coefficient formula uniformly in the stated parameters.
    
    $$
    A_{s,t,k}(n)
    =[x^n]\frac{1-x^L}
    {(1-x^L)\left(1-\sum_{j=1}^{B+1}x^j\right)-\sum_{r=1}^s x^{d_r}}.
    $$

## Source or original work

    Brian Hopkins and Augustine Munagi, Scaled Arndt Compositions, arXiv:2509.20521v1 (24 September 2025). DOI 10.48550/arXiv.2509.20521. §3, “Affine scaled Arndt compositions,” printed p. 4, sole paragraph, beginning “A natural next step in the study”.

## Definitions and assumptions

    If the list has odd length, its last part is unrestricted apart from positivity. The empty list is the unique composition of $0$. The floors round toward negative infinity. Take the quotient in $\mathbb{Z}[[x]]$, where the denominator has constant coefficient $1$. The notation $[x^n]$ denotes extraction of the coefficient of $x^n$.
