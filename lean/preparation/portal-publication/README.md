# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can an isolated complex Hadamard matrix have positive defect?

## Original statement

    Does there exist a dephased complex Hadamard matrix of some positive order that is isolated and has positive defect? Such a matrix exists exactly when Nicoară’s span condition fails to be necessary for isolation. For an affirmative answer to the existence question, exhibit a matrix and establish both properties. For a negative answer, show that every isolated dephased complex Hadamard matrix has zero defect.

## Source or original work

    Daniel McNulty and Stefan Weigert, Mutually Unbiased Bases in Composite Dimensions – A Review, arXiv version two, 2026. Appendix B, page one hundred and two, paragraph following the zero-defect isolation lemma.

## Definitions and assumptions

    Use the entrywise unit-modulus normalization. For a positive integer $d$, a dephased complex Hadamard matrix $H\in\mathbb C^{d\times d}$ satisfies $|H_{ij}|=1$, $HH^*=dI_d$ and $H_{0j}=H_{i0}=1$ for all indices in $\{0,\ldots,d-1\}$.
    
    The defect is the real dimension of the space of matrices $R\in\mathbb R^{d\times d}$ satisfying $R_{0j}=R_{i0}=0$ for every $i,j$ and
    $$\sum_{\ell=0}^{d-1}H_{i\ell}\overline{H_{j\ell}}\,(R_{i\ell}-R_{j\ell})=0\qquad(0\le i<j<d).$$
    Thus positive defect means that this system has a nonzero solution.
    
    Isolation means that some $\varepsilon>0$ has the following property. Every dephased complex Hadamard matrix $K$ of order $d$ satisfying $|K_{ij}-H_{ij}|^2<\varepsilon$ for every $i,j$ equals $H$. This is equivalent to local isolation up to row and column permutations and multiplication by diagonal unitary matrices.
    
    For the span condition, write $U=H/\sqrt d$ and let $D$ be the algebra of complex diagonal matrices of order $d$. The condition is $\dim_{\mathbb C}\operatorname{span}_{\mathbb C}\{AB-BA\mid A\in D,\ B\in U^*DU\}=(d-1)^2$.
