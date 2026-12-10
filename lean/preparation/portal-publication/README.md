# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cruz Ortega–Menéndez–Conde conjecture on invariant weights at fixed total effective resistance

## Original statement

    Let $G=(V,E)$ be a finite connected simple graph with at least three vertices. For a positive edge conductance $\omega:E\to(0,\infty)$, let $\lambda_2(G;\omega)$ be the second-smallest eigenvalue of the weighted graph Laplacian. Let $R(G;\omega)$ be the sum of the effective resistances over all unordered pairs of distinct vertices, and let $R(G)$ be the same sum when every edge has conductance $1$.
    
    Does every such $G$ admit a positive conductance $\omega$ with $R(G;\omega)=R(G)$ that is invariant under every automorphism of $G$ and satisfies
    $$
    \lambda_2(G;\omega')\le \lambda_2(G;\omega)
    $$
    for every positive edge conductance $\omega'$ with $R(G;\omega')=R(G)$? Invariance means $\omega(\{\sigma(u),\sigma(v)\})=\omega(\{u,v\})$ for every graph automorphism $\sigma$ and every edge $\{u,v\}\in E$.

## Source or original work

    Alonso Cruz Ortega and Federico Menéndez–Conde, Maximal Algebraic Connectivity for Paths with Fixed Effective Resistance, arXiv:2306.08187v1 (2023). §5, p. 7, equation (3) and the unnumbered conjecture immediately following it. The journal version is associated with DOI 10.15381/pesquimat.v26i2.24218.

## Definitions and assumptions

    The weighted Laplacian is
    $$
    (L_\omega x)(u)=\sum_{v:\{u,v\}\in E}\omega(\{u,v\})(x(u)-x(v)).
    $$
    For distinct vertices $i,j$, let $h$ satisfy $h(i)=1$, $h(j)=0$ and $(L_\omega h)(k)=0$ at every other vertex $k$. The effective resistance between $i$ and $j$ is $\frac{1}{(L_\omega h)(i)}$. On a connected simple graph with two vertices the resistance constraint forces the sole edge to have conductance $1$, so the conjecture holds there automatically.
