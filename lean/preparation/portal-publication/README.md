# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Oboudi’s question on extremal connected unicyclic graphs in the independence-polynomial order

## Original statement

    For each fixed $n\ge 3$, which independence-equivalence classes are minimal and maximal in the independence-polynomial order on connected unicyclic graphs of order $n$?
    
    Verify the full classification given by Beaton and Cameron. Let $C_n$ be the cycle on $n$ vertices. Form $D_n$ by identifying one endpoint of a path of $n-3$ edges with one vertex of a triangle, with every other path vertex new. Form $U_n$ from a triangle by attaching $n-3$ new leaves to a single triangle vertex. For every graph $G$ in the family,
    $$C_n\preceq G\preceq U_n.$$
    The least class is $[C_n]$, attained exactly by graphs isomorphic to $C_n$ or $D_n$. The greatest class is $[U_n]$, attained exactly by graphs isomorphic to $U_n$ or, when $n=4$, to $C_4$.

## Source or original work

    Mohammad Reza Oboudi posed the question cited by Iain Beaton and Ben Cameron in Question Two dot One on page four of the second arXiv version of On the largest real root of the independence polynomial of a unicyclic graph. Beaton and Cameron answered it in Theorem Two dot Seven.

## Definitions and assumptions

    All graphs are finite, simple and undirected. Fix an integer $n\ge 3$ and let $G$ be any connected graph on $n$ vertices containing exactly one cycle.
    
    For a nonempty graph $H$, let $\mathcal{I}(H)$ be the family of its independent vertex sets and write
    $$I(H,x)=\sum_{S\in\mathcal{I}(H)} x^{|S|},$$
    where an independent set is a subset with no adjacent pair. Write $\xi(H)$ for the greatest real zero of $I(H,x)$. The weak order $H\preceq G$ means
    $$I(H,x)\ge I(G,x)\qquad\text{for every }x\in[\xi(G),0].$$
    The partial order is on independence-equivalence classes, with $[H]=[G]$ exactly when the polynomials $I(H,x)$ and $I(G,x)$ are identical.
