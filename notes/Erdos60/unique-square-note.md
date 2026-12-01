# Local restrictions on a graph with exactly one square

For a finite simple graph $G$, let $N_j(G)$ count subgraphs isomorphic to the cycle $C_j$. These are unlabelled, non-induced copies. Let $\operatorname{ex}(n,C_4)$ be the unrestricted four-cycle extremal number. This note concerns the [two-copy variant of Erdős problem 60](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/TwoC4s.html).

Suppose $|E(G)|>\operatorname{ex}(n,C_4)$ and $N_4(G)=1$. If none of the four sides of its unique square lies in a triangle, then **each diagonal of the square has a three-edge path between its endpoints whose internal vertices lie outside the square**. Consequently $N_5(G)\ge4$. Each of the four pentagons meets the square in a different set of three vertices.

To see this, delete a side of the unique square. The resulting $F$ is square-free and has exactly $\operatorname{ex}(n,C_4)$ edges. For each nonedge $uv$ of $G$, adding $uv$ to $F$ creates a square. The remaining three edges give a path from $u$ to $v$ in $G$. Apply this to each diagonal. If a three-edge path uses either of the square's other vertices internally, it makes a triangle on a side. The two two-edge arcs along each diagonal therefore close the external path into distinct pentagons. These statements and the resulting two-copy property for bipartite graphs of all orders $n\ge3$ are proved in **UniqueSquare.lean**.

**A quantitative bipartite refinement.** For every bipartite $G$,

$$ |E(G)|+\left\lfloor\frac{n+1}{4}\right\rfloor
\ \le\ \operatorname{ex}(n,C_4)+N_4(G). $$

Remove at most one edge per four-cycle to get a spanning square-free $F$. Add a matching of $\lfloor(n+1)/4\rfloor$ edges inside the larger color class. A hypothetical square using an added edge $uv$ would need an original edge at each of $u$ and $v$, since the added edges form a matching. The other two vertices would then belong to the opposite class, where no edge exists. The augmented graph stays square-free, giving the bound. The general two-copy conjecture remains open in this argument.
