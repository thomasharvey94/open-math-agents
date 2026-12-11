# Seven coefficients and a one-link placement decision

Consider a network formed by replacing each of the fifteen Petersen edges with a path of strictly positive integer length. Every physical link operates independently with probability $p$, and every installed vertex must remain connected. Let $M$ be the number of physical links and let $L_e$ be the length of corridor $e$. Its exact all-terminal reliability is

$$
R(p)=\sum_{k=0}^{6} C_k(L)\,p^{M-k}(1-p)^k,\qquad
C_k(L)=\sum_{\substack{|S|=k\\P-S\ \mathrm{connected}}}\prod_{e\in S} L_e .
$$

A connected graph on the ten original vertices needs at least nine surviving corridors. Hence it loses at most six of the original fifteen. The proof of this edge bound also applies to finite labeled graphs whose input list has loops or parallel edges.

Suppose a design already assigns positive lengths $L_e$ and has one extra physical link to place. For a prospective corridor $a$, the extra contribution to coefficient $k$ is

$$
G_{a,k}=\sum_{\substack{|S|=k,\ a\in S\\P-S\ \mathrm{connected}}}
             \prod_{e\in S\setminus\{a\}} L_e .
$$

To compare placing the link on $b$ with placing it on $a$, subtract these gains at each degree and use the same seven reliability weights. Both alternatives have the same final $M$. If $G_{b,k}\ge G_{a,k}$ for every $k$, placing it on $b$ is at least as reliable for every $0\le p\le1$. When the signs differ, the weighted sum still gives the exact comparison at the intended operating probability. [Lean theorems](RankSix.lean) · [Clean replay](check_rank_six.sh)
