# From a corridor layout to the seven reliability coefficients

A network planner may represent ten original junctions by fifteen labeled corridors. A corridor of length $x_e>0$ contains $x_e$ independent links in series, with every intermediate junction counted as a terminal. A length of zero identifies its endpoints and adds no physical link. Different corridors may share endpoints, and a corridor may return to its starting junction.

For an actual network with a supplied representation of this kind, let $K$ list the two endpoints of each corridor. The number of connected outcomes after exactly $k$ physical link failures is

$$c_k=\sum_{\substack{S\subseteq E,\ |S|=k\\ K-S\ \mathrm{connected}}}\prod_{e\in S}x_e.$$

The proof works for arbitrary nonnegative integral lengths, including an all-zero layout. Zeros automatically suppress terms where a contracted corridor is marked as failed. Two failures in a positive corridor isolate its intervening terminals. With at most one failure per corridor, each remaining piece attaches to an original junction. At least nine of the fifteen corridors must remain available to connect all ten original junctions in the kernel test. Hence $c_k=0$ for $k>6$. For total physical length $m$ and common independent survival probability $p$, the network reliability is exactly $\sum_{k=0}^6 c_k p^{m-k}(1-p)^k$. [Formal connectivity and counting proof](GenericWeakReliability.lean)

The representation supplies the map from raw junctions to the actual network, a bijection on physical links, and matching endpoints. Its vertex map must be onto and identify precisely original junctions joined by sequences of zero-length corridors. The result allows repeated or cyclic zero-length connections whenever this quotient description holds. The numerical identity applies to every endpoint list on the fixed labels. Cubicity, three-edge connectivity and balance are unnecessary for this calculation.

If all lengths are positive and the endpoint list is a relabeled Petersen graph, the physical network has a corresponding Petersen subdivision witness. Reversing an individual corridor sends an internal position $i$ to $x_e-i$ and a link with index $j$ to $x_e-1-j$. This keeps neighboring positions attached to the same physical link, including the two endpoints. The combined theorem supplies the total-length, polynomial and physical relabeling conclusions in step H1 from a representation. Finding a representation for an arbitrary physical network, or exhibiting a strictly better network, remains a separate structural problem. [Relabeling and H1 consequences](GenericChainRelabel.lean)

Run `bash check_module.sh GenericChainRelabel` from this directory to check both files and their dependencies.
