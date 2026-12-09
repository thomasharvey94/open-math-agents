# Why the grid enumeration gives conditional probabilities

The Lean theorem in `Grid.lean` shows that an integer-width window can witness exactly the same counts after replacing all phases by any phases with the same weak order, even though the window start may be an arbitrary real number. It imports the candidate-start characterization from `../formal/Scan.lean`.

For the probability step, let the scaled horizon be a positive integer \(h\) and the scaled window width a positive integer \(w\). Conditional on \(K=k\), use \(k\) independent labelled uniform arrival times \(X_i\) on \((0,h)\). For \(X_i=C_i+U_i\), with \(C_i=\lfloor X_i\rfloor\) and \(U_i\) its fractional part, every cell \(c\in\{0,\ldots,h-1\}\) and Borel set \(B\subseteq(0,1)\) satisfy

\[
\Pr(C_i=c,\ U_i\in B)=\frac{|B|}{h}.
\]

This follows by translation of Lebesgue measure. Independence across labels gives independent, uniform cells and phases, with the entire cell vector independent of the phase vector. Ties of phases and phases at integer boundaries have probability zero. The permutation that orders the phases is a function of the phase vector, so conditional on that permutation the cells in phase order are still independent and uniform on \(\{0,\ldots,h-1\}\). Relabelling arrivals does not change any count. In phase order, the Lean theorem permits replacing the \(j\)-th phase by \(j/(k+1)\) for \(1\le j\le k\).

Thus every ordered word of \(k\) cells has probability \(h^{-k}\), and the conditional hit probability is the number of words that hit at the replacement phases divided by \(h^k\). At \(k=0\) the unique empty word gives the same conclusion. For example, with \(h=3\), \(w=1\), \(k=n=2\), the three same-cell words and the two words whose second cell is one less than the first admit a window containing both arrivals. The probability is \(5/9\).

The formal development also checks the independence, relabelling and finite counting arguments. [Cell and phase law](../continuous/CellLaw.lean) · [Cardinality invariance](../continuous/WordCount.lean) · [Conditional finite formula](../continuous/ScanProbability.lean)
