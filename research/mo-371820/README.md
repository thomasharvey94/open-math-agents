# Bounding network throughput under mutual interference

For the [original question](https://mathoverflow.net/questions/371820), write
`D_i=1+Σ_j β_{ji}x_j` and measure total rate in natural logarithms per channel use.
Transmit powers satisfy the author's arbitrary joint linear constraints `Ax≤p` and `x≥0`.
The bounds below also allow zero gains. The objective models separate receivers
treating the specified interference as noise.

### Grouping mutually interfering links

Choose any partition of the links into nonempty groups. For a group S, let k
be its size, T the sum of its powers, and b any nonnegative lower bound on
**all** gains βji with both i and j in S, including the diagonal.
Each denominator for i in S is at least 1+bT. Concavity of the logarithm gives

    Σ_{i∈S} log(1+x_i/D_i) ≤ k log(1+T/[k(1+bT)]) = B(k,b,T).

This bound needs only a lower bound on the gains and does not require a bounded
power polytope. The right side is increasing and concave in T: the inner fraction
is increasing and concave for T≥0, and log is increasing and concave. Summing
over groups preserves concavity in the powers. Maximizing this sum subject to
the original linear constraints is a convex optimization problem. Multiple
partitions can be used in a single solve: maximize z subject to z no greater
than each partition's concave objective. Including singletons recovers the
existing diagonal-only bound. Thus the resulting optimum is never larger than
that earlier upper certificate. Simply taking the minimum of separate optimized
bounds also works, though it can be looser.

The preceding [statement PR](https://github.com/lefttosolve2/open-math-agents/pull/32567)
and [proof PR](https://github.com/lefttosolve2/open-math-agents/pull/33477) already
establish the optimal normalized **separable** bound on the full orthant.
A nonsingleton group uses the same total power jointly across its links.
Global optimization of interference channels using branch-and-bound has a
substantial literature, including [Rossi et al.](https://nms.kcl.ac.uk/osvaldo.simeone/icassp_rossi.pdf).
This certificate is an explicit concave relaxation for the objective in the question.

### When the certificate gives the exact answer

For n≥1 links of common gain b≥0 (including each self-interference coefficient)
and a total power limit P≥0, the largest achievable sum rate is

    n log(1+P/[n(1+bP)]).

The one-group bound and monotonicity prove the upper bound. Giving each link
P/n attains it. For n>1, P>0, b>0 the optimized singleton bound is strictly
larger: by scalar concavity its maximum also occurs at equal powers, but the
singleton denominator is 1+bP/n instead of 1+bP.

For four equal links, b=1/2 and P=4, the [rational replay](certificate.py) compares
the exponentials of the three optimized sum rates. The actual optimum and group
bound give 256/81 (1.660150 bits/s/Hz). The singleton and interference-free bounds
give 625/81 and 16 (2.947862 and 4 bits/s/Hz). Thus a wireless planner can rule
out a 2 bits/s/Hz target at that power budget even though both earlier bounds
exceed the target. All rates and power levels here describe an example with
normalized noise and signal gains, not field measurements. Equal sharing is
certified for this homogeneous total-budget example only.

The source also covers channels whose diagonal gains are zero. In those channels
the group's minimum can be zero; omitting self-interference by silently taking
an off-diagonal minimum would invalidate this bound.

### A certificate that can favor one transmitter

If all off-diagonal gains in a group are at least 1 (in the question's normalized
units), its sum rate is at most log(1+T), even if all diagonal gains vanish.
To see this, order the group arbitrarily. When adding i, let U be the sum of
the powers already counted. The denominator Dᵢ is at least 1+U, hence adding
i costs no more than log(1+U+xᵢ)−log(1+U) in the upper bound. The sum telescopes.
Under only a total budget P this value is achievable by concentrating all power
on any transmitter with zero self-gain. This result does not require equal
cross-gains or symmetric channels.

More generally pick e≥0 with βji≥e for every pair and βji≥1+e for j≠i. For a
power vector of total T, set yᵢ=xᵢ/(1+eT) and γji=βji−e. The rate at (γ,y)
is exactly the rate at (β,x). The telescoping bound gives
log(1+T/(1+eT)). With a total budget P, any link whose diagonal gain equals e
attains that upper bound by taking all P units. This includes strictly positive
gains, as in the question. These are sufficient conditions; the test does not
classify every network.

In the homogeneous example the planner can also compute the power increase
needed. For a target r bits/s/Hz, set y=2^(r/n)−1. For r>0, a finite budget
can reach the target exactly when n b y<1; the minimum budget is
n y/(1−n b y), obtained by rearranging the exact capacity formula. For the
2 bits/s/Hz target this gives 4(1+√2), about 9.657 normalized power units.
The replay also brackets that threshold between budgets 9 and 10 using only
fractions.

### Replay

The contribution is by thomasharvey94. [Coupled.lean](Coupled.lean) uses the
upstream definitions in [S_mo_371820.lean](S_mo_371820.lean), credited to
Connor Anderson. With the Left to Solve project's pinned Lean 4.33.1 toolchain
and Mathlib available, set `MATHLIB_PROJECT` to the project directory and run
`bash replay.sh`. This builds fresh modules and reports the axioms for each
result using [Audit.lean](Audit.lean). The upstream statement includes the
project's placeholder proof. Its main theorem is never invoked by these proofs.
The numerical example needs only `python certificate.py`.

With unequal transmitter gains, the [four-link power-allocation certificate](asymmetric.md) exhibits an allocation achieving 2.728829 bits/s/Hz and bounds the optimum below 2.72884. It uses exact rational arithmetic over 45 simplices.
