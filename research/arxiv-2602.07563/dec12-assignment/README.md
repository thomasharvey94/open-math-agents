# How much might the cheapest matching cost?

For progress on the transform, see the [finite computations and error estimates](finite.md).

For known travel times and possible absences, see the [interactive dispatch planner](coverage.html) and [its verified staffing example](reserve.md). That calculation requires no distributional assumptions.

[Calculator](matching_cost.py) · [Tests](check_cost.py) · [Lean reduction](../dec12-assignment-official/README.md) · [Cubic bound](wide.md) · [Quadratic bound on paper](quadratic.md)

A planner can use this model to benchmark a matching algorithm or choose an illustrative cost threshold before seeing the quotes. Choose $k$ pairs between groups of $m$ and $n$ members. No member may be reused. All quotes must be available when choosing, every pairing must be possible, and all costs are independent exponential random variables with the same mean. These assumptions are often too strong for real procurement. The calculator is a benchmark for that model.

Suppose 12 candidates can do each of 20 tasks and the planner can choose any five tasks with different candidates. Let the mean individual quote be 100 cost units. There are 240 quotes from which the five cheapest compatible pairs can be selected.

Run the following with Python 3.10 or later, without additional packages.

~~~sh
python matching_cost.py 5 12 20 --mean 100 --budget 14.29 --tail 0.05
python check_cost.py
~~~

The expected optimum is about 7.6493 units. A budget of 14.28 has overrun probability just above 5%, while 14.29 brings the probability just below 5%. The model's exact 5% threshold lies between 14.28834628 and 14.28834629. If all five tasks are specified in advance, use a group of size five on the task side. That is a different decision with fewer options.

### Method

[Wästlund, equations (40) and (41)](https://arxiv.org/pdf/2602.07563#page=31) give the transform of the minimum cost. Evaluate at $z=-s$ to get its Laplace transform. The code stores rational partial fractions and retains repeated poles. Inverting $(1-F(-s))/s$ gives the probability of exceeding a threshold as a sum of polynomials times decreasing exponentials. A different mean simply scales the cost.

All coefficients are rational. For each exponential the program reduces the argument by powers of two, brackets the exponential by two consecutive alternating Taylor sums and squares back with outward rounding. It increases precision until the requested absolute width is reached. Budget search uses bisection and only moves an endpoint when the probability enclosure proves the direction.

The tests compare the fractions with direct exact recurrence evaluations, exchange the two groups, check the [classical expectation formula](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/exact-expectations-and-distributions-for-the-random-assignment-problem/9D846C840A833AEDA38A969A2E4D295C), and recompute probabilities with 130-digit decimal arithmetic. They cover 45 parameter sets, including 23 with repeated poles.

The calculator uses the published recurrence. It does not need the zero-free conjecture. The formal proofs cover properties of the recurrence. They do not certify this Python implementation or the identification with the original integral.
