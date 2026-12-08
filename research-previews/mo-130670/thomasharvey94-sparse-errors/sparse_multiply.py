"""Exact worst-case relative squared error for rational matrix-vector inputs."""

from fractions import Fraction


def worst_case(matrix, vector, budget):
    """Return (squared relative error, replacement entries).

    Each replacement is (row, column, new value). Inputs are converted to
    fractions; use decimal strings for exact decimal input.
    """
    p = tuple(map(Fraction, vector))
    rows = [tuple(map(Fraction, row)) for row in matrix]
    if not isinstance(budget, int) or budget < 0:
        raise ValueError('budget must be a nonnegative integer')
    if any(len(row) != len(p) for row in rows):
        raise ValueError('matrix rows must have the same length as the vector')

    weights = [tuple(a * x for a, x in zip(row, p)) for row in rows]
    denominator = sum(sum(row) ** 2 for row in weights)
    if denominator == 0:
        raise ValueError('relative error requires a nonzero unperturbed product')

    budget = min(budget, len(rows) * len(p))
    best = [Fraction(0)] * (budget + 1)
    traceback = []
    for w in weights:
        upper_order = sorted(range(len(p)), key=lambda j: max(w[j], -2 * w[j]), reverse=True)
        lower_order = sorted(range(len(p)), key=lambda j: max(-w[j], 2 * w[j]), reverse=True)
        upper = lower = Fraction(0)
        row_values = [Fraction(0)]
        row_directions = [True]
        for uj, lj in zip(upper_order[:budget], lower_order[:budget]):
            upper += max(w[uj], -2 * w[uj])
            lower += max(-w[lj], 2 * w[lj])
            row_values.append(max(upper, lower) ** 2)
            row_directions.append(upper >= lower)

        choices = []
        next_best = []
        for available in range(budget + 1):
            value, neg_spent = max(
                (best[available - spent] + row_values[spent], -spent)
                for spent in range(min(available, len(row_values) - 1) + 1)
            )
            choices.append(-neg_spent)
            next_best.append(value)
        traceback.append((choices, row_directions, upper_order, lower_order))
        best = next_best

    witness = []
    available = budget
    for row_index in reversed(range(len(rows))):
        choices, row_directions, upper_order, lower_order = traceback[row_index]
        spent = choices[available]
        use_upper = row_directions[spent]
        order = upper_order if use_upper else lower_order
        for j in order[:spent]:
            a = rows[row_index][j]
            if weights[row_index][j] != 0:
                doubles = (weights[row_index][j] >= 0) == use_upper
                witness.append((row_index, j, 2 * a if doubles else -a))
        available -= spent

    return best[budget] / denominator, sorted(witness)
