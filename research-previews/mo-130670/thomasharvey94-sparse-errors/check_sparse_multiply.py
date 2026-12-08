from fractions import Fraction
from itertools import combinations, product
from random import Random

from sparse_multiply import worst_case


def squared(values):
    return sum(x ** 2 for x in values)


def multiply(matrix, vector):
    return [sum(a * x for a, x in zip(row, vector)) for row in matrix]


def exhaustive(matrix, vector, denominator, budget):
    weights = [tuple(a * x for a, x in zip(row, vector)) for row in matrix]
    positions = list(product(range(len(matrix)), range(len(vector))))
    maximum = 0
    for count in range(min(budget, len(positions)) + 1):
        for selected in combinations(positions, count):
            for factors in product((-1, -2, 1), repeat=count):
                error = [0] * len(matrix)
                for (i, j), factor in zip(selected, factors):
                    error[i] += factor * weights[i][j]
                maximum = max(maximum, squared(error))
    return Fraction(maximum, denominator)


def check_witness(matrix, vector, budget, value, witness):
    assert len(witness) <= budget
    assert len({(i, j) for i, j, _ in witness}) == len(witness)
    altered = [list(row) for row in matrix]
    for i, j, new in witness:
        old = matrix[i][j]
        assert new in (0, -old, 2 * old)
        altered[i][j] = new
    baseline = multiply(matrix, vector)
    error = [a - b for a, b in zip(multiply(altered, vector), baseline)]
    assert Fraction(squared(error), squared(baseline)) == value


if __name__ == '__main__':
    rng = Random(130670)
    tested = 0
    for height, width in ((1, 3), (2, 2), (2, 3), (3, 2)):
        for _ in range(8):
            matrix = [[rng.randint(-3, 3) for _ in range(width)] for _ in range(height)]
            vector = [rng.randint(-3, 3) for _ in range(width)]
            denominator = squared(multiply(matrix, vector))
            if denominator == 0:
                continue
            for budget in range(height * width + 2):
                value, witness = worst_case(matrix, vector, budget)
                assert value == exhaustive(matrix, vector, denominator, budget)
                check_witness(matrix, vector, budget, value, witness)
                tested += 1

    size = 8
    matrix = [[10 if i == j else int((i - j) % size in (1, size - 1))
               for j in range(size)] for i in range(size)]
    vector = [1] * len(matrix)
    value, witness = worst_case(matrix, vector, 2)
    check_witness(matrix, vector, 2, value, witness)
    assert value == Fraction(25, 36)
    assert value == exhaustive(matrix, vector, squared(multiply(matrix, vector)), 2)
    print(f'{tested + 1} exhaustive checks passed.')
    print(f'Example with a budget of 2: squared relative error {value}; witness {witness}')
