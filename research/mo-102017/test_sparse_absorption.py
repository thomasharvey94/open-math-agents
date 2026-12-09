from fractions import Fraction
import unittest

from sparse_absorption import SparseAbsorption


def exact_dense(columns, rhs):
    """Independent dense rational elimination for the small examples."""
    size = len(columns)
    matrix = [[Fraction(row == col) if row == col else -Fraction(columns[col].get(row, 0))
               for col in range(size)] + [Fraction(rhs.get(row, 0))] for row in range(size)]
    for col in range(size):
        pivot = next(row for row in range(col, size) if matrix[row][col])
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        scale = matrix[col][col]
        matrix[col] = [value / scale for value in matrix[col]]
        for row in range(size):
            if row == col or not matrix[row][col]:
                continue
            factor = matrix[row][col]
            matrix[row] = [a - factor * b for a, b in zip(matrix[row], matrix[col])]
    return [matrix[i][-1] * Fraction(columns[i].get(i, 0)) for i in range(size)]


def actual_error(expected, result):
    return sum(abs(value - result.values.get(i, 0)) for i, value in enumerate(expected))


class SparseAbsorptionTests(unittest.TestCase):
    def setUp(self):
        self.columns = [{1: 1}, {0: "1/2", 1: "1/4", 2: "1/4"}, {2: 1}]
        self.engine = SparseAbsorption(self.columns)

    def test_zero_diagonal_can_reach_absorption(self):
        result = self.engine.apply({0: 1}, "1/100000")
        exact = exact_dense(self.columns, {0: 1})
        self.assertEqual(exact, [0, Fraction(1, 2), Fraction(1, 2)])
        self.assertEqual(actual_error(exact, result), result.error_bound)
        self.assertLessEqual(result.error_bound, Fraction(1, 100000))

    def test_signed_right_hand_side(self):
        rhs = {0: 2, 1: -1, 2: "-1/2"}
        result = self.engine.apply(rhs, "1/1000")
        self.assertLessEqual(actual_error(exact_dense(self.columns, rhs), result), result.error_bound)
        self.assertLessEqual(result.error_bound, Fraction(1, 1000))

    def test_zero_input_and_singular_graph(self):
        self.assertEqual(self.engine.apply({}, 1).error_bound, 0)
        with self.assertRaisesRegex(ValueError, "singular"):
            SparseAbsorption([{1: 1}, {0: 1}, {2: 1}])

    def test_karate_graph_repeat_queries(self):
        from graph_example import karate_columns

        try:
            columns = karate_columns()
        except ImportError:
            self.skipTest("NetworkX is required for the optional graph example")
        engine = SparseAbsorption(columns)
        tolerance = Fraction(1, 10**8)
        for source in (4, 9, 24):
            with self.subTest(source=source):
                result = engine.apply({source: 1}, tolerance)
                expected = exact_dense(columns, {source: 1})
                self.assertEqual(actual_error(expected, result), result.error_bound)
                self.assertLessEqual(result.error_bound, tolerance)


if __name__ == "__main__":
    unittest.main()
