"""Apply D(I-R)^-1 to sparse right-hand sides with exact residual bounds."""

from collections import defaultdict, deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction


Rational = int | str | Fraction


def rational(value: Rational) -> Fraction:
    if not isinstance(value, (int, str, Fraction)):
        raise TypeError("use exact rational inputs as integers, strings, or Fractions")
    return Fraction(value)


@dataclass(frozen=True)
class Approximation:
    values: dict[int, Fraction]
    error_bound: Fraction
    pushes: int
    edge_updates: int


class SparseAbsorption:
    """Preprocess a finite column-stochastic matrix stored as sparse columns."""

    def __init__(self, columns: Sequence[Mapping[int, Rational]]) -> None:
        size = len(columns)
        if size == 0:
            raise ValueError("supply at least one column")

        diagonal = []
        transitions = []
        incoming = [[] for _ in columns]
        for source, column in enumerate(columns):
            exact_column = {i: rational(value) for i, value in column.items()}
            if any(type(i) is not int or not 0 <= i < size for i in exact_column):
                raise ValueError(f"column {source} has an invalid row index")
            if any(p < 0 for p in exact_column.values()) or sum(exact_column.values()) != 1:
                raise ValueError(f"column {source} must be nonnegative and sum to one")
            diagonal.append(exact_column.get(source, Fraction(0)))
            arcs = tuple((i, p) for i, p in exact_column.items() if i != source and p > 0)
            transitions.append(arcs)
            for target, _ in arcs:
                incoming[target].append(source)

        reachable = {i for i, p in enumerate(diagonal) if p > 0}
        queue = deque(reachable)
        while queue:
            for source in incoming[queue.popleft()]:
                if source not in reachable:
                    reachable.add(source)
                    queue.append(source)
        if len(reachable) != size:
            raise ValueError("some states cannot reach positive diagonal absorption, so I-R is singular")

        self.diagonal = tuple(diagonal)
        self.transitions = tuple(transitions)

    def _push_nonnegative(self, vector: dict[int, Fraction], tolerance: Fraction) -> Approximation:
        residual = vector.copy()
        queue = deque(residual)
        absorbed = defaultdict(Fraction)
        remaining = sum(residual.values(), start=Fraction(0))
        pushes = edge_updates = 0
        while remaining > tolerance:
            source = queue.popleft()
            amount = residual.pop(source)
            captured = self.diagonal[source] * amount
            if captured:
                absorbed[source] += captured
                remaining -= captured
            for target, probability in self.transitions[source]:
                if target not in residual:
                    queue.append(target)
                    residual[target] = Fraction(0)
                residual[target] += probability * amount
                edge_updates += 1
            pushes += 1
        return Approximation(dict(absorbed), remaining, pushes, edge_updates)

    def apply(self, vector: Mapping[int, Rational], tolerance: Rational) -> Approximation:
        """Return a sparse approximation with an absolute l1 error certificate."""
        tolerance = rational(tolerance)
        if tolerance <= 0:
            raise ValueError("tolerance must be positive")
        if any(type(i) is not int or not 0 <= i < len(self.diagonal) for i in vector):
            raise ValueError("right-hand side has an invalid row index")
        exact = {i: rational(value) for i, value in vector.items()}
        positive = {i: value for i, value in exact.items() if value > 0}
        negative = {i: -value for i, value in exact.items() if value < 0}
        if not negative:
            return self._push_nonnegative(positive, tolerance)
        if not positive:
            result = self._push_nonnegative(negative, tolerance)
            return Approximation({i: -p for i, p in result.values.items()}, result.error_bound,
                                 result.pushes, result.edge_updates)

        plus = self._push_nonnegative(positive, tolerance / 2)
        minus = self._push_nonnegative(negative, tolerance - plus.error_bound)
        values = {i: plus.values.get(i, 0) - minus.values.get(i, 0)
                  for i in plus.values.keys() | minus.values.keys()}
        return Approximation(
            {i: value for i, value in values.items() if value},
            plus.error_bound + minus.error_bound,
            plus.pushes + minus.pushes,
            plus.edge_updates + minus.edge_updates,
        )
