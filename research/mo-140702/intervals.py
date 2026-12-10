"""Exact prefix intervals under the Beta(1,1) Bernoulli-mixture source."""
from fractions import Fraction as F
from itertools import product
from math import comb


def series_interval(bits):
    low = F(0)
    ones = 0
    for n, bit in enumerate(bits):
        if bit:
            low += F(1, (n + 2) * comb(n + 1, ones))
            ones += 1
    width = F(1, (len(bits) + 1) * comb(len(bits), ones))
    return low, low + width


def arithmetic_interval(bits):
    low, high, zeros, ones = F(0), F(1), 0, 0
    for bit in bits:
        split = low + (high-low) * F(zeros+1, zeros+ones+2)
        if bit:
            low = split
            ones += 1
        else:
            high = split
            zeros += 1
    return low, high


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions to check intervals.')
    for n in range(11):
        right = F(0)
        for word in product((0, 1), repeat=n):
            low, high = series_interval(word)
            assert (low, high) == arithmetic_interval(word)
            assert low == right and high > low
            right = high
        assert right == 1
    print('Checked 2,047 exact prefix intervals across lengths zero through ten.')
    for word in ('0','1','01','101','1011','0000'):
        low, high = series_interval(tuple(map(int, word)))
        print(word, f'[{low}, {high})', 'width', high-low)
