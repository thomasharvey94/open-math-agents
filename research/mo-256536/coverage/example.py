"""Student interval for the twelve readings in MathOverflow question 256536."""
from fractions import Fraction
from math import atan, cos, isclose, pi, sin, sqrt
from scipy.stats import t


def cosine_integral(power, angle):
    """Integral of cos(theta)^power on [0, angle], for nonnegative even power."""
    value = angle
    for k in range(2, power + 1, 2):
        value = (sin(angle) * cos(angle)**(k-1) + (k-1)*value) / k
    return value


def checked_quantile(probability):
    critical = t.ppf(probability, df=11)
    angle = atan(critical / sqrt(11))
    cdf = 0.5 + cosine_integral(10, angle) / (2 * cosine_integral(10, pi/2))
    assert isclose(cdf, probability, abs_tol=1e-12, rel_tol=0)
    return critical


def two_record_rejection(scale_ratio, critical):
    """Exact conditional tail, evaluated in floating point."""
    k = (critical - 1) / (critical + 1)
    return atan((1 / k - k) / (scale_ratio + 1 / scale_ratio)) / pi


if __name__ == "__main__":
    # Readings from Dallatorre's published example, in hundredths.
    readings = [Fraction(k, 100) for k in (39,68,82,135,138,162,170,171,185,214,289,369)]
    n = len(readings)
    mean = sum(readings) / n
    variance = sum((x-mean)**2 for x in readings) / (n-1)
    print("Mean and unbiased sample variance:", mean, variance)
    for confidence in (0.95, 0.99):
        c = checked_quantile((1+confidence)/2)
        half = c * sqrt(variance/n)
        print(f"{confidence:.0%}: critical {c:.9f}, interval [{mean-half:.6f}, {mean+half:.6f}]")
        c2 = t.ppf((1+confidence)/2, df=1)
        assert isclose(two_record_rejection(1, c2), 1-confidence, abs_tol=1e-10)
        for ratio in (0.125, 0.5, 2, 8):
            assert two_record_rejection(ratio, c2) < 1-confidence
