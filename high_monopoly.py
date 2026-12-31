"""Appendix B.1 (subsec:high-monopoly) of AR.tex: R_0 e^T <= 1.307, 1.20, 1.16.

For alpha = 0.70, 0.85, 0.96, the paper bounds T by the integral over [0, 10/7] of

    g(u) = (1 - sum_{j=0}^3 v^j/d^(j+1)) [(1 + a d) e^(-a v) - 1]_+ / [1 + a (u - v)]^2,

where v = min(u, 1), a = alpha/(1 - 3 alpha/7) and d = 1 + 1/alpha. Both factors of the
numerator are nonnegative and nonincreasing, so a left Riemann sum bounds the integral
over [0, 1] from above. On [1, 10/7] the integral is elementary. The script also checks
the three statements that follow these bounds. All arithmetic is exact, and e^x is
bounded by its Taylor series.

Usage: python3 high_monopoly.py
"""
import sys
from fractions import Fraction as Q
from math import ceil

R0 = Q(70, 100)
PIECES = 2000       # subintervals of [0, 1]
GRID = 10**25       # summands are rounded up to multiples of 1/GRID


def exp_bounds(x, terms=30):
    """Lower and upper bounds on e^x for 0 <= x <= 2."""
    term, total = Q(1), Q(1)
    for k in range(1, terms + 1):
        term = term * x / k
        total += term
    # the ratio of consecutive remaining terms is at most x/(terms + 1) <= 1/2
    return total, total + 2 * term * x / (terms + 1)


def parameters(alpha):
    return alpha / (1 - 3 * alpha / 7), 1 + 1 / alpha


def upper_numerator(alpha, v):
    a, d = parameters(alpha)
    return (1 - sum(v**j / d ** (j + 1) for j in range(4))) * max(0, (1 + a * d) / exp_bounds(a * v)[0] - 1)


def upper_t(alpha):
    a, _ = parameters(alpha)
    left_sum = sum(ceil(upper_numerator(alpha, Q(k, PIECES)) * GRID) for k in range(PIECES))
    return Q(left_sum, GRID * PIECES) + upper_numerator(alpha, Q(1)) * Q(3, 7) / (1 + 3 * a / 7)


def report(claim, holds):
    print(f"B.1: {claim} {'VERIFIED' if holds else 'NOT VERIFIED'}")
    return holds


def main():
    good = True
    for alpha, bound in ((Q(70, 100), Q(1307, 1000)), (Q(85, 100), Q(120, 100)), (Q(96, 100), Q(116, 100))):
        value = R0 * exp_bounds(upper_t(alpha))[1]
        good &= report(f"alpha = {float(alpha):.2f}: R_0 e^T < {ceil(value * 10**6) / 10**6:.6f} <= {float(bound):.3f}",
                       value <= bound)

    # The end value of the integrand for alpha = 0.70, with 1/(d - v) in place of the
    # smaller sum, so that it is also a lower bound on g.
    a, d = parameters(Q(70, 100))
    end = (1 - 1 / (d - 1)) * ((1 + a * d) / exp_bounds(a)[1] - 1) / (1 + 3 * a / 7) ** 2
    good &= report("alpha = 0.70: the integrand stays above 0.038", end > Q(38, 1000))

    # 1.307 e^(-0.038 x) is convex in x = 1/t and equals 1.307 at x = 0, so it is at most
    # 1.307 - 0.048 x on [0, 1/R_0] if this holds at x = 1/R_0.
    good &= report("1.307 e^(-0.038/t) <= 1.307 - 0.048/t for t >= 0.70",
                   Q(1307, 1000) / exp_bounds(Q(38, 1000) / R0)[0] <= Q(1307, 1000) - Q(48, 1000) / R0)

    # The right side of eq:monopoly-bound at t = R_0 r/(r - 0.448), with 1.307 - 0.048/t in
    # place of R_0 e^T. Three values determine the quadratic c2 r^2 + c1 r + c0.
    def numerator(r):
        x = (r - Q(448, 1000)) / (R0 * r)  # 1/t
        bound = r * (1 - R0 * x) + (Q(1307, 1000) - Q(48, 1000) * x) * (1 + (1 - r) * x / (1 - x))
        return (Q(21636, 10000) - bound) * R0 * (Q(448, 1000) - Q(3, 10) * r)

    p, q, r = Q(7, 10), Q(8, 10), Q(1)
    slope = (numerator(q) - numerator(p)) / (q - p)
    c2 = ((numerator(r) - numerator(q)) / (r - q) - slope) / (r - p)
    c1 = slope - c2 * (p + q)
    c0 = numerator(p) - c1 * p - c2 * p * p
    quadratic = all(numerator(x) == c2 * x * x + c1 * x + c0 for x in (Q(3, 4), Q(17, 20), Q(9, 10), Q(19, 20)))
    good &= report("the gap at t = R_0 r/(r - 0.448) has a positive quadratic numerator",
                   quadratic and c2 > 0 and c1 * c1 < 4 * c2 * c0)
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
