"""Example 3.3 (ex:six) of AR.tex: a market of six triangular bidders with OPT_4 > 2.1636.

For each cap in turn, the script proposes a decimal c slightly below the root v of
eq:root and then proves c < v: at the price c, the midpoint sum of the integral exceeds
the right side. The integrand is convex, so the midpoint sum is at most the integral.
By lem:root, a root does not increase when the earlier caps and odds are replaced by
lower bounds, so each bound can be used for the later caps. The proposals come from
floating-point numbers, but every comparison is exact.

Usage: python3 six_bidders.py
"""
import sys
from fractions import Fraction as Q
from math import floor, prod

HIT = [Q(27, 100), Q(53, 100), Q(70, 100), Q(82, 100), Q(1)]  # q_1, ..., q_5
PIECES = 1000       # subintervals of each integral
DIGITS = 9          # decimals of the proposed caps
GRID = 10**25       # exact summands are rounded down to multiples of 1/GRID


def excess(cap, odds, start, hit, number):
    """The midpoint sum minus the right side at the price cap; start is 1/v_j.

    number is Fraction for a proof and float for a proposal.
    """
    cap, start, hit = number(cap), number(start), number(hit)
    odds = [number(a) for a in odds]
    width = (1 / cap - start) / PIECES
    total = 0
    for k in range(PIECES):
        t = start + width * (2 * k + 1) / 2
        value = sum(a * a / (1 + a * t) for a in odds) / prod(1 + a * t for a in odds)
        total += Q(floor(value * GRID), GRID) if number is Q else value
    return total * width - hit * cap * prod(cap / (cap + a) for a in odds)


def propose(odds, start, hit):
    """A decimal just below the root, found by bisection."""
    low, high = 0.1, float(1 / start) if start else 10.0
    for _ in range(50):
        middle = (low + high) / 2
        if excess(middle, odds, start, hit, float) > 0:
            low = middle
        else:
            high = middle
    return Q(floor(low * 10**DIGITS) - 1, 10**DIGITS)


def main():
    odds, start = [Q(1)], Q(0)  # the unit bidder
    revenue, miss = Q(1), Q(1)
    for j, hit in enumerate(HIT, 1):
        cap = propose(odds, start, hit)
        if excess(cap, odds, start, hit, Q) <= 0:
            print(f"Example 3.3: the bound v_{j} > {float(cap)} is NOT VERIFIED")
            return 1
        print(f"Example 3.3: v_{j} > {float(cap):.{DIGITS}f}")
        revenue += miss * hit * cap  # eq:objective
        miss *= 1 - hit
        if hit < 1:
            odds.append(cap * hit / (1 - hit))
            start = 1 / cap
    good = revenue > Q(21636, 10000)
    print(f"Example 3.3: OPT_4 > {floor(revenue * 10**8) / 10**8:.8f} > 2.1636 "
          f"{'VERIFIED' if good else 'NOT VERIFIED'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
