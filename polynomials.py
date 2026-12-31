"""Exact proofs of the polynomial inequalities in AR.tex.

  D.1.3  app:propagate            the last inequality in the proof of eq:propagate
  D.2.1  subsec:common-shape      lem:uniform applies after one miss, but delta violates it
  D.2.2  subsec:mean-two-misses   A F(B) > K(1) at xi_2 = 2 u_1
  D.3.2  app:trial                the condition that implies eq:trial-body

Each check is a function that returns the left side minus the right side of an inequality,
written as in the paper. The script calls it with variables instead of numbers. This
clears all denominators and gives a product of powers of polynomials with integer
coefficients. The script then proves that each factor has a constant sign on the domain,
which is a box, and that the product is positive.

The sign of a polynomial on a box comes from its Bernstein coefficients. Substitute
x = lo + (hi - lo) t/(1 + t) in every variable and multiply by powers of 1 + t. If all
new coefficients are positive, the polynomial is positive on the closed box. If none is
negative and the one at the upper corner is positive, it is positive wherever no
variable equals its lower end. All arithmetic is exact.

Usage: python3 polynomials.py
"""
import random
import sys
from fractions import Fraction as Q
from math import comb, gcd, lcm, prod


class Poly:
    """A polynomial with integer coefficients, stored by exponents."""

    def __init__(self, terms):
        self.terms = {e: c for e, c in terms.items() if c}
        self.key = frozenset(self.terms.items())

    def __hash__(self):
        return hash(self.key)

    def __eq__(self, other):
        return self.key == other.key

    def __call__(self, *point):
        return sum(c * prod(x**k for x, k in zip(point, e)) for e, c in self.terms.items())

    def degrees(self):
        return [max(d) for d in zip(*self.terms)]

    def __mul__(self, other):
        """Multiplies two polynomials as two large integers (Kronecker substitution)."""
        a, b = self.terms, other.terms
        sizes = [d + e + 1 for d, e in zip(self.degrees(), other.degrees())]
        bound = max(map(abs, a.values())) * max(map(abs, b.values())) * min(len(a), len(b))
        width = bound.bit_length() // 8 + 1  # bytes per coefficient, including the sign
        strides, total = [], 1
        for size in reversed(sizes):
            strides.insert(0, total)
            total *= size

        def pack(terms):
            parts = bytearray(width * total), bytearray(width * total)
            for e, c in terms.items():
                i = width * sum(k * s for k, s in zip(e, strides))
                parts[c < 0][i:i + width] = abs(c).to_bytes(width, "little")
            return int.from_bytes(parts[0], "little") - int.from_bytes(parts[1], "little")

        half = 1 << (8 * width - 1)  # added to every coefficient to make it nonnegative
        shift = int.from_bytes(half.to_bytes(width, "little") * total, "little")
        digits = (pack(a) * pack(b) + shift).to_bytes(width * total, "little")
        return Poly({tuple(i // s % size for s, size in zip(strides, sizes)):
                     int.from_bytes(digits[width * i:width * (i + 1)], "little") - half
                     for i in range(total)})

    def divided_by(self, other):
        """The quotient, or None if there is none with integer coefficients."""
        point = [random.randrange(10**6, 10**7) for _ in self.degrees()]
        if self(*point) % (other(*point) or 1):
            return None
        lead = max(other.terms)
        rest, quotient = dict(self.terms), {}
        while rest:
            top = max(rest)
            e = tuple(i - j for i, j in zip(top, lead))
            c, remainder = divmod(rest[top], other.terms[lead])
            if remainder or min(e) < 0:
                return None
            quotient[e] = c
            for f, d in other.terms.items():
                g = tuple(i + j for i, j in zip(e, f))
                rest[g] = rest.get(g, 0) - c * d
                if not rest[g]:
                    del rest[g]
        return Poly(quotient)


class Ratio:
    """A rational function: a number times a product of powers of polynomials."""

    def __init__(self, number, powers=None):
        self.number = Q(number)
        self.powers = {f: k for f, k in (powers or {}).items() if k}

    @staticmethod
    def of(value):
        return value if isinstance(value, Ratio) else Ratio(value)

    def __call__(self, *point):
        return self.number * prod(Q(f(*point)) ** k for f, k in self.powers.items())

    def __mul__(self, other):
        other = Ratio.of(other)
        powers = dict(self.powers)
        for f, k in other.powers.items():
            powers[f] = powers.get(f, 0) + k
        return Ratio(self.number * other.number, powers)

    def __pow__(self, k):
        return Ratio(self.number**k, {f: k * j for f, j in self.powers.items()})

    def __add__(self, other):
        """Takes out the common factors, expands the rest, and reduces the fraction."""
        other = Ratio.of(other)
        factors = {**self.powers, **other.powers}
        if not factors or not self.number or not other.number:
            return Ratio(self.number + other.number, factors if self.number or other.number else None)
        common = {f: min(self.powers.get(f, 0), other.powers.get(f, 0)) for f in factors}
        zero = (0,) * len(next(iter(factors)).degrees())
        den = lcm(self.number.denominator, other.number.denominator)
        total = {}
        for part in (self, other):
            expanded = Poly({zero: int(part.number * den)})
            for f, k in common.items():
                for _ in range(part.powers.get(f, 0) - k):
                    expanded = expanded * f
            for e, c in expanded.terms.items():
                total[e] = total.get(e, 0) + c
        total = Poly(total)
        if not total.terms:
            return Ratio(0)
        content = gcd(*total.terms.values())
        low = [min(d) for d in zip(*total.terms)]
        rest = Poly({tuple(i - j for i, j in zip(e, low)): c // content for e, c in total.terms.items()})
        for f in factors:
            while common[f] < 0 and (quotient := rest.divided_by(f)):
                rest = quotient
                common[f] += 1
        result = Ratio(Q(content, den), common)
        for x, k in zip(variables(len(zero)), low):
            result = result * x**k
        constant = rest.terms.get(zero) if len(rest.terms) == 1 else None
        return result * (Ratio(constant) if constant else Ratio(1, {rest: 1}))

    def __truediv__(self, other):
        return self * Ratio.of(other) ** -1

    def __rtruediv__(self, other):
        return Ratio.of(other) * self**-1

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + -Ratio.of(other)

    def __rsub__(self, other):
        return -self + other

    __radd__, __rmul__ = __add__, __mul__


def variables(n):
    return [Ratio(1, {Poly({tuple(int(i == j) for j in range(n)): 1}): 1}) for i in range(n)]


def sign(poly, box, elevate, open_below):
    """The constant sign of poly on the box, or 0 if the coefficients do not show one."""
    terms = poly.terms
    corner = tuple(d + k for d, k in zip(poly.degrees(), elevate))
    for axis, (lo, hi) in enumerate(box):
        n = corner[axis]
        den = lcm(Q(lo).denominator, Q(hi).denominator)
        a, b = int(lo * den), int(hi * den)
        rows = []  # the coefficients of den^n (1+t)^n x^k = den^(n-k) (a + b t)^k (1+t)^(n-k)
        for k in range(n + 1):
            row = [den ** (n - k) * comb(n - k, j) for j in range(n - k + 1)]
            for _ in range(k):
                row = [a * u + b * v for u, v in zip(row + [0], [0] + row)]
            rows.append(row)
        new = {}
        for e, c in terms.items():
            for j, r in enumerate(rows[e[axis]]):
                f = e[:axis] + (j,) + e[axis + 1:]
                new[f] = new.get(f, 0) + c * r
        terms = new
    if open_below:
        if not terms.get(corner):
            return 0
    elif len(terms) < prod(d + 1 for d in corner) or 0 in terms.values():
        return 0
    if min(terms.values()) >= 0:
        return 1
    return -1 if max(terms.values()) <= 0 else 0


def check(name, gap, box, elevate=None, open_below=False):
    """Proves gap > 0 on a box. elevate lists additional factors 1 + t per variable."""
    elevate = elevate or [0] * len(box)
    ratio = gap(*variables(len(box)))
    for _ in range(5):  # test the algebra above against ordinary fractions
        point = [Q(random.randrange(1, 100), 100) * hi for _, hi in box]
        assert ratio(*point) == gap(*point)
    total = 1 if ratio.number > 0 else -1
    for f, k in ratio.powers.items():
        total *= sign(f, box, elevate, open_below) ** abs(k)
    largest = max(ratio.powers, key=lambda f: len(f.terms))
    print(f"{name}: largest factor has degrees {largest.degrees()}, {len(largest.terms)} terms: "
          f"{'VERIFIED' if total > 0 else 'NOT VERIFIED'}", flush=True)
    return total > 0


# ---------------------------------------------------------------- the inequalities

def upper_threshold(A, lam):  # lem:uniform
    return 1 / (1 + Q(9, 2) * lam / (A + Q(9, 5) * lam) + Q(17, 10) / A)


def propagation(rho, w, x, s):
    """app:propagate, with z = s z_max."""
    eta_lam = rho * w * x                               # lambda eta

    def H(r, t):
        return r + Q(9, 2) * rho * r * t / (r + Q(9, 5) * rho * t) + Q(17, 10) * rho * w

    delta = 1 / H(Q(1), Q(1))
    z_max = (1 + eta_lam + eta_lam**2 / 2) / (1 + eta_lam / 2 + rho * delta / x) - w * x
    G = 1 / ((1 + rho * z_max) * H(1 + (rho * w + rho / x) * z_max, 1 + w * z_max / (z_max + w * x)))
    f1 = 1 + (1 + (2 - rho) * w) * rho / 3 + rho**2 / 18
    z = s * z_max
    return (delta + w * x * (delta - G) / z_max
            - (z + w * x) * (1 - rho * w * delta - (x + rho * (1 + w * x) * z) / (2 * (1 + (f1 - 1) * z))))


Y0 = Q(11636, 10000)


def after_first_miss(x):
    """The fixed bidders when xi_1 = u_1 = x, with Delta bounded by eq:competition-lower."""
    q, a = x**2, x / (1 - x**2)
    y = (Y0 - x) / (1 - q)

    def F(p):
        return p / (1 + p) * (p / (p + a))

    A, lam = (1 + a) / y, 1 / (1 + y) + x / Y0
    delta = (y + 2 * (Y0 - y) / (1 + y + (1 + x) * Y0) - 1) / (y * F(y))
    return A, lam, delta, y, F


def common_shape(number):
    """subsec:common-shape: the hypotheses of lem:uniform and delta > its bound."""
    def gap(x):
        A, lam, delta, _, _ = after_first_miss(x)
        return (A - Q(14, 10), lam - Q(8, 10), A - lam - Q(6, 10), A * delta - upper_threshold(A, lam))[number]
    return gap


def second_cap(x):
    """subsec:mean-two-misses: A F(B) - K(1) at xi_1 = u_1 = x and xi_2 = 2x."""
    A, lam, delta, y, F = after_first_miss(x)
    return A * F(1 / (2 * x)) / F(y) - (A + 1 - (1 + lam) * delta)


def trial(sigma, w):
    """app:trial, with sigma = sqrt(2 rho)."""
    rho = sigma**2 / 2
    x = (1 + sigma) / 7
    eta_lam = rho * w * x                               # lambda eta
    eta = w * eta_lam
    delta = 1 / (Q(12, 10) + sigma + rho / 2 + Q(16, 10) * rho * w)
    u = ((1 - rho * w * delta) * (1 - eta_lam / 2) ** 2
         - (1 - rho) * w * x * (1 - eta_lam / 2 + eta / (2 * (1 - eta))))
    z = w * x * u / (1 - u)
    y = 1 / (1 + rho * w * z)
    loss = (rho * z * y + x * (1 + (1 - u) * (rho * w * z + eta_lam / 2) / (1 - eta_lam / 2))) / 2
    return z * (1 - loss) + (1 - u) * (1 - rho * z * y) / (3 * (1 / y + rho * z / x)) - delta / y


def main():
    random.seed(1)
    good = check("D.1.3", propagation, [(0, 1), (0, Q(5, 4)), (0, 1), (0, 1)], [0, 0, 20, 0], open_below=True)
    for label, lo, hi in (("[0.34, 0.38]", Q(34, 100), Q(38, 100)), ("[0.65, 1/y_0]", Q(65, 100), 1 / Y0)):
        for i, claim in enumerate(("A > 1.4", "lambda > 0.8", "A - lambda > 0.6", "delta > bound")):
            good &= check(f"D.2.1, xi_1 in {label}, {claim}", common_shape(i), [(lo, hi)])
    good &= check("D.2.2", second_cap, [((Y0 - 1) / 2, Q(1, 4))])
    good &= check("D.3.2", trial, [(0, 1), (0, Q(2, 3))])
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
