"""Compares the formulas in the C++ programs with the displays in AR.tex.

Evaluates the displays directly, in the paper's variables, at random points, and
computes every integral numerically. Each program prints an enclosure of its test and
of every condition at the same points. The script checks that the directly computed
test lies in the enclosure and that the signs of all conditions agree.

Usage: python3 compare_with_paper.py FOLDER
where FOLDER contains the compiled programs second_slope, binding_cap,
first_two_caps and first_two_triangular.
"""
import math
import os
import random
import subprocess
import sys


def integrate(f, start, end, panels=8):
    """The five-point Gauss rule on equal panels."""
    nodes = ((0, 0.5688888888888889), (0.5384693101056831, 0.4786286704993665),
             (-0.5384693101056831, 0.4786286704993665), (0.9061798459386640, 0.2369268850561891),
             (-0.9061798459386640, 0.2369268850561891))
    h = (end - start) / panels
    return h / 2 * sum(w * f(start + h * (k + 0.5 + x / 2)) for k in range(panels) for x, w in nodes)


def upper(A, lam):  # lem:uniform
    return 1 / (1 + 4.5 * lam / (A + 1.8 * lam) + 1.7 / A)


def lower(A, lam):  # lem:force
    return 1 / (1.2 + math.sqrt(2 * lam / A) + lam / (2 * A) + 1.6 / A)


# ------------------------------------------------------- app:second-slope (D.1.2)

def second_slope(threshold, unit_b, rho, w, x, b):
    A, lam = 1 / (rho * w), 1 / w
    eta = x / (A * lam)
    xi = 1 - eta
    d = threshold(A, lam)
    x_star = 1 - rho * (1 + w) * d
    c = (1 + lam * eta + (lam * eta) ** 2 / 2) / (1 + x_star / A)
    l = 1 / c - xi
    t_c = b + c * (1 - b * xi)
    e = b**2 / (A + 2 * b / (1 + 2 * b * l))  # eq:outside-price
    m = 1 if unit_b else min(1, e / (1 - b * xi))
    t = max(t_c, (1 - m) / (1 - xi * m))
    v = A * (t - 1)
    test = (d + v - v**2 / (2 * min(1, t))  # eq:second-slope-test
            - w * x * (t * (x_star - x / 2) + (A + x_star) * m * (1 - t * xi))
            - A * l * b**2 / (2 + lam))
    b_plus = (1 - d / A + A * (l - eta)) / (1 + (A - 1 + d / A) * l)
    needed = [x_star - x * (1 + lam * eta / 2), b_plus - b]
    if threshold is upper:
        needed += [5 / 7 - rho * w, 1 - rho - 0.6 * rho * w, 1 - w * (1 - rho)]
    else:
        needed += [1 / 2 - w * (1 - rho)]
    return test, needed


# ------------------------------------------------------------ app:binding (D.3.3)

def binding_cap(slack, rho, w, x, z):
    A, lam = 1 / (rho * w), 1 / w
    eta = x / (A * lam)
    xi = 1 - eta
    d = lower(A, lam)
    x_star = 1 - rho * (1 + w) * d
    y = 1 / (1 + z / A)
    u = z / (z + w * x)  # eq:tri-params
    miss = w * x / (y * (z + w * x))

    def u_min(delta):  # eq:allowance-bounds
        return ((1 - rho * w * delta) * (1 - lam * eta / 2) ** 2
                - (1 - rho) * w * x * (1 - lam * eta / 2 + eta / (2 * xi)))

    def u_max(delta):  # eq:allowance-bounds
        return ((1 - rho * w * delta - (1 - rho) * w * x * (1 + (lam + 1 - rho) * eta / 2))
                / (1 + lam * eta + (lam * eta) ** 2 / 2))

    needed = [1 / 2 - w * (1 - rho), x_star - x * (1 + lam * eta / 2),
              u_max(d) - u, z * y + w * x * (x_star - x / 2) - d]
    if slack:
        lam_B = lam * xi / (1 - (1 - rho) * eta)
        start = max(1 - xi * u_max(d), 1 / (1 + lam_B))  # eq:miss-range, eq:slack-test
        end = min(miss, 1 - xi * u_min(upper(A, lam)))

        def gap(m):  # eq:slack-test
            return (1 + lam_B) * m - 1 - (A * xi - lam / 2) * miss * (m - w * x)

        needed += [end - start, max(gap(start), gap(end))]
    else:
        needed += [miss - min(w, 1 / 2)]
    f = 1 + (1 + (2 - rho) * w) * rho * z / 3 + (rho * z) ** 2 / 18
    loss = (rho * z + x / y * (z + w * x * (1 + lam * eta / 3) * f)  # eq:average
            / (z + w * x * (1 + z / (3 * A)))) / (2 * f)
    r_A = 1 / y + rho * z / x
    r_lam = 1 / (1 - rho * (1 - y)) + w * u
    H = r_A / upper(A * r_A, lam * r_lam)
    test = d / y - z * (1 - loss) - (1 - u) / ((1 + rho * z / 2) ** 2 * H)  # eq:propagate-test
    return test, needed


# --------------------------------------------------------- app:first-two (D.2.2-3)

class Fixed:
    """The fixed bidders after some misses: the unit bidder and bidders (xi_i, u_i)."""

    def __init__(self, target, bidders):
        self.odds, self.xi, self.y, self.miss = [1.0], [0.0], target, []
        for xi, u in bidders:
            q = xi * u
            self.odds.append(u / (1 - q))
            self.xi.append(xi)
            self.miss.append(1 - q)
            self.y = (self.y - u) / (1 - q)
        self.A = sum(self.odds) / self.y
        self.lam = self.count(self.y)

    def count(self, p):
        return sum(a / (p + a) for a in self.odds)

    def reject(self, p):
        return math.prod(p / (p + a) for a in self.odds)

    def competition(self, p):  # eq:cf-formula
        total = 0
        for j in range(1, len(self.odds)):
            total += self.odds[j] * sum(self.odds[:j]) * integrate(
                lambda t: 1 / math.prod(1 + a * t for a in self.odds[:j + 1]), self.xi[j], 1 / p)
        return total

    def excess(self, p):  # C_f in units of y, see subsec:shape-proof
        return (self.y * p + self.competition(self.y * p) - 1) / (self.y * self.reject(self.y))


def first_two_caps(kind, xi1, u1, xi2, u2):
    if kind in ("slack", "binding"):
        u1 = xi1
    one = Fixed(1.1636, [(xi1, u1)])
    A, lam, delta, y1 = one.A, one.lam, one.excess(1), one.y
    s, q1 = u1 * (xi2 - xi1), xi1 * u1
    most = (1 + s) * (xi2 - (1 + xi2) * one.competition(1 / xi2))  # eq:second-cap-test
    u_star = (most - u1) / (1 - q1)
    if kind == "binding":
        u2 = u_star
    q2, xi = xi2 * u2, y1 * xi2
    eta = 1 - xi
    needed = [xi2 - xi1, eta, u2, 1 - q2]
    if kind in ("small", "large"):
        needed.append(xi1 - u1)
    if kind != "binding":
        needed.append(most - u1 - (1 - q1) * u2)
    if kind == "small":
        needed.append(u2 - (xi2 - u1) / (1 + u1 * (xi2 - u1)))  # eq:second-contribution
    F_B = one.reject(1 / xi2) / one.reject(y1)
    needed += [1 - (1 + lam) * delta - A * (F_B - 1),  # eq:second-local
               eta * (u2 / (1 - q2) / y1 + 1 - (1 + lam) * delta - A * lam * eta / 2) - delta]
    if kind == "slack":  # eq:slack-bound
        lam_B, miss, miss_star = one.count(1 / xi2), 1 - q2, 1 - xi2 * u_star
        tau = max(0, A - 1 / (2 * xi))
        needed += [miss_star - 1 / (1 + lam_B),
                   (1 + lam_B) * miss_star - 1 - tau * xi * miss * (miss_star - A * eta)]

    def after(target):
        two = Fixed(target, [(xi1, u1), (xi2, u2)])
        bound = upper(two.A, two.lam) / two.A
        return two, two.y + two.competition(two.y) - 1 - two.y * two.reject(two.y) * bound  # eq:second-uniform

    if q2 >= 1:
        return None, needed
    two, gap = after(1.1636)
    if kind != "binding":
        return min(two.A - 1.4, two.lam - 0.8, two.A - two.lam - 0.6, gap), needed
    needed.append(-gap)
    two, gap = after(1.164)
    y1 = Fixed(1.164, [(xi1, u1)]).y
    return min(q1 - 1 / 5, q2 - 1 / 3, two.lam - 3 / 2, 1 / 2 - (1 / two.lam - 1 / two.A),
               max(y1 * xi2 - 1, gap)), needed


def first_two_triangular(part, high, xi1, u1, xi, b):
    if high:
        u1 = xi1
    one = Fixed(1.1636, [(xi1, u1)])
    A, y1, eta, C = one.A, one.y, 1 - xi, one.excess

    def F(p):
        return one.reject(y1 * p) / one.reject(y1)

    def lam(p):
        return one.count(y1 * p)

    def K(p):
        return (p + A) * F(p) - (1 + lam(p)) * C(p)

    needed = [xi - y1 * xi1, K(1) - A * F(1 / xi)]
    if not high:
        needed.append(xi1 - u1)
    if min(needed) < 0:
        return None, needed
    gamma = A * F(1 / xi) / K(1)  # eq:clip-nontri
    l = 1 / gamma - xi
    t_c = b + gamma * (1 - b * xi)
    e = b**2 / (A + 2 * b / (1 + 2 * b * l))  # eq:outside-price
    m = 1 if part == "end" else min(1, e / (1 - b * xi))
    p0 = max(t_c, (1 - m) / (1 - xi * m))
    t = p0 - 2 * (1 - b) / (7 + 2 * b)
    p1 = p0 + (p0 - t) ** 2 * (1 / p0 - xi)
    if part in ("slope", "cond"):
        kappa = min(b, 1 / 2 - b, 0.4 * eta)
    else:
        kappa = min(m, max(xi, 1 / (2 * t)) / y1**2)

    def omega(p):
        p = max(p, t)
        linear = 1 + kappa * (1 / p - xi)
        return (linear if part in ("slope", "cond") else 1 / linear) / p

    if part == "cond":
        return 1 / omega(t) - b / (1 - e / b), needed

    def omega_eta(p):
        return omega(p) + eta * lam(p)

    def h(p):
        return F(p) * (p * omega(p) + eta * A + A * (omega_eta(t) - omega_eta(max(p, t))))

    s = t - (C(p0) - integrate(F, t, p0)) / F(t)
    a = (p0 - b) / (1 - p0 * xi)
    part_below = integrate(lambda p: h(p) / (p + a), 0, t, 16) - h(p1) * math.log((t + a) / (b + a))
    tail = A * integrate(lambda x: F(1 / x) * omega(1 / x) / x, xi, 1 / t)
    return (omega(t) * C(t) - eta * K(t) + tail + h(p1) * math.log(p0 / t)  # eq:other-bound
            - s * integrate(lambda p: (h(p1) - h(p)) / p**2, t, p1) - max(0, part_below)), needed


# --------------------------------------------------------------------- comparison

def compare(program, name, points, formula, skip=lambda needed: False):
    """formula(point) returns the test and the conditions as printed in the paper."""
    text = "\n".join(" ".join(map(repr, p)) for p in points)
    output = subprocess.run([program, "eval", name], input=text, capture_output=True, text=True, check=True)
    lines = output.stdout.splitlines()
    assert len(lines) == len(points)
    outside, mismatches, admissible, smallest, widest = 0, 0, 0, math.inf, 0
    for p, line in zip(points, lines):
        ends = list(map(float, line.split()))
        enclosures = list(zip(ends[::2], ends[1::2]))
        test, needed = formula(p)
        for n, (lo, hi) in zip(needed, enclosures[1:]):
            if abs(n) > 1e-9:
                mismatches += hi < 0 if n > 0 else lo > 0
        if test is None or skip(needed):
            continue
        lo, hi = enclosures[0]
        outside += not lo - 1e-9 <= test <= hi + 1e-9
        if min(needed) >= 0:
            widest = max(widest, hi - lo)
            admissible += 1
            smallest = min(smallest, test)
    good = outside == 0 and mismatches == 0 and admissible > 0
    print(f"{os.path.basename(program):21} {name:11} {admissible:5} admissible points, smallest test {smallest:.4f}, "
          f"widest enclosure {widest:.0e}: {'agrees' if good else 'MISMATCH'}")
    return good


def between(lo, hi):
    return lo + (hi - lo) * random.random()


def main():
    random.seed(1)
    folder = sys.argv[1]
    good = True

    def program(name):
        return os.path.join(folder, name)

    for name, threshold, unit_b in (("upper", upper, False), ("upper_b1", upper, True),
                                    ("lower", lower, False), ("lower_b1", lower, True)):
        points = [(between(0.02, 1), between(0.02, 1.25 if threshold is upper else 2 / 3), between(0.02, 1),
                   1.0 if unit_b else between(0.02, 1)) for _ in range(20000)]
        good &= compare(program("second_slope"), name, points,
                        lambda p: second_slope(threshold, unit_b, p[0] if threshold is upper else p[0]**2 / 2, *p[1:]),
                        lambda needed: needed[0] < 0)  # c can exceed one there
    for name in ("slack", "binding"):
        points = [(between(0.02, 1), between(0.02, 2 / 3), between(0.02, 1), between(0.02, 1)) for _ in range(20000)]
        good &= compare(program("binding_cap"), name, points,
                        lambda p: binding_cap(name == "slack", p[0]**2 / 2, *p[1:]))
    for name in ("small", "large", "slack", "binding"):
        points = []
        for _ in range(4000):
            if name == "small":
                xi1 = between(0.0818, 0.34)
                points.append((xi1, between(0, min(xi1, 0.25)), between(0.6, 0.8), between(0.4, 0.8)))
            elif name == "large":
                xi1 = between(0.25, 0.34)
                points.append((xi1, between(0.25, xi1), between(0.6, 1.08), between(0.3, 0.8)))
            else:
                points.append((between(0.38, 0.65), 0.0, between(0.8, 1.1), between(0.2, 0.8)))
        good &= compare(program("first_two_caps"), name, points, lambda p: first_two_caps(name, *p))
    for part in ("slope", "chord", "end", "cond"):
        for high in (False, True):
            points = []
            for _ in range(1000):
                xi1 = between(0.38, 0.65) if high else between(0, 0.34)
                b = {"slope": between(0, 0.5), "chord": between(0.5, 0.65), "end": 0.65, "cond": between(0.01, 0.5)}[part]
                points.append((xi1, 0.0 if high else between(0, xi1), between(0.05, 1), b))
            good &= compare(program("first_two_triangular"), part + ("_high" if high else "_low"), points,
                            lambda p: first_two_triangular(part, high, *p))
    print("The programs agree with the displays." if good else "MISMATCH")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
