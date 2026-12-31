// Interval arithmetic with outward rounding, functions on a box with their first
// derivatives, integrals with error bounds, and the subdivision search used by the
// programs in this folder.
//
// Rounding: every operation is done in IEEE double precision with rounding to
// nearest, so its relative error is at most 2^-53. Each endpoint is then moved
// outward by a relative 2^-52 and an absolute 1e-300.
#pragma once
#ifdef __FAST_MATH__
#error "Compile without -ffast-math: it breaks the rounding argument."
#endif
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <future>
#include <limits>
#include <vector>

const double INF = std::numeric_limits<double>::infinity();

// ---------------------------------------------------------------- intervals

inline double down(double a) {
  double r = a - std::fabs(a) * std::ldexp(1.0, -52) - 1e-300;
  return std::isnan(r) ? -INF : r;
}
inline double up(double a) {
  double r = a + std::fabs(a) * std::ldexp(1.0, -52) + 1e-300;
  return std::isnan(r) ? INF : r;
}

struct Interval {
  double lo, hi;
  Interval(double a = 0) : lo(a), hi(a) {}
  Interval(double a, double b) : lo(a), hi(b) {}
};

// Encloses the four products or quotients of endpoints.
inline Interval enclose(double p, double q, double r, double s) {
  if (std::isnan(p) || std::isnan(q) || std::isnan(r) || std::isnan(s))
    return Interval(-INF, INF);
  return Interval(down(std::min({p, q, r, s})), up(std::max({p, q, r, s})));
}
inline Interval operator+(Interval a, Interval b) { return Interval(down(a.lo + b.lo), up(a.hi + b.hi)); }
inline Interval operator-(Interval a, Interval b) { return Interval(down(a.lo - b.hi), up(a.hi - b.lo)); }
inline Interval operator-(Interval a) { return Interval(-a.hi, -a.lo); }
inline Interval operator*(Interval a, Interval b) {
  return enclose(a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi);
}
inline Interval operator/(Interval a, Interval b) {
  if (b.lo <= 0 && b.hi >= 0) return Interval(-INF, INF);
  return enclose(a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi);
}
inline Interval square(Interval a) {
  double l = std::fabs(a.lo), h = std::fabs(a.hi);
  double least = (a.lo <= 0 && a.hi >= 0) ? 0 : std::min(l, h), most = std::max(l, h);
  return Interval(std::max(0.0, down(least * least)), up(most * most));
}
inline Interval hull(Interval a, Interval b) { return Interval(std::min(a.lo, b.lo), std::max(a.hi, b.hi)); }
// The fraction p/q, for decimals such as 1.7 = 17/10 that are not exact in binary.
inline Interval fraction(double p, double q) { return Interval(p) / Interval(q); }

// ----------------------------------------------------------- functions on a box

// The half-widths of the current box, set by the search below.
inline thread_local double radius[4] = {0, 0, 0, 0};

// Encloses a function of the four variables on the current box: its range v, its
// value c at the centre of the box, and its partial derivatives d on the box.
struct Num {
  Interval v, c, d[4];
  Num(double a = 0) : v(a), c(a) {}
  Num(Interval a) : v(a), c(a) {}
};
// Intersects the range with the bound from the mean value theorem.
inline Num tighten(Num r) {
  double lo = r.c.lo, hi = r.c.hi;
  for (int i = 0; i < 4; i++) {
    if (radius[i] == 0) continue;
    double change = up(std::max(std::fabs(r.d[i].lo), std::fabs(r.d[i].hi)) * radius[i]);
    lo = down(lo - change);
    hi = up(hi + change);
  }
  r.v = Interval(std::max(r.v.lo, lo), std::min(r.v.hi, hi));
  return r;
}
// A quantity of which only the range is known.
inline Num range_only(double lo, double hi) {
  Num r(Interval(lo, hi));
  for (Interval& d : r.d) d = Interval(-INF, INF);
  return r;
}
inline Num operator+(const Num& a, const Num& b) {
  Num r(a.v + b.v);
  r.c = a.c + b.c;
  for (int i = 0; i < 4; i++) r.d[i] = a.d[i] + b.d[i];
  return tighten(r);
}
inline Num operator-(const Num& a, const Num& b) {
  Num r(a.v - b.v);
  r.c = a.c - b.c;
  for (int i = 0; i < 4; i++) r.d[i] = a.d[i] - b.d[i];
  return tighten(r);
}
inline Num operator-(const Num& a) {
  Num r(-a.v);
  r.c = -a.c;
  for (int i = 0; i < 4; i++) r.d[i] = -a.d[i];
  return r;
}
inline Num operator*(const Num& a, const Num& b) {
  Num r(a.v * b.v);
  r.c = a.c * b.c;
  for (int i = 0; i < 4; i++) r.d[i] = a.d[i] * b.v + a.v * b.d[i];
  return tighten(r);
}
inline Num operator/(const Num& a, const Num& b) {
  Num r(a.v / b.v);
  r.c = a.c / b.c;
  for (int i = 0; i < 4; i++) r.d[i] = (a.d[i] - r.v * b.d[i]) / b.v;
  return tighten(r);
}
inline Num square(const Num& a) {
  Num r(square(a.v));
  r.c = square(a.c);
  for (int i = 0; i < 4; i++) r.d[i] = Interval(2) * a.v * a.d[i];
  return tighten(r);
}
// Where the smaller (larger) argument changes inside the box, the derivatives
// are enclosed by the hull of both, which is enough for the mean value bound.
inline Num minimum(const Num& a, const Num& b) {
  if (a.v.hi < b.v.lo) return a;
  if (b.v.hi < a.v.lo) return b;
  Num r(Interval(std::min(a.v.lo, b.v.lo), std::min(a.v.hi, b.v.hi)));
  r.c = Interval(std::min(a.c.lo, b.c.lo), std::min(a.c.hi, b.c.hi));
  for (int i = 0; i < 4; i++) r.d[i] = hull(a.d[i], b.d[i]);
  return tighten(r);
}
inline Num maximum(const Num& a, const Num& b) { return -minimum(-a, -b); }

// ---------------------------------------------------------------- integrals

// Encloses the Taylor coefficients of a function of the integration variable, for
// every expansion point in one interval and every point of the current box.
const int ORDER = 6;
struct Series {
  Interval c[ORDER + 1];
  Series(double a = 0) { c[0] = a; }
  Series(Interval a) { c[0] = a; }
  Series(const Num& a) { c[0] = a.v; }
};
inline Series operator+(Series a, const Series& b) {
  for (int k = 0; k <= ORDER; k++) a.c[k] = a.c[k] + b.c[k];
  return a;
}
inline Series operator-(Series a, const Series& b) {
  for (int k = 0; k <= ORDER; k++) a.c[k] = a.c[k] - b.c[k];
  return a;
}
inline Series operator*(const Series& a, const Series& b) {
  Series r;
  for (int k = 0; k <= ORDER; k++)
    for (int j = 0; j <= k; j++) r.c[k] = r.c[k] + a.c[j] * b.c[k - j];
  return r;
}
inline Series operator/(const Series& a, const Series& b) {
  Series r;
  for (int k = 0; k <= ORDER; k++) {
    Interval rest = a.c[k];
    for (int j = 1; j <= k; j++) rest = rest - b.c[j] * r.c[k - j];
    r.c[k] = rest / b.c[0];
  }
  return r;
}

// The integral of f from start to end: the three-point Gauss rule on equal panels,
// plus an enclosure of its error, which on a panel of width h is
// h^7 f^(6)(z) / (2800 * 6!) for some z in the panel. At each point of the box the
// error is a number in one interval. The mean value theorem is applied with this
// number held fixed, so the interval enters the range and the value at the centre,
// but not the derivatives.
template <class F>
Num integral(const F& f, const Num& start, const Num& end, int panels) {
  // The nodes are the midpoint and the midpoint +- offset * h, offset = sqrt(3/5)/2.
  static const Interval offset(0.5 * down(std::sqrt(down(0.6))), 0.5 * up(std::sqrt(up(0.6))));
  const Num h = (end - start) / panels, side = offset * h;
  Num sum;
  Interval error;
  for (int k = 0; k < panels; k++) {
    const Num left = start + k * h, middle = left + 0.5 * h;
    sum = sum + fraction(4, 9) * f(middle) + fraction(5, 18) * (f(middle - side) + f(middle + side));
    Series t(hull(left.v, (left + h).v));
    t.c[1] = 1;
    error = error + f(t).c[ORDER];
  }
  return sum * h + Num(error * h.v * square(h.v * square(h.v)) / 2800);
}

// ------------------------------------------------------------------- search

// A claim of the form: test > 0 wherever every required quantity is >= 0.
class Claim {
 public:
  Num test;
  std::vector<Num> needed;
  void require(const Num& quantity) { needed.push_back(quantity); }

  // The smaller (larger) of two quantities. If the box does not decide which one it
  // is, the search tries both, each with the condition under which it is right. This
  // is sharper than minimum and maximum, which mix the derivatives of the two.
  Num smaller(const Num& a, const Num& b) {
    if (a.v.hi < b.v.lo) return a;
    if (b.v.hi < a.v.lo) return b;
    if (used == choices.size()) choices.push_back(false);
    bool second = choices[used++];
    require(second ? a - b : b - a);
    return second ? b : a;
  }
  Num larger(const Num& a, const Num& b) { return -smaller(-a, -b); }

  // Whether some required quantity is negative on the whole box.
  bool excluded() const {
    for (const Num& quantity : needed)
      if (quantity.v.hi < 0) return true;
    return false;
  }
  // Prepares the next combination of choices. Returns false after the last one.
  bool next() {
    while (!choices.empty() && choices.back()) choices.pop_back();
    if (choices.empty()) return false;
    choices.back() = true;
    used = 0;
    needed.clear();
    return true;
  }

 private:
  std::vector<bool> choices;
  size_t used = 0;
};

struct Case {
  const char* name;
  double lo[4], hi[4];
  std::function<void(const Num*, Claim&)> evaluate;
};

// Splits the domain until, on every box, test > margin or some required
// quantity is negative. Stops at the first box that stays undecided.
inline bool verify(const Case& c, double margin) {
  struct Box { double lo[4], hi[4]; int depth; };
  Box all;
  for (int i = 0; i < 4; i++) { all.lo[i] = c.lo[i]; all.hi[i] = c.hi[i]; }
  all.depth = 0;
  std::vector<Box> stack(1, all);
  long boxes = 0;
  while (!stack.empty()) {
    Box b = stack.back();
    stack.pop_back();
    boxes++;
    Num X[4];
    for (int i = 0; i < 4; i++) {
      double m = 0.5 * (b.lo[i] + b.hi[i]);
      radius[i] = b.lo[i] < b.hi[i] ? up(std::max(b.hi[i] - m, m - b.lo[i])) : 0;
      X[i].v = Interval(b.lo[i], b.hi[i]);
      X[i].c = Interval(m);
      X[i].d[i] = Interval(1);
    }
    Claim claim;
    bool decided;
    do {
      c.evaluate(X, claim);
      decided = claim.excluded() || claim.test.v.lo > margin;
    } while (decided && claim.next());
    if (decided) continue;
    if (b.depth == 100) {
      std::printf("%-10s NOT VERIFIED (undecided near %.6f %.6f %.6f %.6f)\n",
                  c.name, b.lo[0], b.lo[1], b.lo[2], b.lo[3]);
      return false;
    }
    // Split the variable in which the test varies most.
    int split = 0;
    double most = -1;
    for (int i = 0; i < 4; i++) {
      double slope = std::max(std::fabs(claim.test.d[i].lo), std::fabs(claim.test.d[i].hi));
      double variation = std::min(20.0, std::max(0.1, slope)) * radius[i];
      if (variation > most) { most = variation; split = i; }
    }
    double m = 0.5 * (b.lo[split] + b.hi[split]);
    b.depth++;
    Box left = b, right = b;
    left.hi[split] = m;
    right.lo[split] = m;
    stack.push_back(left);
    stack.push_back(right);
  }
  std::printf("%-10s VERIFIED (%ld boxes)\n", c.name, boxes);
  return true;
}

// PROGRAM [MARGIN] [CASE ...]  verifies test > MARGIN (0 by default) in the named
//                              cases (all by default), each in its own thread.
// PROGRAM eval CASE            reads four numbers per line and prints enclosures of
//                              the test and of the required quantities at that point
//                              (used by compare_with_paper.py).
inline int run(const std::vector<Case>& cases, int argc, char** argv) {
  if (argc == 3 && !std::strcmp(argv[1], "eval")) {
    for (const Case& c : cases) {
      if (std::strcmp(argv[2], c.name)) continue;
      double p[4];
      while (std::scanf("%lf %lf %lf %lf", p, p + 1, p + 2, p + 3) == 4) {
        Num X[4] = {p[0], p[1], p[2], p[3]};
        Claim claim;
        c.evaluate(X, claim);
        std::printf("%.17g %.17g", claim.test.v.lo, claim.test.v.hi);
        for (const Num& quantity : claim.needed) std::printf(" %.17g %.17g", quantity.v.lo, quantity.v.hi);
        std::printf("\n");
      }
      return 0;
    }
    return 2;
  }
  double margin = 0;
  int names = 1;
  if (argc > 1) {
    char* end;
    double number = std::strtod(argv[1], &end);
    if (!*end) { margin = number; names = 2; }
  }
  std::vector<std::future<bool>> results;
  for (const Case& c : cases) {
    bool wanted = names >= argc;
    for (int i = names; i < argc; i++) wanted = wanted || !std::strcmp(argv[i], c.name);
    if (wanted) results.push_back(std::async(std::launch::async, verify, std::cref(c), margin));
  }
  bool all = !results.empty();
  for (std::future<bool>& result : results) all = result.get() && all;
  return all ? 0 : 1;
}
