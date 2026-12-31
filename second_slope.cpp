// Appendix "Triangularity of the top bidder" (label app:second-slope in AR.tex).
//
// Verifies that the right side of eq:second-slope-test is positive for both
// thresholds, wherever (rho, w) satisfies the bounds stated there,
// x(1 + lambda eta/2) <= x_* and 0 <= b <= b_+. This includes b = 0, the case of
// an unattained cap. The cases with b = 1 and m_1 = 1 are verified separately.
//
// Variables: X[0] = rho (upper threshold) or sqrt(2 rho) (lower threshold),
//            X[1] = w, X[2] = x, X[3] = b.
// Since 1/A = rho w can be zero, the formulas use A(1-c), A l and A(p_0-1),
// which stay bounded, instead of c, l and p_0.
#include "interval.hpp"

// Given t_c and the second entry of the maximum that defines p_0, computes
//   v = A(p_0 - 1)  and  P = A m_b (1 - p_0 xi).
// Here v_c and P_c are their values at p_0 = t_c. With N = e_b A eta and
// D = 1 - b xi - xi e_b, the second entry has values -N/D and N/D if D > 0. If
// m_b = 1, then D <= 0 or N/D >= A, and the first entry is the larger one.
static void first_price(const Num& v_c, const Num& P_c, const Num& N, const Num& D, Num& v, Num& P) {
  if (D.v.hi <= 0) { v = v_c; P = P_c; return; }
  if (D.v.lo > 0) { Num r = N / D; v = maximum(v_c, -r); P = minimum(P_c, r); return; }
  // D changes sign on the box. Where D > 0, the quotient N/D is at least q.
  double q = std::max(0.0, down(std::max(0.0, N.v.lo) / D.v.hi));
  v = v_c.v.lo > -q ? v_c : range_only(v_c.v.lo, std::max(v_c.v.hi, -q));
  P = P_c.v.hi < q ? P_c : range_only(std::min(P_c.v.lo, q), P_c.v.hi);
}

static void evaluate(bool upper, bool unit_b, const Num* X, Claim& claim) {
  const Num rho = upper ? X[0] : 0.5 * square(X[0]), w = X[1], x = X[2], b = X[3];
  const Num a = rho * w;             // 1/A
  const Num L = a * x;               // lambda eta
  const Num eta = w * L, xi = 1 - eta;
  const Num s = w * x;               // A eta
  const Num delta = upper            // delta_*
      ? 1 / (1 + 4.5 * rho / (1 + fraction(18, 10) * rho) + fraction(17, 10) * a)
      : 1 / (fraction(12, 10) + X[0] + 0.5 * rho + fraction(16, 10) * a);
  const Num x_star = 1 - (rho + a) * delta;

  const Num k = (x_star - x * (1 + 0.5 * L)) / (1 + a * x_star);   // A(1 - c)
  const Num c = 1 - a * k;
  const Num g = k + c * s;                                         // A(1 - c xi)
  const Num l = g / c;                                             // A l
  const Num e = a * square(b) / (1 + 2 * a * b / (1 + 2 * a * b * l));   // e_b

  Num v, P;
  if (unit_b) {                      // b = 1 and m_1 = 1, so p_0 = t_c = 1 + c eta
    v = c * s;
    P = g * eta;
  } else {
    first_price(b * g - k, g * minimum(1 - b * xi, e), e * s, 1 - b * xi - xi * e, v, P);
  }
  const Num t = 1 + a * v;           // p_0

  claim.test = delta + v - square(v) / (2 * minimum(1, t))
             - s * (t * (x_star - 0.5 * x) + (1 + a * x_star) * P)
             - l * square(b) * w / (1 + 2 * w);

  claim.require(x_star - x * (1 + 0.5 * L));
  claim.require(1 - a * delta + l - s - b * (1 + (1 - a + square(a) * delta) * l));   // b <= b_+
  if (upper) {
    claim.require(fraction(5, 7) - a);
    claim.require(1 - rho - fraction(6, 10) * a);
    claim.require(1 - w * (1 - rho));
  } else {
    claim.require(0.5 - w * (1 - rho));
  }
}

int main(int argc, char** argv) {
  using namespace std::placeholders;
  const double two_thirds = up(2.0 / 3);
  return run({
      {"upper", {0, 0, 0, 0}, {1, 1.25, 1, 1}, std::bind(evaluate, true, false, _1, _2)},
      {"upper_b1", {0, 0, 0, 1}, {1, 1.25, 1, 1}, std::bind(evaluate, true, true, _1, _2)},
      {"lower", {0, 0, 0, 0}, {1, two_thirds, 1, 1}, std::bind(evaluate, false, false, _1, _2)},
      {"lower_b1", {0, 0, 0, 1}, {1, two_thirds, 1, 1}, std::bind(evaluate, false, true, _1, _2)},
  }, argc, argv);
}
