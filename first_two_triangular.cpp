// Appendix "Proof of triangularity" (label subsec:shape-proof in AR.tex).
//
// For the bidders fixed after the first miss, with the target y_0 = 1.1636, verifies
// that the right side of eq:other-bound (c = gamma, theta = eta) is positive wherever
// y_1 xi_1 <= xi <= 1, 0 <= b <= 0.65 and gamma <= 1, on both ranges of eq:first-ranges:
//   low:  0 <= u_1 <= xi_1 <= 0.34;        high: 0.38 <= xi_1 = u_1 <= 0.65.
// Each range has three cases:
//   slope: b <= 1/2 with the slope weight;  chord: b >= 1/2 with the chord weight;
//   end:   b = 0.65 with m_b = 1 and p_0 = t_c.
// The cases cond verify b/(1 - e_b/b) < 1/omega(t) for b <= 1/2. The other half of
// that condition, 1/omega(t) <= t, holds since kappa >= 0 and t <= B = 1/xi.
//
// Variables: X[0] = xi_1, X[1] = u_1 (low range), X[2] = xi, X[3] = b.
// Prices are in units of y_1. The integrals over p > t use x = 1/p, so that
// dp/p^2 = -dx, and F(x), lambda(x) and h(x) below are the values at the price 1/x.
#include "interval.hpp"

enum Weight { SLOPE, CHORD, END };

static void evaluate(bool high, Weight weight, bool condition, const Num* X, Claim& claim) {
  const Num y0 = fraction(11636, 10000);
  const Num xi1 = X[0], u1 = high ? xi1 : X[1], xi = X[2], b = X[3], eta = 1 - xi;
  const Num q1 = xi1 * u1, a1 = u1 / (1 - q1), y1 = (y0 - u1) / (1 - q1);
  const Num a = 1 / y1, c = a1 / y1, A = a + c;     // the odds of bidders 0 and 1

  auto F = [&](auto x) { return (1 + a) * (1 + c) / (1 + a * x) / (1 + c * x); };
  auto lambda = [&](auto x) { return 2 - 1 / (1 + a * x) - 1 / (1 + c * x); };
  // C_f(p), given p and x = 1/p: the definition in subsec:shape-proof with
  // eq:cf-formula, where the integration variable is measured in units of 1/y_1.
  auto excess = [&](const Num& p, const Num& x) {
    const Num both = integral([&](auto t) { return 1 / (1 + a * t) / (1 + c * t); }, y1 * xi1, x, 2);
    return (1 + a) * (1 + c) * (p - a + a * c * both);
  };

  const Num K_1 = 1 + A - (1 + lambda(Num(1))) * excess(1, 1);
  claim.require(xi - y1 * xi1);
  claim.require(K_1 - A * F(xi));                   // gamma <= 1
  if (!high) claim.require(xi1 - u1);

  // The prices p_0, t and p_1, from eq:outside-price and subsec:shape-proof.
  const Num gamma = A * F(xi) / K_1, l = 1 / gamma - xi;
  const Num t_c = b + gamma * (1 - b * xi);
  const Num ratio = b / (A + 2 * b / (1 + 2 * b * l));                    // e_b/b
  const Num m = weight == END ? Num(1) : claim.smaller(1, b * ratio / (1 - b * xi));
  const Num p0 = weight == END ? t_c : claim.larger(t_c, (1 - m) / (1 - xi * m));
  const Num t = p0 - 2 * (1 - b) / (7 + 2 * b), z = 1 / t;
  const Num p1 = p0 + square(p0 - t) * (1 / p0 - xi);

  // The weight: W(x) = p omega(p) at the price p = 1/x >= t.
  const Num kappa = weight == SLOPE
      ? claim.smaller(b, claim.smaller(0.5 - b, fraction(4, 10) * eta))
      : claim.smaller(m, square(a) * claim.larger(xi, 0.5 * z));
  auto W = [&](auto x) {
    const auto linear = 1 + kappa * (x - xi);
    return weight == SLOPE ? linear : 1 / linear;
  };
  const Num omega_t = z * W(z);
  if (condition) {
    claim.test = 1 / omega_t - b / (1 - ratio);
    return;
  }

  if (claim.excluded()) return;                     // saves the integrals below

  const Num C_t = excess(t, z), F_t = F(z), K_t = (t + A) * F_t - (1 + lambda(z)) * C_t;
  const Num constant = eta * A + A * (omega_t + eta * lambda(z));
  auto h = [&](auto x) { return F(x) * (W(x) + constant - A * (x * W(x) + eta * lambda(x))); };
  const Num h_1 = h(1 / p1);

  const Num tail = integral([&](auto x) { return F(x) * W(x); }, xi, z, 3);
  // C_f(p_0) - int_t^{p_0} F dp = C_f(t) + A int_t^{p_0} F dp/p, since C_f' = (1 + A/p) F.
  const Num s = t - (C_t + A * integral([&](auto p) { return F(1 / p) / p; }, t, p0, 1)) / F_t;
  const Num middle = integral([&](auto x) { return h_1 - h(x); }, 1 / p1, z, 1);
  const Num log_ratio = integral([&](auto p) { return 1 / p; }, t, p0, 1);

  // The positive part in eq:other-bound. With g = 1/underline{a}(p_0), the factor
  // 1/(p + underline{a}(p_0)) equals g/(1 + g p). Below t the function h is
  // F(p)(p omega(t) + eta A), and F(p) = (1 + a)(1 + c) p/(p + a) p/(p + c). On the last
  // piece [0, end] the factor p/(p + c) lies between 0 and end/(end + c).
  const Num g = (1 - p0 * xi) / (p0 - b);
  auto below = [&](auto p) { return (p * omega_t + eta * A) * (p / (p + a)) / (1 + g * p); };
  Num sum, end = t;
  for (int k = 0; k < 3; k++) {
    sum = sum + integral([&](auto p) { return below(p) * (p / (p + c)); }, 0.5 * end, end, 1);
    end = 0.5 * end;
  }
  sum = sum + Interval(0, 1) * (end / (end + c)) * integral(below, 0, end, 1);
  const Num part = g * ((1 + a) * (1 + c) * sum - h_1 * integral([&](auto p) { return 1 / (1 + g * p); }, b, t, 1));

  const Num others = omega_t * C_t - eta * K_t + A * tail + h_1 * log_ratio - s * middle;
  claim.test = minimum(others, others - part);
}

int main(int argc, char** argv) {
  using namespace std::placeholders;
  // The decimals 0.34, 0.38 and 0.65 are not exact in binary, so round outward.
  const double x34 = up(0.34), x38 = down(0.38), x65 = up(0.65), b65 = down(0.65);
  auto f = [](bool high, Weight weight, bool condition) {
    return std::bind(evaluate, high, weight, condition, _1, _2);
  };
  return run({
      {"slope_low", {0, 0, 0, 0}, {x34, x34, 1, 0.5}, f(false, SLOPE, false)},
      {"chord_low", {0, 0, 0, 0.5}, {x34, x34, 1, x65}, f(false, CHORD, false)},
      {"end_low", {0, 0, 0, b65}, {x34, x34, 1, x65}, f(false, END, false)},
      {"cond_low", {0, 0, 0, 0}, {x34, x34, 1, 0.5}, f(false, SLOPE, true)},
      {"slope_high", {x38, 0, 0, 0}, {x65, 0, 1, 0.5}, f(true, SLOPE, false)},
      {"chord_high", {x38, 0, 0, 0.5}, {x65, 0, 1, x65}, f(true, CHORD, false)},
      {"end_high", {x38, 0, 0, b65}, {x65, 0, 1, x65}, f(true, END, false)},
      {"cond_high", {x38, 0, 0, 0}, {x65, 0, 1, 0.5}, f(true, SLOPE, true)},
  }, argc, argv);
}
