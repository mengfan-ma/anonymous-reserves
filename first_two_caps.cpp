// Appendix "Bounds after two misses" (label subsec:mean-two-misses in AR.tex).
//
// Cases small, large and slack ("Both caps bind"): at the target y_0 = 1.1636,
// wherever eq:second-cap-test, eq:second-contribution and eq:second-local hold, the
// hypotheses A_2 >= 1.4, lambda_2 >= 0.8 and A_2 - lambda_2 >= 0.6 of lem:uniform
// hold and eq:second-uniform fails.
//   small: 0.0818 <= xi_1 <= 0.34 and u_1 <= min{xi_1, 1/4};
//   large: 1/4 <= u_1 <= xi_1 <= 0.34, where eq:second-contribution says nothing;
//   slack: 0.38 <= xi_1 = u_1 <= 0.65, and eq:slack-bound holds in addition.
// Case binding ("The upper bound on Gamma"): both caps bind, 0.38 <= xi_1 <= 0.65,
// and eq:second-local and eq:second-uniform hold at y_0 = 1.1636. Then q_1 > 1/5 and
// q_2 > 1/3. At y_0 = 1.164, with the same caps and odds, lambda_2(y_2) > 3/2,
// 1/lambda_2(y_2) - 1/A_2(y_2) < 1/2, and y_1 > v_2 or eq:second-uniform fails.
//
// Variables: X[0] = xi_1, X[1] = u_1 (small and large), X[2] = xi_2,
//            X[3] = u_2 (all but binding).
// The bounds on xi_2 and u_2 in main() lose nothing: subsec:shape-proof shows
// y_1 > 7/8, so xi_2 < 1/y_1 < 8/7, and eq:second-cap-test gives
// u_2 <= (1 + s) xi_2/(1 - q_1) < 3.
#include "interval.hpp"

enum Kind { SMALL, LARGE, SLACK, BINDING };

// The integral of 1/((1 + t)(1 + a_1 t)), which is I_{<=1}/a_1 in eq:cf-formula.
static Num pair_integral(const Num& a1, const Num& start, const Num& end) {
  return integral([&](auto t) { return 1 / (1 + t) / (1 + a1 * t); }, start, end, 2);
}

// The three fixed bidders after two misses, for a given target y_0.
struct TwoMisses {
  Num y2, A2, lambda2;
  Num gap;   // left side minus right side of eq:second-uniform
  TwoMisses(const Num& y0, const Num& xi1, const Num& u1, const Num& xi2, const Num& u2) {
    const Num q1 = xi1 * u1, a1 = u1 / (1 - q1), q2 = xi2 * u2, a2 = u2 / (1 - q2);
    y2 = (y0 - u1 - (1 - q1) * u2) / ((1 - q1) * (1 - q2));
    const Num z = 1 / y2;
    A2 = (1 + a1 + a2) * z;
    lambda2 = 1 / (1 + y2) + a1 / (y2 + a1) + a2 / (y2 + a2);
    const Num competition = a1 * pair_integral(a1, xi1, z)
        + a2 * (1 + a1) * integral([&](auto t) { return 1 / (1 + t) / (1 + a1 * t) / (1 + a2 * t); }, xi2, z, 2);
    const Num rejection = 1 / ((1 + z) * (1 + a1 * z) * (1 + a2 * z));
    const Num bound = 1 / (A2 + 4.5 * lambda2 * A2 / (A2 + fraction(18, 10) * lambda2) + fraction(17, 10));
    gap = y2 + competition - 1 - y2 * rejection * bound;
  }
};

static void evaluate(Kind kind, const Num* X, Claim& claim) {
  const Num y0 = fraction(11636, 10000);
  const Num xi1 = X[0], u1 = kind == SMALL || kind == LARGE ? X[1] : xi1, xi2 = X[2];

  // The first miss.
  const Num q1 = xi1 * u1, a1 = u1 / (1 - q1), y1 = (y0 - u1) / (1 - q1), z1 = 1 / y1;
  const Num A = (1 + a1) * z1, lambda = 1 / (1 + y1) + u1 / y0;
  const Num rejection = 1 / ((1 + z1) * (1 + a1 * z1));                     // F_{<=1}(y_1)
  const Num Delta = (y1 + a1 * pair_integral(a1, xi1, z1) - 1) * z1 / rejection;
  const Num xi = y1 * xi2, eta = 1 - xi;
  const Num F_B = 1 / ((1 + xi2) * (1 + a1 * xi2)) / rejection;             // F(B) in units of y_1

  // The contribution u_2 at which the second cap binds, from eq:second-cap-test.
  const Num s = u1 * (xi2 - xi1);
  const Num u_star = ((1 + s) * (xi2 - (1 + xi2) * a1 * pair_integral(a1, xi1, xi2)) - u1) / (1 - q1);
  const Num u2 = kind == BINDING ? u_star : X[3], q2 = xi2 * u2;

  claim.require(xi2 - xi1);
  claim.require(eta);
  claim.require(u2);
  claim.require(1 - q2);
  if (kind == SMALL || kind == LARGE) claim.require(xi1 - u1);
  if (kind != BINDING) claim.require(u_star - u2);                          // eq:second-cap-test
  if (kind == SMALL) claim.require(u2 - (xi2 - u1) / (1 + u1 * (xi2 - u1)));  // eq:second-contribution
  const Num rest = 1 - (1 + lambda) * Delta;
  claim.require(rest - A * (F_B - 1));                                      // eq:second-local
  claim.require(eta * (u2 / (1 - q2) * z1 + rest - 0.5 * A * lambda * eta) - Delta);
  if (kind == SLACK) {                                                      // eq:slack-bound
    const Num miss = 1 - q2, miss_star = 1 - xi2 * u_star;
    const Num lambda_B = xi2 / (1 + xi2) + a1 * xi2 / (1 + a1 * xi2);
    const Num tau = maximum(0, A - 0.5 / xi);
    claim.require(miss_star * (1 + lambda_B) - 1);
    claim.require(miss_star * (1 + lambda_B) - 1 - tau * xi * miss * (miss_star - A * eta));
  }

  const TwoMisses now(y0, xi1, u1, xi2, u2);
  if (kind != BINDING) {
    claim.test = minimum(minimum(now.A2 - fraction(14, 10), now.lambda2 - fraction(8, 10)),
                         minimum(now.A2 - now.lambda2 - fraction(6, 10), now.gap));
    return;
  }
  claim.require(-now.gap);                                                  // eq:second-uniform
  const Num higher = fraction(1164, 1000);
  const TwoMisses then(higher, xi1, u1, xi2, u2);
  const Num bounds = minimum(minimum(q1 - fraction(1, 5), q2 - fraction(1, 3)),
                             minimum(then.lambda2 - 1.5, 0.5 - 1 / then.lambda2 + 1 / then.A2));
  claim.test = minimum(bounds, maximum((higher - u1) / (1 - q1) * xi2 - 1, then.gap));
}

int main(int argc, char** argv) {
  using namespace std::placeholders;
  // The decimals are not exact in binary, so round outward.
  const double x08 = down(0.0818), x34 = up(0.34), x38 = down(0.38), x65 = up(0.65);
  return run({
      {"small", {x08, 0, down(0.6), 0}, {x34, 0.25, 1.15, 3}, std::bind(evaluate, SMALL, _1, _2)},
      {"large", {0.25, 0.25, 0.25, 0}, {x34, x34, 1.15, 3}, std::bind(evaluate, LARGE, _1, _2)},
      {"slack", {x38, 0, x38, 0}, {x65, 0, 1.15, 3}, std::bind(evaluate, SLACK, _1, _2)},
      {"binding", {x38, 0, x38, 0}, {x65, 0, 1.15, 0}, std::bind(evaluate, BINDING, _1, _2)},
  }, argc, argv);
}
