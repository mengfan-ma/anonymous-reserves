// Appendix "Binding and the miss probability" (label app:binding in AR.tex).
//
// Verifies eq:propagate-test, with (1 + rho z/2)^2 in place of 1 + rho z, wherever
// eq:ind-tests holds and either
//   slack:   the cap is slack, so that eq:miss-range and eq:slack-test hold, or
//   binding: 1 - q >= min{w, 1/2}.
//
// Variables: X[0] = sqrt(2 rho), X[1] = w, X[2] = x, X[3] = z.
// Since w can be zero, 1 - q and its bounds are divided by w.
#include "interval.hpp"

static void evaluate(bool slack, const Num* X, Claim& claim) {
  const Num rho = 0.5 * square(X[0]), w = X[1], x = X[2], z = X[3];
  const Num a = rho * w;             // 1/A
  const Num L = a * x;               // lambda eta
  const Num eta = w * L, xi = 1 - eta;
  const Num s = w * x;               // A eta
  const Num lower = 1 / (fraction(12, 10) + X[0] + 0.5 * rho + fraction(16, 10) * a);
  const Num upper = 1 / (1 + 4.5 * rho / (1 + fraction(18, 10) * rho) + fraction(17, 10) * a);
  const Num x_star = 1 - (rho + a) * lower;
  const Num inv_y = 1 + a * z, y = 1 / inv_y;
  const Num sum = z + s;             // u = z/sum and 1 - u = s/sum
  const Num miss = x * inv_y / sum;  // (1 - q)/w

  // The upper bound on u_* at the lower threshold, and (1 - bound)/w.
  const Num linear = L + (1 - rho) * eta;
  const Num den = 1 + L + 0.5 * square(L);
  const Num u_max = (1 - a * lower - (1 - rho) * s * (1 + 0.5 * linear)) / den;
  const Num v_max = (rho * lower + x + 0.5 * rho * x * L + 0.5 * (1 - rho) * x * linear) / den;

  claim.require(0.5 - w * (1 - rho));
  claim.require(x_star - x * (1 + 0.5 * L));              // eq:ind-tests, first condition
  claim.require(x * u_max - z * v_max);                   // u <= u_max
  claim.require(z * y + s * (x_star - 0.5 * x) - lower);  // eq:ind-tests, last condition

  if (slack) {
    // The lower bound on u_* at the upper threshold, and (1 - bound)/w.
    const Num h = 1 - 0.5 * L, tail = h + 0.5 * eta / xi;
    const Num u_min = (1 - a * upper) * square(h) - (1 - rho) * s * tail;
    const Num v_min = rho * x * (1 - 0.25 * L) + rho * upper * square(h) + (1 - rho) * x * tail;
    // The range of miss_* = (1 - u_*/B)/w from eq:miss-range and eq:slack-test.
    const Num lambda_B = w + xi / (1 - (1 - rho) * eta);  // w(1 + bound on lambda(B))
    const Num from = maximum(v_max + L * u_max, 1 / lambda_B);
    const Num to = minimum(miss, v_min + L * u_min);
    claim.require(to - from);
    // eq:slack-test, times rho, is affine in miss_*, so it must hold at an end.
    auto holds = [&](const Num& m) {
      return rho * (lambda_B * m - 1) - w * (xi - 0.5 * rho) * miss * (m - x);
    };
    claim.require(maximum(holds(from), holds(to)));
  } else {
    claim.require(maximum(x * inv_y - sum, 2 * s * inv_y - sum));   // 1 - q >= min{w, 1/2}
  }

  const Num rz = rho * z;
  const Num f = 1 + (1 + (2 - rho) * w) * rz / 3 + square(rz) / 18;
  const Num loss = (rz + x * inv_y * (z + s * (1 + L / 3) * f) / (z + s * (1 + a * z / 3))) / (2 * f);
  const Num r_lambda = inv_y / (1 + (1 - rho) * a * z) + w * z / sum;
  const Num x_r = x * inv_y + rz;    // x r_A
  const Num x_H = x_r + x * (4.5 * rho * r_lambda / (1 + fraction(18, 10) * rho * r_lambda * x / x_r)
                             + fraction(17, 10) * a);     // x H(r_A, r_lambda)
  claim.test = lower * inv_y - z * (1 - loss) - s * x / (sum * x_H * square(1 + 0.5 * rz));
}

int main(int argc, char** argv) {
  using namespace std::placeholders;
  const double two_thirds = up(2.0 / 3);
  return run({
      {"slack", {0, 0, 0, 0}, {1, two_thirds, 1, 1}, std::bind(evaluate, true, _1, _2)},
      {"binding", {0, 0, 0, 0}, {1, two_thirds, 1, 1}, std::bind(evaluate, false, _1, _2)},
  }, argc, argv);
}
