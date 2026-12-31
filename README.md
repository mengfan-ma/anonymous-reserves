# Computer-verified steps of the proofs

Some steps of the proofs in our paper on anonymous reserves are explicit inequalities in
at most four variables, which the paper states as "verified by computer". The programs in
this repository prove all of them, and also the numerical bounds in Example 3.3 and
Appendix B.1. A program prints `VERIFIED` only after a proof in exact or
outward-rounded arithmetic, never after sampling.

The programs match the version of the paper of December 31, 2026. All section and
equation numbers below are from that version.

| Program | Place in the paper | What it verifies |
|---|---|---|
| `six_bidders.py` | Example 3.3 | The market with six bidders has $\mathsf{OPT}_4(\boldsymbol q)\gt2.1636$. |
| `high_monopoly.py` | Appendix B.1 | $R_0e^T\le1.307,\ 1.20,\ 1.16$ for $\alpha=0.70,\ 0.85,\ 0.96$, and the three statements that follow. |
| `polynomials.py` | Appendices D.1.3, D.2.1, D.2.2 (the case $\xi_2=2u_1$) and D.3.2 | The inequalities that become polynomial after clearing denominators. |
| `second_slope.cpp` | Appendix D.1.2 | The right side of (D.8) is positive for both thresholds. |
| `first_two_caps.cpp` | Appendix D.2.2 | Both caps bind, and the four bounds and the final alternative in "The upper bound on $\Gamma$". |
| `first_two_triangular.cpp` | Appendix D.2.3 | The condition on $\omega(t)$, and the right side of (C.6) is positive. |
| `binding_cap.cpp` | Appendix D.3.3 | (D.6), with $(1+\rho z/2)^2$ in place of $1+\rho z$, holds if the cap is slack, and also if the miss probability is at least $\min\lbrace w,1/2\rbrace$. |

`interval.hpp` contains the interval arithmetic, the integrals and the search that the
C++ programs use. `compare_with_paper.py` confirms that these programs use the paper's
formulas.

## How to run

```sh
./run_all.sh
```

This compiles and runs everything, in about half a minute on a laptop with eight cores.
It needs a C++17 compiler and Python 3.9 or later, and no other packages. It was tested
with Apple clang 15 and with Python 3.9 and 3.14, on macOS. To run one C++ program by
hand:

```sh
c++ -O2 -std=c++17 -ffp-contract=off -pthread first_two_caps.cpp -o first_two_caps
./first_two_caps               # all cases
./first_two_caps small large   # some cases
./first_two_caps 0.0005 small  # verifies that the test exceeds 0.0005, not only 0
```

## How it works

**Exact arithmetic.** The three Python proofs use rational numbers only.
`polynomials.py` contains each inequality as it is printed in the paper. It clears the
denominators itself and shows that every resulting factor has a constant sign, because
its Bernstein coefficients on the domain do.

**Interval arithmetic.** Each C++ program splits the range of its variables into small
boxes. It is done with a box once a bound shows that the inequality holds on the whole
box, or that one of the conditions assumed in the proof fails on the whole box. Every
bound is rounded outward, so rounding errors cannot lead to a false `VERIFIED`. Bounds
come from the mean value theorem, with enclosures of the first derivatives. Integrals
use the three-point Gauss rule together with an enclosure of its error term.

**Comparison with the paper.** `compare_with_paper.py` evaluates the paper's displays
directly at random points, with its own numerical integration, and checks that the
values lie in the enclosures that the programs compute there.

## Margins

The table shows how much room each claim leaves: the program also verifies that the
test, which is the quantity shown to be positive, exceeds the given number. For slightly
larger numbers it prints `NOT VERIFIED`, which means that the search found no proof.

| Program | Margins by case |
|---|---|
| `second_slope.cpp` | `upper` and `upper_b1` 0.034, `lower` and `lower_b1` 0.09 |
| `first_two_caps.cpp` | `small` 0.0007, `large` 0.0055, `slack` 0.0008, `binding` 0.0001 |
| `first_two_triangular.cpp` | `slope_low` 0.0001, `chord_low` 0.002, `end_low` 0.0025, `cond_low` 0.015, all `high` cases 0.045 |
| `binding_cap.cpp` | `slack` 0.0012, `binding` 0.0115 |

## Labels in the code

Comments in the code refer to the paper by the labels in its LaTeX source, `AR.tex`,
because printed numbers change between versions. If a display used in one of these proofs
changes, change the program and `compare_with_paper.py` to match, run everything again,
and update the numbers in this file.

| Label | In the paper | Label | In the paper |
|---|---|---|---|
| `eq:root` | (3.2) | `app:propagate` | Appendix D.1.3 |
| `lem:root` | Lemma 3.1 | `app:first-two` | Appendix D.2 |
| `eq:objective` | (3.3) | `subsec:common-shape` | Appendix D.2.1 |
| `ex:six` | Example 3.3 | `eq:cf-formula` | (D.9a) |
| `eq:clip-nontri` | (5.9) | `eq:competition-lower` | (D.9b) |
| `lem:uniform` | Lemma 6.1 | `eq:first-ranges` | (D.10) |
| `eq:propagate` | (6.3) | `subsec:mean-two-misses` | Appendix D.2.2 |
| `lem:force` | Lemma 6.3 | `eq:second-cap-test` | (D.11) |
| `eq:trial-body` | (6.4) | `eq:second-contribution` | (D.12) |
| `subsec:high-monopoly` | Appendix B.1 | `eq:second-local` | (D.13) |
| `eq:monopoly-bound` | (B.3) | `eq:second-uniform` | (D.14) |
| `eq:outside-price` | (C.5) | `subsec:shape-proof` | Appendix D.2.3 |
| `eq:other-bound` | (C.6) | `eq:allowance-bounds` | (D.15) |
| `eq:slack-bound` | (C.9) | `app:trial` | Appendix D.3.2 |
| `eq:tri-params` | (D.2) | `app:binding` | Appendix D.3.3 |
| `eq:average` | (D.5) | `eq:ind-tests` | (D.16) |
| `eq:propagate-test` | (D.6) | `eq:miss-range` | (D.17) |
| `app:second-slope` | Appendix D.1.2 | `eq:slack-test` | (D.18) |
| `eq:second-slope-test` | (D.8) |  |  |
