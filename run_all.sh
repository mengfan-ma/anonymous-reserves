#!/bin/sh
# Compiles and runs all checks. The exit status is 0 only if every claim is verified.
cd "$(dirname "$0")" || exit 1
bin=$(mktemp -d) || exit 1
trap 'rm -rf "$bin"' EXIT
programs="second_slope binding_cap first_two_caps first_two_triangular"
status=0

for program in $programs; do
  ${CXX:-c++} -O2 -std=c++17 -ffp-contract=off -pthread "$program.cpp" -o "$bin/$program" &
done
wait
for script in six_bidders high_monopoly polynomials; do
  python3 "$script.py" || status=1
done
for program in $programs; do
  echo "$program.cpp"
  "$bin/$program" || status=1
done
python3 compare_with_paper.py "$bin" || status=1

if [ $status = 0 ]; then echo "All checks passed."; else echo "SOME CHECKS FAILED."; fi
exit $status
