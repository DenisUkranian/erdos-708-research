#!/bin/sh
# Run with Lean 4.19.0. Build project modules in a fresh temporary directory.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
lean --version
for name in IntegralBoundStart IntegralLedger SamplingGap LayerCount StrictPower Surplus ProductCover IntervalSupply FinalReduction ProductMass SmallMass PowerGrowth CofactorSizes RowBasics LargeCofactor TwoExceptions RowBound RowAccounting StockBound PrimeRowTests BasisMass
do
    echo "Checking $name.lean"
    lean -DwarningAsError=true -o "$work/$name.olean" "$name.lean"
done
lean -DwarningAsError=true AuditIntegral.lean > "$work/audit.txt"
cat "$work/audit.txt"
if grep -q 'sorryAx' "$work/audit.txt"; then
    echo 'Unproved declaration found' >&2
    exit 1
fi
