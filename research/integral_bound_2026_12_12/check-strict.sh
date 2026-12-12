#!/bin/sh
# Run with Lean and Lake v4.30.0. Build project code from source.
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
echo 'leanprover/lean4:v4.30.0' > lean-toolchain
lean --version
cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL
package ep708wide where
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.30.0"
EOF
cp "$src"/../formalization_2026_12_04/PairCoverPipeline.lean .
cp "$src"/../formalization_2026_12_04/IntervalLevelCover.lean .
cp "$src"/../article_2026_12_04/WideIntervalUpper.lean .
cmp "$src"/../article_2026_12_04/WideIntervalUpper.lean WideIntervalUpper.lean
modules='PairCoverPipeline IntervalLevelCover WideIntervalUpper FiniteCofactorHall
PrimeTopUp ForcedReplacement MinAllocatedFactor SmallPrimeMultiplicity
QuantitativeMultiplicity SmallPrimeSource SelectedValuation MinimalSmallPrime
DivisorDeficit FactorAllocation SmallPrimeIntegrated MinimalCoverSize
FullIntervalCapacity MinimalSizeFromSource SmallPrimeFinal MinimalPrimeLemma
QuantitativeFromMinimal MinimalPrimePowerBound SmallPrimeNumerics DoublePrimeWindow
PrimePowerDomination WeightedPrimeBudget GlobalRowBudget AutomaticPrimeBudget
PrimePowerFromMinimal PowerAmplifiedBudget SmallExponentWindows SmallPrimeNumericsFromMinimal
FiniteHallUnion IntegralBoundStart IntegralLedger SamplingGap LayerCount
StrictPower Surplus ProductCover IntervalSupply FinalReduction NarrowReduction
WideRangeBridge ProductMass SmallMass PowerGrowth CofactorSizes RowBasics
LargeCofactor TwoExceptions RowBound RowAccounting BaseRangePeriod NarrowBaseResidue
PrimeRowTests StockBound MinimalListPower SourceFactorRows ValuationFactors
WitnessMultiples PrimeLedger BasisMass PriceReduction TopHinge HighPower
CheapPrice ExpensivePrime SourceExcess StockIndex StockSaving HighSurplus
StockDisjoint StockValues StockBudget VertexGap ClearResiduals ScaledVertex
SiteLoss CappedGap StrictBound'
for name in $modules
do
    test -f "$name.lean" || cp "$src/$name.lean" .
    echo "lean_lib $name" >> lakefile.lean
done
# The single compatibility edit used by the existing wide audit.
sed -i 's/| @cons₂ bs ps e sub ih =>/| @cons_cons bs ps e sub ih =>/' IntegralLedger.lean
if test -n "${EP708_DEPENDENCIES:-}"; then
    # Reuse pinned external packages only, never project oleans.
    mkdir -p .lake
    ln -s "$EP708_DEPENDENCIES/.lake/packages" .lake/packages
    cp "$EP708_DEPENDENCIES/lake-manifest.json" .
else
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
    lake exe cache get Mathlib.Tactic Mathlib.Combinatorics.Hall.Finite
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c5ea00351c28e24afc9f0f84379aa41082b1188f
lake build $modules
cp "$src/AuditStrict.lean" .
lake env lean -DwarningAsError=true AuditStrict.lean > audit.txt
cat audit.txt
grep -q "cover_wide_interval_strict' depends on axioms:" audit.txt
grep -q "g_lt_two_mul' depends on axioms:" audit.txt
if grep -q 'sorryAx' audit.txt; then
    echo 'Unproved declaration found' >&2
    exit 1
fi
if test -n "${EP708_AUDIT_OUTPUT:-}"; then
    cp audit.txt "$EP708_AUDIT_OUTPUT"
fi
