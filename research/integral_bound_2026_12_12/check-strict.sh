#!/bin/sh
# Run with Lean and Lake v4.30.0. Build project code from source.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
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
cp "$src"/../formalization_2026_12_04/CoverBudget.lean .
cp "$src"/../article_2026_12_04/LowerIndependent.lean .
modules='CoverBudget LowerIndependent PairCoverPipeline IntervalLevelCover WideIntervalUpper FiniteCofactorHall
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
SiteLoss CappedGap StrictBound
BaseBlocks1 BaseBlocks2 BaseBlocks3 BaseBlocks4 BaseDemand BaseDemandData BaseFloor
BaseHall BaseHallOrder BaseHallPacked BaseHallQuick BaseHallTable BaseHallWeighted
BasePrivate BaseWheel CapShift CapShiftBelow CapShiftBill CapShiftCoin CapShiftCross
CapShiftDistribution CapShiftEdges CapShiftFG CapShiftInduction CapShiftRecurrence
CapShiftScalar CapShiftSmooth CapShiftTail CapShiftTally CapShiftTransfer
CapShiftWeight LPTable OneGap RationalFarkas RationalScale RationalVertex
ScalarLargeArithmetic ScalarLargeBlocks ScalarLargeSource ScalarLargeTrim ScalarShort
VertexLists VertexRank
CapShiftExact CapShiftGain CapShiftPack CapShiftScoredCore CapShiftTrunc
CapShiftTruncBound CapShiftWeighted CapShiftWindow EntropyCombination EntropyMain
EntropyTail EntropyWeighted ScalarBlocksCheck ScalarChebyshev ScalarLargeMask
ScalarOmegaQuot ScalarPop
CapShiftGainProof CapShiftHalf CapShiftScore CapShiftScored ScalarBelow StrictResult
BandCenter BandCount BandLoad CommonPrime ExactBudget OmegaSaving PairSaving
PayRemaining PrimeBands PrimeDrop RootCore RootRange ScopedLaw ShiftTau
SquareRootLimit TriangularLower WideFinal WideOrdinary WidePack WidePlace WideTwin
WideTwinDefs
SPBad SPCount SPFacts SPGraph SPPay SPResult SPSelect SPTransfer SPUnion
AtomLift AtomSites PowerSplit IsolatedPowers PowerLabels PowerBound PowerLog
SupportSaving SupportRange SupportCore SupportLaw'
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
    lake exe cache get Mathlib.Tactic Mathlib.Combinatorics.Hall.Finite Mathlib.NumberTheory.Chebyshev Mathlib.Analysis.Complex.ExponentialBounds \
        Mathlib.NumberTheory.SumPrimeReciprocals Mathlib.Data.Finset.Sym Mathlib.Analysis.SpecificLimits.Normed
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c5ea00351c28e24afc9f0f84379aa41082b1188f
lake build $modules
cp "$src/AuditStrict.lean" .
lake env lean -DwarningAsError=true AuditStrict.lean > audit.txt
cat audit.txt
grep -q "cover_wide_interval_strict' depends on axioms:" audit.txt
grep -q "g_lt_two_mul' depends on axioms:" audit.txt
for name in base_hall_all narrow_base_proved scaled_vertex_existence capped_gap_proved \
    interval_proved strict_cover_signed g_isGreatest g_lt_two_mul_unconditional g_le_two_mul_sub_one
do
    grep -Fq "${name}' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.txt
done
if grep -q 'sorryAx' audit.txt; then
    echo 'Unproved declaration found' >&2
    exit 1
fi
if test -n "${EP708_AUDIT_OUTPUT:-}"; then
    cp audit.txt "$EP708_AUDIT_OUTPUT"
fi

cp "$src/AuditSquareRoot.lean" .
lake env lean -DwarningAsError=true AuditSquareRoot.lean > square-root.txt
cat square-root.txt
for name in large_band_witness deficit_product g_sqrt_lower tendsto_ratio error_bigO \
    pair_bounds pair_second_term sqrt_omega_extended sqrt_wide omega_square_root known_bounds squareRootLaw_known squareRootLaw_wide \
    squareRootLaw_semiprimes squareRootLaw_omega requested_iff_core squareRootLaw_iff_core \
    mixed_credit sqrt_distinct sqrt_two_bases requested_support tau_support support_bounds \
    squareRootLaw_support requested_iff_residual squareRootLaw_iff_residual
do
    grep -Fq "${name}' depends on axioms: [propext, Classical.choice, Quot.sound]" square-root.txt
done
if grep -q 'sorryAx' square-root.txt; then
    echo 'Unproved declaration found in square-root audit' >&2
    exit 1
fi
if test -n "${EP708_ROOT_OUTPUT:-}"; then
    cp square-root.txt "$EP708_ROOT_OUTPUT"
fi
