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
export LC_ALL=C
# Recreate the original Hall table in this temporary build only.
# Lean checks every factorization and cumulative total.
cp "$src"/src/*.lean "$src/audit/BaseDemandGenerate.py" .
python3 -X utf8 BaseDemandGenerate.py
test "$(git hash-object BaseDemandData.lean)" = 75112b560c2ff9aff28abefb6b377c2ece890545
set --
for file in "$src"/src/*.lean BaseDemandData.lean
do
    name=$(basename "$file" .lean)
    echo "lean_lib $name" >> lakefile.lean
    set -- "$@" "$name"
done
echo "Building $# project modules"
test "$#" -eq 28
if test -n "${EP708_DEPENDENCIES:-}"; then
    # Reuse pinned external packages only, never project oleans.
    mkdir -p .lake
    ln -s "$EP708_DEPENDENCIES/.lake/packages" .lake/packages
    cp "$EP708_DEPENDENCIES/lake-manifest.json" .
else
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
    lake exe cache get
fi
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = c5ea00351c28e24afc9f0f84379aa41082b1188f
lake build "$@"

audit() {
    module=$1
    record=$2
    shift 2
    cp "$src/audit/$module.lean" .
    lake env lean -DwarningAsError=true "$module.lean" > "$record" || { cat "$record"; exit 1; }
    cat "$record"
    for name in "$@"
    do
        case "$name" in
            layer_thirds|Root.allocate) axioms='[propext, Quot.sound]' ;;
            *) axioms='[propext, Classical.choice, Quot.sound]' ;;
        esac
        grep -Fq "Erdos708.IntegralBound.$name' depends on axioms: $axioms" "$record"
    done
    if grep -q 'sorryAx' "$record"; then
        echo "Unproved declaration in $module" >&2
        exit 1
    fi
    diff -u "$src/audit/$record" "$record"
}
audit AuditStrict strict-replay.txt base_hall_all narrow_base_proved scaled_vertex_existence \
    capped_gap_proved interval_proved strict_cover_signed g_isGreatest \
    g_lt_two_mul_unconditional g_le_two_mul_sub_one
audit AuditLimit limit-replay.txt tau_attained g_isGreatest g_exact_budget g_eq_min_budget \
    error_bound ratio_error tendsto_ratio min_positive_budget_isLeast tendsto_min_positive_budget_ratio \
    g_signed_isLeast tendsto_signed_budget_ratio
audit AuditSquareRoot square-root-replay.txt large_band_witness deficit_product g_sqrt_lower \
    tendsto_ratio error_bigO pair_bounds pair_second_term sqrt_omega_extended sqrt_wide \
    omega_square_root known_bounds squareRootLaw_known squareRootLaw_wide squareRootLaw_semiprimes \
    squareRootLaw_omega requested_iff_core squareRootLaw_iff_core mixed_credit sqrt_distinct \
    sqrt_two_bases requested_support tau_support support_bounds squareRootLaw_support \
    requested_iff_residual squareRootLaw_iff_residual hot_differences hot_weight_bound hot_capped_triples \
    Root.records Root.Record.narrow Root.Record.step Root.Record.private_bound \
    Root.classify Root.large_return Root.power_count Root.row_count \
    Root.charge_count Root.lights_subset Root.comparison Root.gain_le \
    Root.fiber_bound Root.sieve_bound Root.incompatible Root.squareRootLaw_of_estimates \
    layer_thirds double_budget Root.Record.demand \
    Root.Demand.vertex Root.Requires.rounded Root.Demand.prices \
    Root.transfer Root.allocate Root.Prices.budget \
    Root.witness_thirds Root.pure_le_stock Root.split_budget \
    Root.Record.data Root.Data.balance Root.Data.low_le \
    Root.quiet_count Root.Data.localize Root.priceEstimates_of_residual \
    Root.squareRootLaw_of_balance \
    Root.variable_budget Root.Demand.window Root.Demand.exponent \
    Root.Demand.row Root.Data.residual_bound Root.harmonic_tail \
    Root.smooth_size Root.smooth_mass Root.hit_bounds \
    Root.collision_bound Root.freq_cost Root.freq_quiet \
    Root.uniform_width Root.Data.remainders Root.overlap_bound \
    Root.build_lists Root.small_mass_bound Root.Data.charge_row \
    Root.Data.middle_total Root.Data.private_le Root.rare_private \
    Root.Data.frequent_le Root.allowance_small Root.Data.in_window \
    Root.bright_sum Root.error_small Root.residual_of_sieves \
    Root.squareRootLaw_of_sieves \
    Root.err_step Root.err_add Root.short_block \
    Root.vol_sqrt Root.uniform_error Root.sieve_range \
    Root.vol_log Root.prime_window Root.short_intervals \
    Root.squareRootLaw_of_rough \
    Root.band_constant Root.hit_bound Root.many_good \
    Root.few_divisors Root.band_estimate Root.sift_fiber_bound \
    Root.lift_sites Root.leader_mul Root.large_bright \
    Root.rough_quotients Root.squareRootLaw Root.unrestricted \
    Root.uniform_deficit Root.uniform_saving Root.eventual_saving
echo 'All three audits match the recorded theorem types and axiom lists.'
