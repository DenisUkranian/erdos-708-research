import RootConclusion
import SiftShort
import RootSieve
import RootCore
import ScopedLaw
import SupportCore
import SupportLaw
import HotWeight
import RootEstimates
import RootLocalization

open Erdos708.IntegralBound
open Filter Asymptotics Real

#print deficit
#print SquareRootLaw
#print requestedSaving
#print RequestedBound
#check large_band_witness
#check deficit_product
#check g_sqrt_lower
#check g_exact_budget
#check tendsto_ratio
#check error_bigO

#print KnownRange
#print totalOmega
#print sqrtSaving
#print gOn
#print valuesOn
#print SquareRootLawOn
#check sqrt_wide
#check omega_square_root
#check requested_known
#check known_bounds
#check squareRootLaw_wide
#check squareRootLaw_semiprimes
#check squareRootLaw_omega
#check squareRootLaw_known

#check tau_semiprime_upper
#check pair_bounds
#check pair_second_term
#check sqrt_omega_extended
#check requestedSaving_eq

example : (fun n : ℕ => (gOn PairClass n:ℝ) - (2*(n:ℝ) - √(6*(n:ℝ))))
    =O[atTop] (fun _ => (1:ℝ)) := pair_second_term

#print CoreInstance
#print CoreBound
#check requested_iff_core
#check squareRootLaw_iff_core
#check squareRootLaw_of_requested

example (n : ℕ) (hn : 0 < n) :
    2*(n:ℝ) - √(6*(n:ℝ)) + 1/2 < (g n:ℝ) := g_sqrt_lower n hn
example : Tendsto (fun n : ℕ => (g n:ℝ)/n) atTop (nhds 2) := tendsto_ratio
example : (fun n : ℕ => 2*(n:ℝ) - (gOn KnownRange n:ℝ)) =Θ[atTop]
    (fun n => √(n:ℝ)) := squareRootLaw_known
example : SquareRootLaw ↔ ∃ K : ℕ, 8 ≤ K ∧ CoreBound K := squareRootLaw_iff_core
example : RequestedBound ↔ CoreBound 20000000 := requested_iff_core

#print axioms g_exact_budget
#print axioms large_band_witness
#print axioms deficit_product
#print axioms g_sqrt_lower
#print axioms tendsto_ratio
#print axioms error_bigO
#print axioms sqrt_wide
#print axioms omega_square_root
#print axioms requested_known
#print axioms known_bounds
#print axioms squareRootLaw_wide
#print axioms squareRootLaw_semiprimes
#print axioms squareRootLaw_omega
#print axioms squareRootLaw_known
#print axioms requested_iff_core
#print axioms squareRootLaw_iff_core
#print axioms squareRootLaw_of_requested
#print axioms SPGraph.saving
#print axioms SPGraph.count_edges
#print axioms pair_bounds
#print axioms pair_second_term
#print axioms sqrt_omega_extended

#print totalDistinct
#print mixedPrimes
#print SupportRange
#check mixed_credit
#check sqrt_distinct
#check sqrt_two_bases
#check requested_support
#check support_bounds
#check squareRootLaw_support
#print ResidualInstance
#print ResidualBound
#check requested_iff_residual
#check squareRootLaw_iff_residual

example : (fun n : ℕ => 2*(n:ℝ) - (gOn SupportRange n:ℝ)) =Θ[atTop]
    (fun n => √(n:ℝ)) := squareRootLaw_support
example : RequestedBound ↔ ResidualBound 20000000 := requested_iff_residual
example : SquareRootLaw ↔ ∃ K : ℕ, 256 ≤ K ∧ ResidualBound K := squareRootLaw_iff_residual

#print axioms mixed_credit
#print axioms sqrt_distinct
#print axioms sqrt_two_bases
#print axioms requested_support
#print axioms tau_support
#print axioms support_bounds
#print axioms squareRootLaw_support
#print axioms requested_iff_residual
#print axioms squareRootLaw_iff_residual


#print hotCapped
#check hot_differences
#check hot_weight_bound
#check hot_capped_triples
#print axioms hot_differences
#print axioms hot_weight_bound
#print axioms hot_capped_triples

#print Root.Record
#print Root.mass
#print Root.low
#print Root.powers
#print Root.cost
#print Root.remainder
#print Root.gain
#print Root.gap
#print Root.fiber
#print Root.Lists
#print Root.Estimates
#print Root.PriceEstimates
#check Root.records
#print axioms Root.records
#check Root.Record.narrow
#print axioms Root.Record.narrow
#check Root.Record.step
#print axioms Root.Record.step
#check Root.Record.private_bound
#print axioms Root.Record.private_bound
#check Root.classify
#print axioms Root.classify
#check Root.large_return
#print axioms Root.large_return
#check Root.power_count
#print axioms Root.power_count
#check Root.row_count
#print axioms Root.row_count
#check Root.charge_count
#print axioms Root.charge_count
#check Root.lights_subset
#print axioms Root.lights_subset
#check Root.comparison
#print axioms Root.comparison
#check Root.gain_le
#print axioms Root.gain_le
#check Root.fiber_bound
#print axioms Root.fiber_bound
#check Root.sieve_bound
#print axioms Root.sieve_bound
#check Root.incompatible
#print axioms Root.incompatible
#check Root.squareRootLaw_of_estimates
#print axioms Root.squareRootLaw_of_estimates

#print Root.Requires
#print Root.Demand
#print Root.Prices
#print Root.loss
#print Root.stock
#print Root.shortfall
#print Root.remaining
#print Root.extraLoss
#print Root.Data
#print Root.allowance
#print Root.quiet
#print Root.ResidualEstimates
#check layer_thirds
#print axioms layer_thirds
#check double_budget
#print axioms double_budget
#check Root.Record.demand
#print axioms Root.Record.demand
#check Root.Demand.vertex
#print axioms Root.Demand.vertex
#check Root.Requires.rounded
#print axioms Root.Requires.rounded
#check Root.Demand.prices
#print axioms Root.Demand.prices
#check Root.transfer
#print axioms Root.transfer
#check Root.allocate
#print axioms Root.allocate
#check Root.Prices.budget
#print axioms Root.Prices.budget
#check Root.witness_thirds
#print axioms Root.witness_thirds
#check Root.pure_le_stock
#print axioms Root.pure_le_stock
#check Root.split_budget
#print axioms Root.split_budget
#check Root.Record.data
#print axioms Root.Record.data
#check Root.Data.balance
#print axioms Root.Data.balance
#check Root.Data.low_le
#print axioms Root.Data.low_le
#check Root.quiet_count
#print axioms Root.quiet_count
#check Root.Data.localize
#print axioms Root.Data.localize
#check Root.priceEstimates_of_residual
#print axioms Root.priceEstimates_of_residual
#check Root.squareRootLaw_of_balance
#print axioms Root.squareRootLaw_of_balance

#print Root.fringe
#print Root.errorSize
#print Root.Local
#print Root.Windows
#print Root.eligible
#print Root.sites
#print Root.Abundant
#print Root.window
#print Root.bright
#print Root.SmallMass
#print Root.ShortIntervals
#print Root.RoughQuotients
#check Root.variable_budget
#print axioms Root.variable_budget
#check Root.Demand.window
#print axioms Root.Demand.window
#check Root.Demand.exponent
#print axioms Root.Demand.exponent
#check Root.Demand.row
#print axioms Root.Demand.row
#check Root.Data.residual_bound
#print axioms Root.Data.residual_bound
#check Root.harmonic_tail
#print axioms Root.harmonic_tail
#check Root.smooth_size
#print axioms Root.smooth_size
#check Root.smooth_mass
#print axioms Root.smooth_mass
#check Root.hit_bounds
#print axioms Root.hit_bounds
#check Root.collision_bound
#print axioms Root.collision_bound
#check Root.freq_cost
#print axioms Root.freq_cost
#check Root.freq_quiet
#print axioms Root.freq_quiet
#check Root.uniform_width
#print axioms Root.uniform_width
#check Root.Data.remainders
#print axioms Root.Data.remainders
#check Root.overlap_bound
#print axioms Root.overlap_bound
#check Root.build_lists
#print axioms Root.build_lists
#check Root.small_mass_bound
#print axioms Root.small_mass_bound
#check Root.Data.charge_row
#print axioms Root.Data.charge_row
#check Root.Data.middle_total
#print axioms Root.Data.middle_total
#check Root.Data.private_le
#print axioms Root.Data.private_le
#check Root.rare_private
#print axioms Root.rare_private
#check Root.Data.frequent_le
#print axioms Root.Data.frequent_le
#check Root.allowance_small
#print axioms Root.allowance_small
#check Root.Data.in_window
#print axioms Root.Data.in_window
#check Root.bright_sum
#print axioms Root.bright_sum
#check Root.error_small
#print axioms Root.error_small
#check Root.residual_of_sieves
#print axioms Root.residual_of_sieves
#check Root.squareRootLaw_of_sieves
#print axioms Root.squareRootLaw_of_sieves

#print Root.avoids
#print Root.sift
#print Root.volume
#print Root.err
#print Root.errorCap
#print Root.Valid
#print Root.SieveRange
#check Root.err_step
#print axioms Root.err_step
#check Root.err_add
#print axioms Root.err_add
#check Root.short_block
#print axioms Root.short_block
#check Root.vol_sqrt
#print axioms Root.vol_sqrt
#check Root.uniform_error
#print axioms Root.uniform_error
#check Root.sieve_range
#print axioms Root.sieve_range
#check Root.vol_log
#print axioms Root.vol_log
#check Root.prime_window
#print axioms Root.prime_window
#check Root.short_intervals
#print axioms Root.short_intervals
#check Root.squareRootLaw_of_rough
#print axioms Root.squareRootLaw_of_rough

#print Root.reciprocals
#print Root.divHits
#print Root.middleSet
#print Root.leader
#print Root.earlier
#print Root.makeWindows
#check Root.band_constant
#print axioms Root.band_constant
#check Root.hit_bound
#print axioms Root.hit_bound
#check Root.many_good
#print axioms Root.many_good
#check Root.few_divisors
#print axioms Root.few_divisors
#check Root.band_estimate
#print axioms Root.band_estimate
#check Root.sift_fiber_bound
#print axioms Root.sift_fiber_bound
#check Root.lift_sites
#print axioms Root.lift_sites
#check Root.leader_mul
#print axioms Root.leader_mul
#check Root.large_bright
#print axioms Root.large_bright
#check Root.rough_quotients
#print axioms Root.rough_quotients
#check Root.squareRootLaw
#print axioms Root.squareRootLaw
#check Root.unrestricted
#print axioms Root.unrestricted
#check Root.uniform_deficit
#print axioms Root.uniform_deficit
#check Root.uniform_saving
#print axioms Root.uniform_saving
#check Root.eventual_saving
#print axioms Root.eventual_saving
