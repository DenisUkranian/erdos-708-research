import StrictResult
import OneGap

open Erdos708.IntegralBound

#print NarrowBaseResidue
#print ScaledVertexExistence
#print CappedGap
#print gValues
#print g
#check interval_from_three
#check signed_cover_of_claim
#check g_lt_two_mul
#print axioms Erdos708.WideIntervalUpper.cover_wide_interval_strict
#print axioms Erdos708.MinimalPrimePowerBound.prime_exponent_power_bound_of_minimal_failure
#print axioms list_prime_power
#print axioms row_cost
#print axioms stock_cofactor
#print axioms actual_ledger
#print axioms source_factor_rows_aligned
#print axioms source_excess
#print axioms basis_mass
#print axioms priced_cardinality
#print axioms LPData.expensive_prime
#print axioms actual_witnesses
#print axioms stock_budget
#print axioms four_budget
#print axioms actual_power
#print axioms bonus_paid
#print axioms gap_to_surplus
#print axioms vertex_of_scaled
#print axioms site_loss_transfer
#print axioms shifted_of_capped
#print axioms interval_from_three
#print axioms tau_attained
#print axioms signed_cover_of_claim
#print axioms g_bound_of_claim
#print axioms g_lt_two_mul

#print CapShift.scalarPrimes
#print CapShift.scalarOmega
#print CapShift.scalarLine
#print CapShift.ScalarArithmetic
#check narrow_base_proved
#check scaled_vertex_existence
#check capped_of_arithmetic
#check interval_of_arithmetic
#check g_lt_of_arithmetic
#check g_lt_small
#print axioms base_hall_all
#print axioms narrow_base_proved
#print axioms scaled_vertex_existence
#print axioms CapShift.capped_of_cutoff
#print axioms CapShift.capped_of_large
#print axioms CapShift.largeCutoff_of_arithmetic
#print axioms capped_of_arithmetic
#print axioms interval_of_arithmetic
#print axioms g_lt_of_arithmetic
#print axioms g_lt_small

#print coverSizes
#print tau
#print IntervalClaim
#check CapShift.scalarBelow
#check CapShift.gain_weighted
#check CapShift.scored_proved
#check capped_gap_proved
#check interval_proved
#check strict_cover
#check strict_cover_signed
#check g_isGreatest
#check g_lt_two_mul_unconditional
#check g_le_two_mul_sub_one

example : NarrowBaseResidue := narrow_base_proved
example : ScaledVertexExistence := scaled_vertex_existence
example : CappedGap := capped_gap_proved
example : IntervalClaim := interval_proved
example : ∀ n : ℕ, 0 < n → g n < 2*n := g_lt_two_mul_unconditional
example : ∀ n : ℕ, 0 < n → g n ≤ 2*n-1 := g_le_two_mul_sub_one

#print axioms CapShift.scalarBelow
#print axioms CapShift.gain_weighted
#print axioms CapShift.scored_proved
#print axioms capped_gap_proved
#print axioms interval_proved
#print axioms strict_cover
#print axioms strict_cover_signed
#print axioms g_isGreatest
#print axioms g_lt_two_mul_unconditional
#print axioms g_le_two_mul_sub_one
