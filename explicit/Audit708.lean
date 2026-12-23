import Explicit708

/-! Exact statements, axiom reports and project dependencies for the 1/17 bound. -/

#check Erdos708.IntegralBound.Explicit.all_intervals
#check Erdos708.IntegralBound.Explicit.all_n
#check Erdos708.IntegralBound.Explicit.all_real
#check Erdos708.IntegralBound.Explicit.integral
#check Erdos708.IntegralBound.Explicit.starting_at_290
#print Erdos708.IntegralBound.Article.signedSizes
#print Erdos708.IntegralBound.Article.signedTau
#print Erdos708.IntegralBound.Article.signedValues
#print Erdos708.IntegralBound.Article.signedG
#check Erdos708.IntegralBound.Article.signed_maximum
#check Erdos708.IntegralBound.Article.signedG_eq

#print axioms Erdos708.IntegralBound.Article.signed_least
#print axioms Erdos708.IntegralBound.Article.signedTau_attained
#print axioms Erdos708.IntegralBound.Article.signed_maximum
#print axioms Erdos708.IntegralBound.Article.signedG_eq
#print axioms Erdos708.IntegralBound.Tight.two_sites
#print axioms Erdos708.IntegralBound.narrow_two
#print axioms Erdos708.WideTwo.cover_wide_two
#print axioms Erdos708.IntegralBound.Explicit.uniform_iff
#print axioms Erdos708.IntegralBound.Explicit.integer_iff
#print axioms Erdos708.IntegralBound.Explicit.initial
#print axioms Erdos708.IntegralBound.Explicit.covered
#print axioms Erdos708.IntegralBound.Explicit.first
#print axioms Erdos708.IntegralBound.Explicit.narrow
#print axioms Erdos708.IntegralBound.Explicit.data_all
#print axioms Erdos708.IntegralBound.Explicit.initial_budget
#print axioms Erdos708.IntegralBound.Explicit.partner_estimate
#print axioms Erdos708.IntegralBound.Explicit.charge_of_shares
#print axioms Erdos708.IntegralBound.Explicit.uniform_of_shares
#print axioms Erdos708.IntegralBound.Explicit.saving_of_shares
#print axioms Erdos708.IntegralBound.Root.Record.cubic17
#print axioms Erdos708.IntegralBound.Root.Data.multiplicity17
#print axioms Erdos708.IntegralBound.Root.Data.nonSingleton14
#print axioms Erdos708.IntegralBound.Root.Data.nonSingleton15
#print axioms Erdos708.IntegralBound.Root.Data.nonSingleton23
#print axioms Erdos708.IntegralBound.Root.Demand.large_radius_all
#print axioms Erdos708.IntegralBound.CapShift.Explicit.drop_one_layer
#print axioms Erdos708.IntegralBound.CapShift.Explicit.large_prime_partners
#print axioms Erdos708.Endgame17.stock_decomposition
#print axioms Erdos708.Endgame17.share_sum
#print axioms Erdos708.Endgame17.small_cap
#print axioms Erdos708.Endgame17.partners_scaled
#print axioms Erdos708.Endgame17.large_case
#print axioms Erdos708.Endgame17.close
#print axioms Erdos708.Endgame17.bridge
#print axioms Erdos708.Records17.marks12_capped
#print axioms Erdos708.Records17.large_mark
#print axioms Erdos708.Records17.proposition_one
#print axioms Finite17.Layers.rounding
#print axioms Finite17.replacement_injection
#print axioms Finite17.real_cases_of_master
#print axioms Erdos708.IntegralBound.Explicit.ordinary_shares
#print axioms Erdos708.IntegralBound.Explicit.need
#print axioms Erdos708.IntegralBound.Explicit.near
#print axioms Erdos708.IntegralBound.Explicit.small_cost
#print axioms Erdos708.IntegralBound.Explicit.singleton_sum
#print axioms Erdos708.IntegralBound.Explicit.shares
#print axioms Erdos708.IntegralBound.Explicit.all_n
#print axioms Erdos708.IntegralBound.Explicit.all_real
#print axioms Erdos708.IntegralBound.Explicit.integral
#print axioms Erdos708.IntegralBound.Explicit.all_intervals
#print axioms Erdos708.IntegralBound.Explicit.starting_at_290
#print axioms Erdos708.Endgame17.unpaid_missing
#print axioms Erdos708.Endgame17.large_singleton
#print axioms Erdos708.Endgame17.small_singleton_loss

/- Regression check for the upper bound. The project modules all have flat
   names. Follow proof terms within those modules and stop at library imports.
   This supplementary check is separate from the kernel axiom reports. -/
open Lean
private partial def visit708 (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some ci := env.find? n | return
  let some moduleIdx := env.getModuleIdxFor? n | return
  let mn := env.header.moduleNames[moduleIdx.toNat]!
  if mn.toString.contains "." then return
  for k in ci.type.getUsedConstants do visit708 env k
  if let some value := ci.value? (allowOpaque := true) then
    for k in value.getUsedConstants do visit708 env k

run_cmd do
  let env ← getEnv
  let (_, deps) := (visit708 env ``Erdos708.IntegralBound.Explicit.all_n).run {}
  unless deps.contains ``Erdos708.IntegralBound.Explicit.shares do
    throwError "Expected to reach the divisor-share proof"
  for n in [``Erdos708.IntegralBound.band_cost, ``Erdos708.IntegralBound.g_sqrt_lower,
      ``Erdos708.IntegralBound.Root.unrestricted, ``Erdos708.IntegralBound.Root.uniform_deficit,
      ``Erdos708.IntegralBound.Root.uniform_saving] do
    if deps.contains n then throwError "Unexpected upper-bound dependency {n}"
  IO.println "Checked the project dependencies of Explicit.all_n."
