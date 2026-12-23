import Appendix708
import Fees17
import Partners17

/-! Assembly of the bound from the two local share estimates.
Explicit708 proves both estimates and applies this reduction. -/
namespace Erdos708.IntegralBound.Explicit
open Article

theorem uniform_of_shares (h : ShareEstimate) : Uniform :=
  uniform_of_charges narrow (charge_of_shares h) partner_estimate

theorem saving_of_shares (h : ShareEstimate) (n : ℕ) (hn : 0 < n) :
    Real.sqrt (n:ℝ) / 17 ≤ 2*(n:ℝ) - (signedG n:ℝ) :=
  uniform_iff.mp (uniform_of_shares h) n hn

end Erdos708.IntegralBound.Explicit
