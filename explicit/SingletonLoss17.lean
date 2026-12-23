import Rho17

/-! # Uniform total contribution from the small singleton primes

The only decimal log estimates are obtained by comparing integer powers
with powers of two. Tangents to the logarithm give all the uniform bounds.
-/

namespace Erdos708.Endgame17
open Real

private theorem log5_lower : (159/100 : ℝ) ≤ log 5 := by
  have h := log_le_log (by norm_num) (show (2:ℝ)^23 ≤ 5^10 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

private theorem log95_upper : log 95 ≤ (46/10 : ℝ) := by
  have h := log_le_log (by norm_num) (show (95:ℝ)^5 ≤ 2^33 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

private theorem log145_upper : log 145 ≤ (51/10 : ℝ) := by
  have h := log_le_log (by norm_num) (show (145:ℝ)^5 ≤ 2^36 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

private theorem log290_upper : log (2*290/(24/25)) ≤ (65/10 : ℝ) := by
  have h := log_le_log (by norm_num) (show (2*290/(24/25):ℝ)^4 ≤ 2^37 by norm_num)
  rw [log_pow, log_pow] at h
  norm_num at h
  norm_num
  linarith [log_two_lt_d9]

private theorem weight_estimate {r : ℝ} (hr : 95 < r) :
    2 + log (r/(6*(24/25))) / log 5 ≤ 1 + log r / (159/100) := by
  have hp : 0 < r := by linarith
  have h5 := log_pos (show (1:ℝ) < 5 by norm_num)
  have h6 := log_le_log (by norm_num) (show (5 : ℝ) ≤ 6*(24/25) by norm_num)
  have h := div_le_div_of_nonneg_left (log_nonneg (show 1 ≤ r by linarith))
    (by norm_num) log5_lower
  rw [log_div hp.ne' (by norm_num)]
  apply le_trans _ (add_le_add_right h 1)
  rw [sub_div]
  have hx : 1 ≤ log (6*(24/25)) / log 5 := (le_div_iff₀ h5).mpr (by simpa using h6)
  linarith

private theorem log_r_over_r {r : ℝ} (hr : 95 < r) : log r ≤ 46/10 * (r/95) := by
  have hp : 0 < r := by linarith
  have h := log_le_sub_one_of_pos (show 0 < r/95 by positivity)
  rw [log_div hp.ne' (by norm_num)] at h
  linarith [log95_upper]

private theorem log_half {n r : ℝ} (hn : 290 ≤ n) (hr : 95 < r) (h : r ≤ n/2) :
    log r ≤ 51/10 * ((n-1)/289) := by
  have hp : 0 < n := by linarith
  have h' := log_le_sub_one_of_pos (show 0 < n/2/145 by positivity)
  rw [log_div (by positivity) (by norm_num)] at h'
  linarith [log145_upper, log_le_log (by linarith) h]

private theorem log_sqrt_growth {n r : ℝ} (hn : 290 ≤ n) (hr : 95 < r)
    (h : r ≤ 2*n/(24/25)) : log r ≤ 65/10 * √(n/290) := by
  have hp : 0 < n := by linarith
  have hs : 1 ≤ √(n/290) := le_sqrt_of_sq_le (by linarith)
  have h' := log_le_sub_one_of_pos (show 0 < √(n/290) by positivity)
  rw [log_sqrt (by positivity)] at h'
  have hh := log_le_log (by linarith) h
  rw [show 2*n/(24/25) = (2*290/(24/25)) * (n/290) by ring,
    log_mul (by norm_num) (by positivity)] at hh
  linarith [log290_upper]

private theorem singleton_one_second {n m δ r : ℝ} (hn : 290 ≤ n) (hd : 1 ≤ δ)
    (hr : 95 < r) (hnear : n*(n-1)/(2*r^2) ≤ δ*log r) (hmu : m ≤ 2*n) :
    m / ((24/25)^2*r^2) ≤ 77/1000 * δ := by
  have hrp : 0 < r := by linarith
  have hdp : 0 < δ := by linarith
  rw [div_le_iff₀ (by positivity)]
  by_cases hs : r ≤ n/2
  · have hg := log_half hn hr hs
    have h := (div_le_iff₀ (by positivity)).mp
      (hnear.trans (mul_le_mul_of_nonneg_left hg hdp.le))
    have hm := mul_le_mul_of_nonneg_right hmu (show 0 ≤ n-1 by linarith)
    apply le_of_mul_le_mul_right _ (show 0 < n-1 by linarith)
    have hz : 0 ≤ δ * r^2 * (n-1) := by
      exact mul_nonneg (by positivity) (by linarith)
    linarith only [hz,h,hm]
  · have h : 2*n ≤ 77/1000 * 1 * ((24/25)^2*r^2) := by nlinarith
    exact hmu.trans (h.trans (by gcongr))

private theorem singleton_many_first {n m r : ℝ} (hn : 290 ≤ n)
    (hm : 1989/1000*n ≤ m-1) (hr : 95 < r) (hu : r ≤ 2*n/(24/25)) :
    (1 + log r / (159/100)) * log r / ((24/25)*(m-1)) ≤ 62/1000 := by
  have hp : 0 < n := by linarith
  have hm' : 0 < m-1 := by linarith
  have hl := log_nonneg (show 1 ≤ r by linarith)
  have hs : 1 ≤ √(n/290) := le_sqrt_of_sq_le (by linarith)
  have h := log_sqrt_growth hn hr hu
  have h' : 1 + log r / (159/100) ≤ 51/10 * √(n/290) := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hprod := mul_le_mul h' h hl (by positivity)
  linarith [sq_sqrt (show 0 ≤ n/290 by positivity)]

private theorem singleton_many_second {n m r : ℝ} (hn : 290 ≤ n)
    (hm : 1989/1000*n ≤ m-1) (hr : 95 < r) :
    m*log r / ((24/25)^2*r*(m-1)) ≤ 54/1000 := by
  have hrp : 0 < r := by linarith
  have hm' : 0 < m-1 := by linarith
  have hm'' : m ≤ 101/100 * (m-1) := by linarith
  have hl := log_nonneg (show 1 ≤ r by linarith)
  have h := mul_le_mul hm'' (log_r_over_r hr) hl (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_nonneg hrp.le hm'.le]

/-- The singleton budget, assuming the two consequences of near extremality
and the spacing of distinct odd singleton primes. -/
theorem small_singleton_loss {n m δ r f : ℝ}
    (hn : 290 ≤ n) (hm : 1989/1000*n ≤ m-1) (hd : 1 ≤ δ) (hr : 95 < r)
    (hu : r ≤ 2*n/(24/25)) (hnear : n*(n-1)/(2*r^2) ≤ δ*log r)
    (hspacing : (f-1)*2 ≤ r*δ*log r/(m-1)) (hf : f=1 ∨ 2≤f) (hmu : m ≤ 2*n) :
    f * ((2+log (r/(6*(24/25)))/log 5)/((24/25)*r)+m/((24/25)^2*r^2)) ≤
      (3/25)*δ := by
  have hrp : 0 < r := by linarith
  have hdp : 0 < δ := by linarith
  have hmp : 0 < m := by linarith
  have hm' : 0 < m-1 := by linarith
  have hl := log_nonneg (show 1 ≤ r by linarith)
  have hf' : 0 ≤ f := by rcases hf with hf|hf <;> linarith
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (div_le_div_of_nonneg_right (weight_estimate hr) (show 0 ≤ 24/25*r by positivity))
    (m/((24/25)^2*r^2))) hf')
  rcases hf with rfl|hf
  · have hb : (1 + log r / (159/100))/(24/25*r) ≤ 43/1000 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [log_r_over_r hr]
    linarith [singleton_one_second hn hd hr hnear hmu]
  · have hf'' : f ≤ r*δ*log r/(m-1) := by linarith
    apply le_trans (mul_le_mul_of_nonneg_right hf'' (by positivity))
    calc
      _ = δ * ((1 + log r / (159/100)) * log r / ((24/25)*(m-1)) +
          m*log r / ((24/25)^2*r*(m-1))) := by field_simp
      _ ≤ δ * (62/1000 + 54/1000) := mul_le_mul_of_nonneg_left
        (add_le_add (singleton_many_first hn hm hr hu) (singleton_many_second hn hm hr)) hdp.le
      _ ≤ _ := by linarith

end Erdos708.Endgame17
