import Mathlib

namespace SparseLPN.BlockWidth

/-- The explicit epsilon/2 branch of Corollary 6, before rounding the
block width.  log throughout the statement has base two. -/
theorem triple_log_choice {n k ε : ℝ} (hn : 1 < n) (hk : 1 < k)
    (ha : 1 < Real.logb 2 n)
    (ht : 0 < Real.logb 2 (Real.logb 2 (Real.logb 2 n)))
    (hcap : k ≤ ε * Real.logb 2 n / (2 * Real.logb 2 (Real.logb 2 (Real.logb 2 n))))
    (hsqrt : Real.logb 2 (Real.logb 2 n) ≤ Real.sqrt n) :
    Real.logb 2 (Real.logb 2 n) ≤
      min (n ^ (ε / (2 * (k-1)))) (Real.sqrt n) := by
  apply le_min _ hsqrt
  have hn' : 0 < n := by linarith
  have hb : 0 < Real.logb 2 (Real.logb 2 n) := Real.logb_pos (by norm_num) ha
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) hb (Real.rpow_pos_of_pos hn' _)).mp
  rw [Real.logb_rpow_eq_mul_logb_of_pos hn']
  have H := (le_div_iff₀ (by positivity)).mp hcap
  have hd : 0 < 2*(k-1) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  nlinarith

end SparseLPN.BlockWidth
