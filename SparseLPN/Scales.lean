import Mathlib

namespace SparseLPN.Scales
open Filter Real Finset
open scoped Topology

/-- The support-retention probability, with all finite-population corrections. -/
theorem retention_product (b n k : ℕ) :
    (b.choose k : ℝ) / n.choose k =
      ∏ j ∈ range k, ((b-j:ℕ):ℝ) / ((n-j:ℕ):ℝ) := by
  rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.descFactorial_eq_prod_range, ← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have h : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem retention_bounds {b n k : ℕ} (kb : k≤b) (bn : b≤n) (hn : 0<n) :
    (((b+1-k:ℕ):ℝ)/n)^k ≤ (b.choose k : ℝ)/n.choose k ∧
      (b.choose k : ℝ)/n.choose k ≤ ((b:ℝ)/n)^k := by
  rw [retention_product]
  have prod_bound (a c : ℕ→ℝ) (ha : ∀ j∈range k, 0≤a j)
      (hh : ∀ j∈range k, a j≤c j) : (∏ j∈range k,a j)≤∏ j∈range k,c j :=
    Finset.prod_le_prod₀ ha hh
  constructor
  · have hh (j : ℕ) (hj : j∈range k) :
        ((b+1-k:ℕ):ℝ)/n ≤ ((b-j:ℕ):ℝ)/((n-j:ℕ):ℝ) := by
      have jk := Finset.mem_range.mp hj
      exact div_le_div₀ (by positivity) (by exact_mod_cast (show b+1-k≤b-j by omega))
        (by exact_mod_cast (show 0<n-j by omega)) (by exact_mod_cast Nat.sub_le n j)
    simpa [div_pow] using prod_bound (fun _ => ((b+1-k:ℕ):ℝ)/n) _ (fun _ _ => by positivity) hh
  · have hh (j : ℕ) (hj : j∈range k) :
        ((b-j:ℕ):ℝ)/((n-j:ℕ):ℝ) ≤ (b:ℝ)/n := by
      have jk := Finset.mem_range.mp hj
      apply (div_le_div_iff₀ (by exact_mod_cast (show 0<n-j by omega)) (by positivity)).mpr
      rw [Nat.cast_sub (by omega : j≤b), Nat.cast_sub (by omega : j≤n)]
      have h := Nat.cast_le (α:=ℝ).mpr bn
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) j)]
    simpa [div_pow] using prod_bound _ (fun _ => (b:ℝ)/n) (fun _ _ => by positivity) hh

/-- The exponent n exp(-c (log n)^(1-s)) divided by n/sqrt(log n)
tends to zero. Here x denotes log n in any fixed base greater than one. -/
theorem stretched_saving {s c : ℝ} (hs : s<1) (hc : 0<c) :
    Tendsto (fun x : ℝ => Real.sqrt x * Real.exp (-c*x^(1-s))) atTop (𝓝 0) := by
  have ha : 0<1-s := by linarith
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/(2*(1-s))) c hc).comp (tendsto_rpow_atTop ha)
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp
  rw [← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]
  field_simp

/-- This isolates the additive constant in the denominator of the shortest
check from the probabilistic existence of that check. The input is the
leading-order selector and reservoir scales expressed as a ratio. -/
theorem logarithmic_constant {M s n l : ℕ→ℝ} {ε : ℝ} (pos : 0<ε)
    (hm : ∀ᶠ t in atTop, 0<M t ∧ 0<s t ∧ 0<n t ∧ 0<l t)
    (asymp : Tendsto (fun t => M t / (s t * (n t)^ε * l t)) atTop (𝓝 ε)) :
    Tendsto (fun t => logb 2 (exp 1 * M t / s t) - ε*logb 2 (n t) - logb 2 (l t))
      atTop (𝓝 (logb 2 (exp 1 * ε))) := by
  have lim := (Real.continuousAt_logb (b:=2) (x:=exp 1 * ε) (by positivity)).tendsto.comp
    (asymp.const_mul (exp 1))
  apply lim.congr'
  filter_upwards [hm] with t ht
  obtain ⟨hM,hs,hn,hl⟩ := ht
  simp only [Function.comp_apply]
  have he := Real.exp_pos 1
  rw [show exp 1*(M t / (s t*(n t)^ε*l t)) =
      (exp 1*M t/s t)/((n t)^ε*l t) by ring]
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos hn]
  ring

end SparseLPN.Scales
