import Mathlib

namespace SparseLPN.Tree
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Conditioning a relative density on an exposed key block. -/
theorem expose_prefix {u m δ : ℝ} (hu : |u-1|≤δ) (hm : |m-1|≤δ) (small : δ<1) :
    |u/m-1| ≤ 2*δ/(1-δ) := by
  have h := abs_le.mp hm
  have hmpos : 0 < m := by linarith [h.1]
  have hδ := (abs_nonneg _).trans hm
  have resid : |u-m| ≤ 2*δ := by
    rw [show u-m=(u-1)+(1-m) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_sub_comm 1 m]; linarith
  rw [div_sub_one (ne_of_gt hmpos), abs_div, abs_of_pos hmpos]
  exact (div_le_div_of_nonneg_right resid hmpos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith [h.1]))

/-- Convolution of two independently sampled nearly uniform tails squares
the relative error, even if the two children have different laws. -/
theorem convolution_smoothing (f g : G→ℝ) (x : G) (δ₁ δ₂ : ℝ)
    (hf : ∑ j, f j=Fintype.card G) (hg : ∑ j, g j=Fintype.card G)
    (bf : ∀ j, |f j-1|≤δ₁) (bg : ∀ j, |g j-1|≤δ₂) :
    |(∑ j, f j * g (x-j))/(Fintype.card G:ℝ)-1| ≤ δ₁*δ₂ := by
  classical
  have pos : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  have trans : ∑ j, g (x-j) = Fintype.card G := by
    simpa using ((Equiv.subLeft x).sum_comp g).trans hg
  have id (j : G) : (f j-1)*(g (x-j)-1) = f j*g (x-j)-f j-g (x-j)+1 := by ring
  have center : (∑ j, (f j-1)*(g (x-j)-1)) = (∑ j, f j*g (x-j)) - Fintype.card G := by
    simp_rw [id, sum_add_distrib,sum_sub_distrib]
    simp [hf,trans]
  rw [div_sub_one pos.ne',abs_div,abs_of_pos pos,← center]
  apply (div_le_iff₀ pos).mpr
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : G, δ₁*δ₂ := sum_le_sum (fun j _ => by
      rw [abs_mul]; exact mul_le_mul (bf j) (bg _) (abs_nonneg _) ((abs_nonneg _).trans (bf j)))
    _ = _ := by simp [mul_comm]

theorem stable_error {δ : ℝ} (h : 0≤δ) (small : δ≤1/8) : (2*δ/(1-δ))^2 ≤ δ := by
  have pos : 0 < 1-δ := by linarith
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos pos)]
  nlinarith [mul_nonneg h (show 0≤1-8*δ by linarith),sq_nonneg δ, mul_nonneg h (sq_nonneg δ)]

end SparseLPN.Tree
