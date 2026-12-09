import Mathlib

namespace SparseLPN.PairShell
open Finset

/-- Average Fourier character of a uniformly chosen coordinate pair.
Ordered distinct pairs implement the same average as unordered pairs. -/
theorem pair_character_mean {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) :
    let a := fun i : Fin n => if i ∈ S then (-1 : ℝ) else 1
    (∑ i, ∑ j, if i = j then 0 else a i * a j) / ((n : ℝ) * (n-1)) =
      1 - 4 * S.card * (n - (S.card : ℝ)) / ((n : ℝ) * (n-1)) := by
  classical
  intro a
  have sgn (i : Fin n) : a i = 1 - 2*(if i ∈ S then 1 else 0 : ℝ) := by
    by_cases h : i ∈ S <;> norm_num [a,h]
  have tot : ∑ i, a i = n - 2*(S.card : ℝ) := by
    simp_rw [sgn, sum_sub_distrib, ← mul_sum]
    simp
  have row (i : Fin n) : (∑ j, if i = j then 0 else a i * a j) =
      a i * (∑ j, a j) - 1 := by
    rw [mul_sum]
    have split (j : Fin n) : (if i = j then 0 else a i * a j) =
        a i * a j - (if i = j then 1 else 0) := by
      by_cases h : i = j
      · subst j
        by_cases hi : i ∈ S <;> norm_num [a,hi]
      · simp [h]
    simp_rw [split, sum_sub_distrib]
    simp
  simp_rw [row]
  rw [sum_sub_distrib, ← sum_mul, tot]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  field_simp
  nlinarith

end SparseLPN.PairShell
