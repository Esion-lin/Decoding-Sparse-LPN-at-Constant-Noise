import Mathlib

namespace SparseLPN.Reservoir
open Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
noncomputable section

/-- The signed diagonal and off-diagonal masses in one fixed table. -/
theorem one_table (σ : J→ℝ) (unit : ∀ j, σ j * σ j=1) (h : Bool) :
    (∑ u : J×J, if decide (u.1=u.2)=h then σ u.1 * σ u.2 else 0) =
      if h then (Fintype.card J:ℝ) else (∑ j, σ j)^2-Fintype.card J := by
  classical
  have diag : (∑ a : J, ∑ b : J, if a=b then σ a * σ b else 0) = Fintype.card J := by simp [unit]
  have total : (∑ a : J, ∑ b : J, σ a * σ b) = (∑ j, σ j)^2 := by
    simp only [← mul_sum, ← sum_mul, sq]
  rw [Fintype.sum_prod_type]
  cases h
  · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not]
    have both : (∑ a : J, ∑ b : J, if a=b then 0 else σ a*σ b) +
        (∑ a : J, ∑ b : J, if a=b then σ a*σ b else 0) = (∑ j, σ j)^2 := by
      rw [← total, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro a _
      rw [← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro b _; split_ifs <;> ring
    rw [diag] at both
    simp only [ite_not]
    linarith
  · simpa using diag

/-- The exact change of overlap law used by Theorem 11. Each coordinate of
u is the ordered pair of slots drawn in one table. F is any statistic of the
full coincidence pattern; no exchangeability of the empirical signs is used. -/
theorem tilted_overlap (σ : I→J→ℝ) (unit : ∀ i j, σ i j * σ i j=1)
    (nz : ∀ i, (∑ j, σ i j) ≠ 0) (F : (I→Bool)→ℝ) :
    let a (i : I) : ℝ := Fintype.card J / (∑ j, σ i j)^2
    (∑ u : I→J×J, (∏ i, σ i (u i).1 * σ i (u i).2) *
      F (fun i => decide ((u i).1=(u i).2))) / (∏ i, (∑ j, σ i j)^2) =
        ∑ h : I→Bool, F h * ∏ i, (if h i then a i else 1-a i) := by
  classical
  intro a
  let flag (v : J×J) : Bool := decide (v.1=v.2)
  let val (i : I) (v : J×J) : ℝ := σ i v.1 * σ i v.2
  have code (u : I→J×J) :
      (∏ i, val i (u i)) * F (fun i => flag (u i)) =
      ∑ h : I→Bool, F h * ∏ i, (if flag (u i)=h i then val i (u i) else 0) := by
    have term (h : I→Bool) :
        (∏ i, if flag (u i)=h i then val i (u i) else 0) =
          if (fun i => flag (u i))=h then ∏ i, val i (u i) else 0 := by
      by_cases eq : (fun i => flag (u i))=h
      · subst h; simp
      · obtain ⟨i,hi⟩ : ∃ i, flag (u i)≠h i := by by_contra! hh; exact eq (funext hh)
        rw [ite_eq_right eq]; exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp [term, mul_ite, mul_comm]
  change (∑ u : I→J×J, (∏ i, val i (u i)) * F (fun i => flag (u i))) / _ = _
  simp_rw [code]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro h _
  rw [← mul_sum, ← Fintype.prod_sum (fun (i:I) (v:J×J) => if flag v=h i then val i v else 0), mul_div_assoc, ← prod_div_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  dsimp [flag,val]
  rw [one_table _ (unit i)]
  cases h i <;> simp [a,sub_div, nz i]

omit [Fintype J] in
/-- The physical index includes a table number. Reuse across trials does not
allow any row to occur twice in a single check. -/
theorem distinct_indices (a : I→J) :
    (univ.image (fun i => (i,a i))).card = Fintype.card I := by
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]

end
end SparseLPN.Reservoir
