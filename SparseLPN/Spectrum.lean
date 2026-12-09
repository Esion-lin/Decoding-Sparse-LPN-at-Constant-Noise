import Mathlib

namespace SparseLPN.Spectrum
open Finset
variable {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J]

def spin (b : Bool) (u : ZMod 2) : ℝ := if b then (if u=0 then 1 else -1) else 1
def chi (z : V → Bool) (x : V → ZMod 2) : ℝ := ∏ i, spin (z i) (x i)

private theorem zcases (u : ZMod 2) : u=0 ∨ u=1 := by fin_cases u <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem spin_add (b : Bool) (u v : ZMod 2) :
    spin b (u+v) = spin b u * spin b v := by
  rcases zcases u with rfl | rfl <;> rcases zcases v with rfl | rfl <;> cases b <;> simp [spin, show (1+1:ZMod 2)=0 by decide]

omit [DecidableEq V] in
theorem chi_add (z : V → Bool) (x y : V → ZMod 2) :
    chi z (x+y) = chi z x * chi z y := by simp [chi, Pi.add_apply, spin_add, prod_mul_distrib]

omit [DecidableEq V] [Fintype I] in
theorem chi_sum (z : V → Bool) (S : Finset I) (f : I → V → ZMod 2) :
    chi z (∑ i ∈ S, f i) = ∏ i ∈ S, chi z (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chi,spin]
  | insert i S h ih => simp [h, chi_add, ih]

/-- Orthogonality on the actual binary cube, including the empty cube. -/
theorem orthogonality (x y : V → ZMod 2) :
    (∑ z : V → Bool, chi z x * chi z y) = if x=y then (2:ℝ)^Fintype.card V else 0 := by
  classical
  simp only [chi, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i:V) (b:Bool) => spin b (x i)*spin b (y i))]
  have localSum (u v : ZMod 2) :
      (∑ b : Bool, spin b u * spin b v) = if u=v then 2 else 0 := by
    rcases zcases u with rfl | rfl <;> rcases zcases v with rfl | rfl <;> norm_num [spin]
  simp_rw [localSum]
  by_cases h : x=y
  · simp [h]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by by_contra! hh; exact h (funext hh)
    simp only [h,ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- Point-mass inversion for an arbitrary signed measure given as a finite
weighted multiset of samples. Different addresses may yield identical rows. -/
theorem inversion (f : I → V → ZMod 2) (w : I → ℝ) (g : V → ZMod 2) :
    (2:ℝ)^Fintype.card V * (∑ j, if g=f j then w j else 0) =
      ∑ z : V → Bool, chi z g * ∑ j, w j * chi z (f j) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun z j => chi z g * (w j * chi z (f j)))]
  apply sum_congr rfl
  intro j _
  simp_rw [show ∀ z : V → Bool, chi z g * (w j * chi z (f j)) = w j*(chi z g*chi z (f j)) by intro z; ring]
  rw [← Finset.mul_sum,orthogonality]
  split_ifs <;> ring

omit [DecidableEq V] in
/-- A fixed signed table is reused across independent simulations. The
transform of the address sum factors without any independence assumption
about signed entries already stored inside that table. -/
theorem table_transform [DecidableEq I] (A : I → J → V → ZMod 2)
    (sign : I → J → ℝ) (z : V → Bool) :
    (∑ a : I → J, (∏ i, sign i (a i)) * chi z (∑ i, A i (a i))) =
      ∏ i, ∑ j, sign i j * chi z (A i j) := by
  simp_rw [chi_sum, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i:I) (j:J) => sign i j * chi z (A i j))).symm

theorem conditional_sign_error {signed mass B δ : ℝ} (pos : 0 < mass) (hδ : δ < 1)
    (unsigned : |mass-1| ≤ δ) (signedBound : |signed-B| ≤ |B| *δ) :
    |signed/mass-B| ≤ 2*|B| *δ/(1-δ) := by
  have bounds := abs_le.mp unsigned
  have hden : 1-δ ≤ mass := by linarith [bounds.1]
  have hδ₀ : 0≤δ := (abs_nonneg _).trans unsigned
  have hnum : |signed-B*mass| ≤ 2*|B| *δ := by
    rw [show signed-B*mass=(signed-B)+B*(1-mass) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_sub_comm 1 mass]
    nlinarith [mul_le_mul_of_nonneg_left unsigned (abs_nonneg B)]
  rw [div_sub' (ne_of_gt pos), abs_div, abs_of_pos pos, mul_comm mass B]
  apply (div_le_div_of_nonneg_right hnum pos.le).trans
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden

end SparseLPN.Spectrum
