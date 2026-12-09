import Mathlib

/-! Finite likelihood, support restriction, and deterministic descent claims. -/
namespace SparseLPN.Decoding
open Finset
open scoped symmDiff
variable {I V : Type*} [Fintype I] [DecidableEq I]
noncomputable section

def bitMass (η : ℝ) (b : Bool) : ℝ := if b then η else 1-η

def mass (η : ℝ) (e : I → Bool) : ℝ := ∏ i, bitMass η (e i)

theorem mass_total (η : ℝ) : ∑ e : I → Bool, mass η e = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : I) (b : Bool) => bitMass η b)]
  simp [bitMass]

def weight (e : I → Bool) : ℕ := (univ.filter (fun i => e i)).card

def beta (η : ℝ) : ℝ := 2*Real.sqrt (η*(1-η))

private theorem coord_nonneg {η : ℝ} (lo : 0≤η) (hi : η≤1) (b : Bool) :
    0 ≤ bitMass η b := by cases b <;> simp [bitMass, lo, hi]

theorem mass_by_weight (η : ℝ) (e : I → Bool) :
    mass η e = η^(weight e) * (1-η)^(Fintype.card I-weight e) := by
  classical
  let s := univ.filter (fun i => e i)
  have hs : ∏ i ∈ s, bitMass η (e i) = η^(weight e) := by
    calc
      _ = ∏ _ ∈ s, η := prod_congr rfl (fun i hi => by simp [bitMass, (mem_filter.mp hi).2])
      _ = _ := by simp [s, weight]
  have hc : ∏ i ∈ sᶜ, bitMass η (e i) = (1-η)^(Fintype.card I-weight e) := by
    calc
      _ = ∏ _ ∈ sᶜ, (1-η) := prod_congr rfl (fun i hi => by
        have hm : ¬e i = true := by simpa [s] using hi
        simp [bitMass, hm])
      _ = _ := by rw [Finset.prod_const, Finset.card_compl]; rfl
  rw [← hs, ← hc, Finset.prod_mul_prod_compl]; rfl

private theorem affinity (η : ℝ) (lo : 0≤η) (hi : η≤1) (d : I → Bool) :
    (∑ e : I → Bool, ∏ i, Real.sqrt (bitMass η (e i) * bitMass η (e i ^^ d i))) =
    beta η ^ weight d := by
  rw [← Fintype.prod_sum (fun (i:I) (b:Bool) =>
    Real.sqrt (bitMass η b * bitMass η (b ^^ d i)))]
  have h (i:I) : (∑ b : Bool, Real.sqrt (bitMass η b * bitMass η (b ^^ d i))) =
      if d i then beta η else 1 := by
    cases hv : d i <;> simp [bitMass, beta, ← sq, Real.sqrt_sq_eq_abs,
      abs_of_nonneg lo, abs_of_nonneg (sub_nonneg.mpr hi), mul_comm]; ring
  simp_rw [h]
  rw [← Finset.prod_filter]; simp [weight]

/-- Theorem 3: an ML competitor with fixed output difference d beats or ties
the transmitter with probability at most (2 sqrt(η(1-η)))^|d|. -/
theorem fixed_competitor (η : ℝ) (lo : 0≤η) (hi : η≤1) (d : I → Bool) :
    (∑ e : I → Bool, if mass η e ≤ mass η (fun i => e i ^^ d i) then mass η e else 0) ≤
      beta η ^ weight d := by
  rw [← affinity η lo hi d]
  apply sum_le_sum
  intro e _
  let f := mass η e
  let g := mass η (fun i => e i ^^ d i)
  have hf : 0 ≤ f := Finset.prod_nonneg (fun i _ => coord_nonneg lo hi _)
  have hg : 0 ≤ g := Finset.prod_nonneg (fun i _ => coord_nonneg lo hi _)
  have ht : (∏ i, Real.sqrt (bitMass η (e i) * bitMass η (e i ^^ d i))) =
        Real.sqrt (f*g) := by
    rw [← Real.sqrt_prod _ (fun i _ => mul_nonneg (coord_nonneg lo hi _) (coord_nonneg lo hi _))]
    simp [f,g,mass, Finset.prod_mul_distrib]
  rw [ht]
  change (if f≤g then f else 0) ≤ _
  split_ifs with le
  · have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left le hf)
    simpa only [← sq, Real.sqrt_sq hf] using this
  · exact Real.sqrt_nonneg _

/-- Probability generating function for independent row parities. -/
theorem independent_rows (p t : ℝ) :
    (∑ d : I → Bool, mass p d * t^(weight d)) = (1-(1-t)*p)^(Fintype.card I) := by
  have hw (d : I → Bool) : t^(weight d) = ∏ i, if d i then t else 1 := by
    rw [← Finset.prod_filter]; simp [weight]
  simp_rw [hw, mass, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_:I) (b:Bool) => bitMass p b * (if b then t else 1))]
  have h : (∑ b : Bool, bitMass p b * (if b then t else 1)) = 1-(1-t)*p := by
    simp [bitMass]; ring
  simp only [h, Finset.prod_const, Finset.card_univ]

theorem random_competitor (η p : ℝ) (hη : 0≤η) (hη' : η≤1) (hp : 0≤p) (hp' : p≤1) :
    (∑ d : I → Bool, mass p d * ∑ e : I → Bool,
      if mass η e ≤ mass η (fun i => e i ^^ d i) then mass η e else 0) ≤
      (1-(1-beta η)*p)^(Fintype.card I) := by
  rw [← independent_rows (I:=I)]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (fixed_competitor η hη hη' d)
    (Finset.prod_nonneg (fun _ _ => coord_nonneg hp hp' _))

omit [Fintype I] in
/-- Exact criterion for a tie or improvement on a specified binary difference. -/
theorem ml_residual_criterion (e d : Finset I) :
    (e ∆ d).card ≤ e.card ↔ d.card ≤ 2*(e∩d).card := by
  have hd : Disjoint (e \ d) (d \ e) := by
    simp [Finset.disjoint_left]; grind
  have hh := Finset.card_union_of_disjoint hd
  have h₁ := Finset.card_le_card (Finset.inter_subset_left (s₁:=e) (s₂:=d))
  have h₂ := Finset.card_le_card (Finset.inter_subset_right (s₁:=e) (s₂:=d))
  rw [symmDiff_def]
  change ((e \ d) ∪ (d \ e)).card ≤ _ ↔ _
  rw [hh, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_comm d e]
  omega

theorem restricted_row_count [DecidableEq V] (U S : Finset V) (sub : S⊆U) (k : ℕ) :
    ((U.powersetCard k).filter (fun t => t⊆S)).card = S.card.choose k := by
  have h : (U.powersetCard k).filter (fun t => t⊆S) = S.powersetCard k := by
    ext t; simp [Finset.mem_powersetCard]; grind
  rw [h,Finset.card_powersetCard]

theorem anchor_recovery [Nonempty V] (x z : V → Bool) (a : V)
    (h : ∀ i, z i ^^ z a = x i ^^ x a) :
    z=x ∨ z=fun i => !(x i) := by
  by_cases eq : z a = x a
  · left; funext i; have hh := h i; rw [eq] at hh; cases hb : x a <;> cases hc : z i <;> cases hd : x i <;> simp_all
  · right; funext i; have hh := h i; cases ha : z a <;> cases hb : x a <;>
      cases hc : z i <;> cases hd : x i <;> simp_all

/-- Number of positive-gain steps on any descending path, even for adaptive ties. -/
theorem descent_steps (loss : ℕ → ℕ) (steps gain : ℕ)
    (dec : ∀ j<steps, loss (j+1)+gain ≤ loss j) :
    loss steps + steps*gain ≤ loss 0 := by
  induction steps with
  | zero => simp
  | succ n ih =>
    have h := ih (fun j hj => dec j (by omega))
    have h' := dec n (by omega)
    rw [Nat.succ_mul]; omega

/-- If every column is dense, a feasible, incorrect two-flip word may be a
strict local minimum. This explains the polylogarithmic upper bound in Prop. 4. -/
theorem dense_trap (C : V → Finset I) (a b : V) (e : Finset I) (q u : ℕ)
    (miss : ∀ j, (C j)ᶜ.card ≤ q) (noise : e.card ≤ u)
    (dense : 2*(u+2*q)+q < Fintype.card I) :
    let r := (e ∆ C a) ∆ C b
    r.card ≤ u+2*q ∧ ∀ j, r.card < (r ∆ C j).card := by
  let r := (e ∆ C a) ∆ C b
  have tri (A B : Finset I) : (A ∆ B).card ≤ A.card+B.card :=
    (card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le _ _)
  have sub : C a ∆ C b ⊆ (C a)ᶜ ∪ (C b)ᶜ := by
    intro j; simp [Finset.mem_symmDiff]; tauto
  have pair := (card_le_card sub).trans (Finset.card_union_le _ _)
  have hw : r.card ≤ u+2*q := by
    dsimp [r]; rw [symmDiff_assoc]
    have t := tri e (C a ∆ C b)
    have t₁ := miss a; have t₂ := miss b; omega
  refine ⟨hw, fun j => ?_⟩
  have h := tri r (r ∆ C j)
  rw [symmDiff_symmDiff_cancel_left] at h
  have t := miss j
  have ht := (C j).card_le_univ
  rw [Finset.card_compl] at t
  change r.card < (r ∆ C j).card
  omega

end
end SparseLPN.Decoding

