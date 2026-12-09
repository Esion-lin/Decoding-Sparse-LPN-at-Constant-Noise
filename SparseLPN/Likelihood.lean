import SparseLPN.Decoding
import SparseLPN.ExactWeight

namespace SparseLPN.Likelihood
open Finset Decoding
open scoped BigOperators
variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]
noncomputable section

/-- Push a uniform row of a finite design through a binary statistic, then
take an arbitrary test of all m independent output bits. -/
theorem iid_pushforward (f : R → Bool) (F : (I → Bool) → ℝ) :
    (∑ H : I→R, F (fun i => f (H i))) / (Fintype.card R:ℝ)^(Fintype.card I) =
      ∑ d : I→Bool, mass ((univ.filter fun r => f r).card / (Fintype.card R:ℝ)) d * F d := by
  classical
  let L : ℝ := Fintype.card R
  let count (b : Bool) : ℝ := (univ.filter (fun r => f r=b)).card
  let p : ℝ := (univ.filter (fun r => f r)).card / L
  have pos : 0<L := by dsimp [L]; exact_mod_cast Fintype.card_pos
  have hc (b : Bool) : count b / L = bitMass p b := by
    have part := Finset.card_filter_add_card_filter_not (s:=univ) (p:=fun r => f r=true)
    cases b
    · have cf : univ.filter (fun r => f r=false) = univ.filter (fun r => ¬f r=true) := by ext r; simp
      dsimp [count,p,bitMass]
      rw [cf]
      field_simp
      dsimp [L]
      have eq : ((univ.filter (fun r => f r=true)).card:ℝ) +
          ((univ.filter (fun r => ¬ f r=true)).card:ℝ) = Fintype.card R := by
        exact_mod_cast (by simpa using part : _)
      linarith
    · rfl
  have hsum (H : I→R) : F (fun i => f (H i)) =
      ∑ d : I→Bool, F d * ∏ i, (if f (H i)=d i then (1:ℝ) else 0) := by
    have ind (d : I→Bool) : (∏ i, if f (H i)=d i then (1:ℝ) else 0) =
        if (fun i => f (H i))=d then 1 else 0 := by
      by_cases eq : (fun i => f (H i))=d
      · subst d; simp
      · obtain ⟨i,hi⟩ : ∃ i, f (H i)≠d i := by by_contra! hh; exact eq (funext hh)
        rw [ite_eq_right eq]; exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp [ind, mul_ite]
  calc
    _ = (∑ H : I→R, ∑ d : I→Bool, F d * ∏ i, (if f (H i)=d i then (1:ℝ) else 0)) / L^(Fintype.card I) := by
      congr 1; exact sum_congr rfl (fun H _ => hsum H)
    _ = ∑ d : I→Bool, (∏ i, count (d i) / L) * F d := by
      rw [Finset.sum_comm, Finset.sum_div]
      apply sum_congr rfl
      intro d _
      rw [← mul_sum, ← Fintype.prod_sum (fun (i:I) (r:R) => if f r=d i then (1:ℝ) else 0)]
      simp [count,prod_div_distrib]; ring
    _ = _ := by simp_rw [hc]; rfl

/-- Finite bound on the actual matrix experiment, including equality of
likelihoods. R can be the subtype of all rows of a given weight. -/
theorem matrix_competitor (f : R → Bool) (η : ℝ) (hη : 0≤η) (hη' : η≤1) :
    let p : ℝ := (univ.filter fun r => f r).card / (Fintype.card R:ℝ)
    (∑ H : I→R, ∑ e : I→Bool,
      if mass η e ≤ mass η (fun i => e i ^^ f (H i)) then mass η e else 0) /
      (Fintype.card R:ℝ)^(Fintype.card I) ≤ (1-(1-beta η)*p)^(Fintype.card I) := by
  intro p
  have h := iid_pushforward (I:=I) f (fun d => ∑ e : I→Bool,
    if mass η e ≤ mass η (fun i => e i ^^ d i) then mass η e else 0)
  rw [h]
  apply random_competitor η _ hη hη' (by positivity)
  apply (div_le_one (by exact_mod_cast Fintype.card_pos : 0<(Fintype.card R:ℝ))).mpr
  exact_mod_cast (univ.filter fun r => f r).card_le_univ

omit [DecidableEq I] in
/-- In the far region of Theorem 3 each point of the m-bit image has this
upper bound. It applies for every realized noise vector and hence every
translated Hamming ball. -/
theorem ball_mass_bound (p b : ℝ) (hp : 0≤p) (hp' : p≤1) (bias : |1-2*p|≤b)
    (ball : Finset (I → Bool)) :
    (∑ d ∈ ball, mass p d) ≤ ball.card * ((1+b)/2)^(Fintype.card I) := by
  have h := abs_le.mp bias
  have he (x : Bool) : bitMass p x ≤ (1+b)/2 := by cases x <;> simp [bitMass] <;> linarith
  have per (d : I→Bool) : mass p d ≤ ((1+b)/2)^(Fintype.card I) := by
    simpa [mass,div_pow] using Finset.prod_le_prod₀ (s:=univ) (f:=fun i => bitMass p (d i))
      (g:=fun _ => (1+b)/2) (fun i _ => by cases hk : d i <;> simp [bitMass,hp,hp'])
      (fun i _ => he (d i))
  simpa using Finset.sum_le_sum (s:=ball) (fun d _ => per d)


/-- The complete ball centered at any fixed noise vector; choosing a tilt
below one weights each of its members by at least q^r. -/
theorem volume_bound (e : I→Bool) (r : ℕ) (q : ℝ) (hq : 0≤q) (hq' : q≤1) :
    ((univ.filter (fun d : I→Bool => weight (fun i => d i ^^ e i) ≤ r)).card:ℝ) * q^r ≤
      (1+q)^(Fintype.card I) := by
  classical
  have fac (d : I→Bool) : q^(weight (fun i => d i ^^ e i)) =
      ∏ i, if d i ^^ e i then q else 1 := by rw [← Finset.prod_filter]; simp [weight]
  have row (i : I) : (∑ u : Bool, if u ^^ e i then q else 1) = 1+q := by
    cases he : e i <;> simp [add_comm]
  have total : (∑ d : I→Bool, q^(weight (fun i => d i ^^ e i))) = (1+q)^(Fintype.card I) := by
    simp_rw [fac]
    rw [← Fintype.prod_sum (fun (i:I) (u:Bool) => if u ^^ e i then q else 1)]
    simp only [row, prod_const, card_univ]
  rw [← total]
  set B := univ.filter (fun d : I→Bool => weight (fun i => d i ^^ e i) ≤ r)
  calc
    _ = ∑ _ ∈ B, q^r := by simp
    _ ≤ ∑ d ∈ B, q^(weight (fun i => d i ^^ e i)) := by
      apply sum_le_sum
      intro d hd
      exact pow_le_pow_of_le_one hq hq' (Finset.mem_filter.mp hd).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

/-- Instantiate the comparison probability on the same exact-weight row
space that appears in Lemma 2. -/
theorem exact_weight_competitor (xs : List Bool) (k h : ℕ) (len : xs.length=k+h)
    (η : ℝ) (hη : 0≤η) (hη' : η≤1) :
    let S := ExactWeight.words xs.length k h
    (∑ H : I→S, ∑ e : I→Bool, if mass η e ≤ mass η (fun i => e i ^^ ExactWeight.hit xs (H i).val)
      then mass η e else 0) / (S.card:ℝ)^Fintype.card I ≤
        (1-(1-beta η)*ExactWeight.oddProbability xs k h)^Fintype.card I := by
  classical
  intro S
  let witness := List.replicate k true ++ List.replicate h false
  have hw : witness ∈ S := by rw [ExactWeight.mem_words]; simp [witness,len,List.count_replicate]
  let _ : Nonempty S := ⟨⟨witness,hw⟩⟩
  have counts : (univ.filter (fun r : S => ExactWeight.hit xs r.val)).card =
      (S.filter (fun r => ExactWeight.hit xs r)).card := by
    apply Finset.card_bij (fun r _ => r.val)
    · intro r hr; exact mem_filter.mpr ⟨r.property,(mem_filter.mp hr).2⟩
    · intro _ _ _ _ eq; exact Subtype.ext eq
    · intro v hv; obtain ⟨h₁,h₂⟩ := mem_filter.mp hv; exact ⟨⟨v,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩,rfl⟩
  simpa only [Fintype.card_coe, counts,ExactWeight.oddProbability] using
    matrix_competitor (I:=I) (R:=S) (fun v => ExactWeight.hit xs v.val) η hη hη'


/-- At BSC noise below 1/2 the likelihood ordering exactly reverses the
Hamming-weight ordering, including ties. -/
theorem likelihood_order (η : ℝ) (pos : 0<η) (noise : η<1/2) (e d : I→Bool) :
    mass η e ≤ mass η d ↔ weight d ≤ weight e := by
  have h₁ : 0<1-η := by linarith
  have ratio₀ : 0<η/(1-η) := div_pos pos h₁
  have ratio₁ : η/(1-η)<1 := (div_lt_one h₁).mpr (by linarith)
  have form (a : I→Bool) : mass η a=(η/(1-η))^(weight a)*(1-η)^Fintype.card I := by
    rw [mass_by_weight, div_pow]
    have le : weight a ≤ Fintype.card I := (univ.filter (fun i => a i)).card_le_univ
    conv_rhs => rw [show Fintype.card I=weight a+(Fintype.card I-weight a) by omega, pow_add]
    field_simp
  rw [form,form,mul_le_mul_iff_left₀ (pow_pos h₁ _)]
  exact pow_le_pow_iff_right_of_lt_one₀ ratio₀ ratio₁

/-- The capacity branch of the union bound on the actual row-product space.
It is uniform in the fixed noise center. Choosing q=rho/(1-rho) gives
the usual binary-entropy exponent. -/
theorem far_competitor (f : R→Bool) (e : I→Bool) (r : ℕ) (b q : ℝ)
    (tilt : 0<q) (tilt' : q≤1)
    (bias : |1-2*((univ.filter (fun j => f j)).card/(Fintype.card R:ℝ))|≤b) :
    (∑ H : I→R, if weight (fun i => f (H i) ^^ e i)≤r then (1:ℝ) else 0) /
      (Fintype.card R:ℝ)^Fintype.card I ≤
      ((1+q)^(Fintype.card I)/q^r) * ((1+b)/2)^(Fintype.card I) := by
  classical
  let p : ℝ := (univ.filter (fun j => f j)).card / (Fintype.card R:ℝ)
  let B := univ.filter (fun d : I→Bool => weight (fun i => d i ^^ e i)≤r)
  have p₀ : 0≤p := by dsimp [p]; positivity
  have p₁ : p≤1 := by
    apply (div_le_one (by exact_mod_cast Fintype.card_pos : 0<(Fintype.card R:ℝ))).mpr
    exact_mod_cast (univ.filter (fun j => f j)).card_le_univ
  have push := iid_pushforward f (fun d : I→Bool => if weight (fun i => d i ^^ e i)≤r then (1:ℝ) else 0)
  rw [push]
  have hsum : (∑ d : I→Bool, mass p d * (if weight (fun i => d i ^^ e i)≤r then (1:ℝ) else 0)) =
      ∑ d ∈ B, mass p d := by simp [B,Finset.sum_filter,mul_ite]
  rw [hsum]
  apply (ball_mass_bound p b p₀ p₁ bias B).trans
  have hb : 0 ≤ b := (abs_nonneg _).trans bias
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (le_div_iff₀ (pow_pos tilt _)).mpr
  exact volume_bound e r q tilt.le tilt'

end
end SparseLPN.Likelihood
