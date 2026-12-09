import SparseLPN.Likelihood
import SparseLPN.Isolation

namespace SparseLPN.DenseRows
open Finset Decoding
open Filter
open scoped Topology
variable {I : Type*} [Fintype I] [DecidableEq I]
noncomputable section

/-- An elementary exponential tail, evaluated on the full Bernoulli cube. -/
theorem single_tail {n : ℕ} (size : Fintype.card I=16*n) {p : ℝ}
    (hp : 0≤p) (hp' : p≤1/256) :
    (∑ d : I→Bool, if n<weight d then mass p d else 0) ≤ (3/4:ℝ)^n := by
  have hpos (d : I→Bool) : 0 ≤ mass p d := by
    apply Finset.prod_nonneg
    intro i _; cases h : d i <;> simp [bitMass,hp]; linarith
  have hi (d : I→Bool) : (if n<weight d then mass p d else 0) * (2:ℝ)^n ≤
      mass p d * (2:ℝ)^weight d := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h.le) (hpos d)
    · simp [mul_nonneg (hpos d) (by positivity : 0≤(2:ℝ)^weight d)]
  have sum := Finset.sum_le_sum (s:=univ) (fun d _ => hi d)
  rw [← sum_mul, independent_rows, size, pow_mul] at sum
  have val : (1-(1-(2:ℝ))*p)^16 ≤ 3/2 := by
    calc
      _ ≤ (1+(1/256:ℝ))^16 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := by norm_num
  have bound := sum.trans (pow_le_pow_left₀ (by positivity : 0 ≤ (1-(1-(2:ℝ))*p)^16) val n)
  have hr : (3/2:ℝ)^n = (3/4:ℝ)^n*2^n := by rw [← mul_pow]; norm_num
  rw [hr] at bound
  exact (le_of_mul_le_mul_right bound (by positivity : 0<(2:ℝ)^n))

/-- Exact marginal of a missing coordinate under uniform t-omission rows. -/
theorem omission_marginal {n t : ℕ} (j : Fin n) (tn : t≤n) :
    let rows := (univ : Finset (Fin n)).powersetCard t
    ((univ.filter (fun a : rows => j ∈ a.val)).card : ℝ)/(rows.card : ℝ) = (t:ℝ)/n := by
  classical
  intro rows
  have eq : (univ.filter (fun a : rows => j ∈ a.val)).card =
      (rows.filter (fun a => {j}⊆a)).card := by
    apply Finset.card_bij (fun a _ => a.val)
    · intro a ha; exact mem_filter.mpr ⟨a.property, by simpa using (mem_filter.mp ha).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro a ha; obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
      exact ⟨⟨a,h₁⟩, mem_filter.mpr ⟨mem_univ _,by simpa using h₂⟩,rfl⟩
  rw [eq]
  change (((univ.powersetCard t).filter (fun a : Finset (Fin n) => {j}⊆a)).card:ℝ) / _ = _
  have hn : 0<n := j.isLt.trans_le' (Nat.zero_le _)
  cases t with
  | zero => simp [rows]
  | succ k =>
    rw [Isolation.include_count _ _ (subset_univ _) _ (by simp)]
    simp only [card_univ,Fintype.card_fin,card_singleton,Nat.add_one_sub_one,
      rows,card_powersetCard]
    have hpos : 0 < (n.choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos tn
    apply (div_eq_div_iff (ne_of_gt hpos) (by positivity)).mpr
    have natEq := Nat.add_one_mul_choose_eq (n-1) k
    rw [Nat.sub_one_add_one (by omega)] at natEq
    exact_mod_cast (by simpa [mul_comm] using natEq : (n-1).choose k*n = (k+1)*n.choose (k+1))

/-- On independent exact-weight rows, the probability that any column misses
more than n of 16n rows is exponentially small in this dense regime. -/
theorem some_sparse_column {n t : ℕ} (hn : 0<n) (tn : t≤n)
    (rare : (t:ℝ)/n ≤ 1/256) (size : Fintype.card I=16*n) :
    let rows := (univ : Finset (Fin n)).powersetCard t
    (∑ H : I → rows, if ∃ j : Fin n, n<weight (fun i => decide (j ∈ (H i).val))
      then (1:ℝ) else 0)/(rows.card:ℝ)^(Fintype.card I) ≤ n*(3/4:ℝ)^n := by
  classical
  intro rows
  have hcard : 0<rows.card := by simpa [rows] using Nat.choose_pos tn
  let _ : Nonempty rows := (Finset.card_pos.mp hcard).coe_sort
  let fail (H : I → rows) (j : Fin n) := n<weight (fun i => decide (j ∈ (H i).val))
  have union_bound (H : I → rows) : (if ∃ j, fail H j then (1:ℝ) else 0) ≤
       ∑ j : Fin n, if fail H j then (1:ℝ) else 0 := by
    split_ifs with h
    · obtain ⟨j,hj⟩ := h
      rw [sum_boole]; exact_mod_cast Finset.card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    · exact sum_nonneg (fun _ _ => by positivity)
  have per (j : Fin n) : (∑ H : I → rows, if fail H j then (1:ℝ) else 0) /
      (rows.card:ℝ)^Fintype.card I ≤ (3/4:ℝ)^n := by
    have push := Likelihood.iid_pushforward (I:=I) (fun a : rows => decide (j∈a.val))
      (fun d => if n<weight d then (1:ℝ) else 0)
    simp only [Fintype.card_coe,decide_eq_true_eq] at push
    rw [omission_marginal j tn] at push
    simp [mul_ite] at push
    simpa [fail] using push.trans_le (single_tail size (by positivity) rare)
  calc
    _ ≤ (∑ H : I → rows, ∑ j : Fin n, if fail H j then (1:ℝ) else 0)/(rows.card:ℝ)^Fintype.card I :=
      div_le_div_of_nonneg_right (sum_le_sum (fun H _ => union_bound H)) (by positivity)
    _ = ∑ j : Fin n, (∑ H : I → rows, if fail H j then (1:ℝ) else 0)/(rows.card:ℝ)^Fintype.card I := by
      rw [sum_comm,sum_div]
    _ ≤ _ := by simpa using Finset.sum_le_sum (s:=univ) (fun j _ => per j)

open scoped symmDiff
def columns {n t : ℕ} (H : I → ((univ : Finset (Fin n)).powersetCard t))
    (j : Fin n) : Finset I := univ.filter (fun i => j ∉ (H i).val)

def feasibleMinimum {n t : ℕ} (H : I → ((univ : Finset (Fin n)).powersetCard t))
    (e : I→Bool) (a b : Fin n) : Prop :=
  let E := univ.filter (fun i => e i)
  let r := (E ∆ columns H a) ∆ columns H b
  r.card ≤ 3*n ∧ ∀ j, r.card < (r ∆ columns H j).card

instance {n t : ℕ} (H : I → ((univ : Finset (Fin n)).powersetCard t))
    (e : I→Bool) (a b : Fin n) : Decidable (feasibleMinimum H e a b) := by
  unfold feasibleMinimum; infer_instance

/-- The two flipped coordinates describe a word outside both possible
representatives, independently of the parity of k. -/
theorem two_wrong {n : ℕ} (hn : 2<n) (a b : Fin n) (ne : a≠b) :
    ({a,b} : Finset (Fin n)) ≠ ∅ ∧ ({a,b} : Finset (Fin n)) ≠ univ := by
  constructor
  · simp
  · intro eq
    have hc := congrArg Finset.card eq
    simp [ne] at hc
    omega

/-- Joint finite bound in the actual exact-weight design and independent BSC.
With m=16n, the candidate has residual at most 3n and all one-bit flips
strictly increase loss, except with probability at most (n+1)(3/4)^n. -/
theorem local_minimum_high_probability {n t : ℕ} (hn : 0<n) (tn : t≤n)
    (rare : (t:ℝ)/n ≤ 1/256) (size : Fintype.card I=16*n)
    (a b : Fin n) {η : ℝ} (hη : 0≤η) (hη' : η≤1/256) :
    let rows := (univ : Finset (Fin n)).powersetCard t
    (∑ H : I → rows, ∑ e : I→Bool, if feasibleMinimum H e a b then 0 else mass η e) /
        (rows.card:ℝ)^(Fintype.card I) ≤ ((n:ℝ)+1)*(3/4:ℝ)^n := by
  classical
  intro rows
  let A (H : I → rows) : Prop := ∃ j : Fin n, n<weight (fun i => decide (j ∈ (H i).val))
  let Q (H : I → rows) : ℝ := if A H then 1 else 0
  let N (e : I→Bool) : ℝ := if n<weight e then mass η e else 0
  have nn (e : I→Bool) : 0 ≤ mass η e := by
    apply prod_nonneg; intro i _; cases he : e i <;> simp [bitMass,hη]; linarith
  have point (H : I → rows) (e : I→Bool) : (if feasibleMinimum H e a b then 0 else mass η e) ≤
       Q H * mass η e + N e := by
    by_cases hA : A H <;> by_cases he : n<weight e
    · split_ifs <;> simp [Q,N,hA,he] <;> linarith [nn e]
    · split_ifs <;> simp [Q,N,hA,he,nn e]
    · split_ifs <;> simp [Q,N,hA,he,nn e]
    · have miss (j : Fin n) : (columns H j)ᶜ.card ≤ n := by
        have eq : (columns H j)ᶜ = univ.filter (fun i => j∈(H i).val) := by
          ext; simp [columns]
        rw [eq]
        have hh : ¬ n<weight (fun i => decide (j∈(H i).val)) := fun h => hA ⟨j,h⟩
        simpa [weight] using Nat.le_of_not_gt hh
      have yes := Decoding.dense_trap (columns H) a b (univ.filter fun i => e i) n n
        miss (Nat.le_of_not_gt he) (by rw [size]; omega)
      have ok : feasibleMinimum H e a b := by unfold feasibleMinimum; simpa only [show n+2*n=3*n by omega] using yes
      simp [ok,Q,N,hA,he]
  have sc : 0<rows.card := by simpa [rows] using Nat.choose_pos tn
  have den : 0<(rows.card:ℝ)^Fintype.card I := by positivity
  have union := Finset.sum_le_sum (s:=univ) (fun H _ => Finset.sum_le_sum (s:=univ) (fun e _ => point H e))
  simp only [sum_add_distrib, ← mul_sum,mass_total, mul_one, sum_const,card_univ,
    nsmul_eq_mul,Fintype.card_fun, Fintype.card_coe,Nat.cast_pow] at union
  have hbad := some_sparse_column (I:=I) hn tn rare size
  have herr := single_tail (I:=I) size hη hη'
  apply (div_le_div_of_nonneg_right union den.le).trans
  rw [add_div,mul_div_cancel_left₀ _ den.ne']
  change (∑ H : I → rows, Q H)/(rows.card:ℝ)^Fintype.card I + (∑ e : I→Bool, N e) ≤ _
  change (∑ H : I → rows, Q H)/(rows.card:ℝ)^Fintype.card I ≤ _ at hbad
  change (∑ e : I→Bool, N e) ≤ _ at herr
  nlinarith

theorem exceptional_probability_vanishes :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*(3/4:ℝ)^n) atTop (𝓝 0) := by
  have h₁ := tendsto_self_mul_const_pow_of_lt_one (by norm_num : 0≤(3/4:ℝ)) (by norm_num : (3/4:ℝ)<1)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(3/4:ℝ)) (by norm_num : (3/4:ℝ)<1)
  simpa [add_mul] using h₁.add h₂


/-- The feasibility threshold 1/4 is strictly below the paper's volume
threshold at sampling factor 16, with entropy measured in bits. -/
theorem volume_slack :
    1 < 16*(1-Real.binEntropy (1/4) / Real.log 2) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.log ((2:ℝ)^3) < Real.log ((3:ℝ)^2) := Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  have lh : Real.log (4:ℝ) = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have ent : Real.binEntropy (1/4) = Real.log 4 - (3/4)*Real.log 3 := by
    unfold Real.binEntropy
    rw [show 1-(1/4:ℝ)=3/4 by norm_num,show (1/4:ℝ)⁻¹=4 by norm_num,
      show (3/4:ℝ)⁻¹=4/3 by norm_num,Real.log_div (by norm_num) (by norm_num)]
    ring
  norm_num at h
  rw [ent,lh]; field_simp; linarith

/-- Along n=512q and k=511q, min(k,n-k)=q dominates log n. -/
theorem dense_family_growth :
    Tendsto (fun q : ℕ => Real.log (512*(q:ℝ)) / (q:ℝ)) atTop (𝓝 0) := by
  have loglimit := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have constlimit : Tendsto (fun q : ℕ => Real.log 512 / (q:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := constlimit.add loglimit
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  simp [Real.log_mul (by norm_num : (512:ℝ)≠0) (by positivity : (q:ℝ)≠0),add_div]

end
end SparseLPN.DenseRows
