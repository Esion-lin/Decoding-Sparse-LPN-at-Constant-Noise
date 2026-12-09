import Mathlib

/-! The finite algebraic reduction in Theorem 1. The incidence subsets are
kept distinct even when their products agree after evaluation on a message. -/
namespace SparseLPN.Profile
open Finset
variable {V I R : Type*} [DecidableEq V] [CommRing R]

def bit (b : Bool) : R := if b then 1 else 0

def isOdd (s : Finset V) (x : V → Bool) : Bool := decide ((s.filter (fun j => x j)).card % 2 = 1)

def mono (x : V → Bool) (s : Finset V) : R := ∏ j ∈ s, bit (x j)

def term (x : V → Bool) (s : Finset V) : R :=
  if s = ∅ then 0 else (-2:R)^(s.card-1) * mono x s

private theorem term_insert (x : V → Bool) (a : V) (t : Finset V) (h : a ∉ t) :
    term (R:=R) x (insert a t) =
      (if t=∅ then bit (x a) else 0) + (-2)*bit (x a)*term x t := by
  by_cases ht : t=∅
  · subst t; simp [term, mono]
  · have hc := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht)
    simp only [term, Finset.insert_ne_empty, ht, ite_false, Finset.card_insert_of_notMem h,
      Nat.add_sub_cancel, mono, Finset.prod_insert h, zero_add]
    conv_lhs => rw [show t.card=t.card-1+1 by omega, pow_succ]
    ring

theorem expansion (s : Finset V) (x : V → Bool) :
    ∑ t ∈ s.powerset, term (R:=R) x t = bit (isOdd s x) := by
  induction s using Finset.induction_on with
  | empty => simp [term, isOdd, bit]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have he : ∀ t ∈ s.powerset, term (R:=R) x (insert a t) =
        (if t=∅ then bit (x a) else 0) + (-2)*bit (x a)*term x t :=
      fun t ht => term_insert x a t (fun hh => ha ((Finset.mem_powerset.mp ht) hh))
    rw [Finset.sum_congr rfl he, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp only [Finset.sum_ite_eq', Finset.empty_mem_powerset, ite_true]
    cases hx : x a <;> simp [isOdd, hx, Finset.filter_insert, bit, ha]
    split_ifs <;> first | (exfalso; omega) | ring

def rowCoeff (u v : R) (t : Finset V) : R :=
  (if t=∅ then u else v-u) * (-2:R)^(t.card-1)

theorem row_expansion (u v : R) (s : Finset V) (x : V → Bool) :
    ∑ t ∈ s.powerset, rowCoeff u v t * mono x t = if isOdd s x then v else u := by
  have he (t : Finset V) : rowCoeff u v t * mono x t =
      (if t=∅ then u else 0) + (v-u)*term x t := by
    by_cases h : t=∅ <;> simp [h, rowCoeff, mono, term]; ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, expansion]
  cases hx : isOdd s x <;> simp [bit]

variable [Fintype I] [DecidableEq I]

def ports (rows : I → Finset V) (i : I) := {t : Finset V // t ∈ (rows i).powerset}

instance (rows : I → Finset V) (i : I) : Fintype (ports rows i) :=
  inferInstanceAs (Fintype {t : Finset V // t ∈ (rows i).powerset})

def incidenceDegree (rows : I → Finset V) (q : ∀ i, ports rows i) : ℕ :=
  ∑ i, (q i).val.card

omit [DecidableEq I] in
theorem high_degree_zero (rows : I → Finset V) (u v : I → R) (x : V → Bool)
    (n : ℕ) (nilpotent : (-2:R)^(n+1)=0) (q : ∀ i, ports rows i)
    (large : n + Fintype.card I < incidenceDegree rows q) :
    ∏ i, (rowCoeff (u i) (v i) (q i).val * mono x (q i).val) = 0 := by
  have hs : incidenceDegree rows q ≤ (∑ i, ((q i).val.card-1)) + Fintype.card I := by
    calc
      _ ≤ ∑ i, (((q i).val.card-1)+1) := Finset.sum_le_sum fun i _ => by omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have hz : (-2:R)^(∑ i, ((q i).val.card-1)) = 0 := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ ∑ i, ((q i).val.card-1) by omega)
    rw [hb,pow_add,nilpotent,zero_mul]
  simp only [rowCoeff, mul_right_comm (if _ then _ else _) _ (mono _ _),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hz, mul_zero]

/-- Exact per-message bounded-degree encoding. This applies in particular to
the paper's truncated coefficient ring. The D.1 machine-cost claim is separate. -/
theorem compressed_evaluation (rows : I → Finset V) (u v : I → R) (x : V → Bool)
    (n : ℕ) (nilpotent : (-2:R)^(n+1)=0) :
    (∏ i, if isOdd (rows i) x then v i else u i) =
      ∑ q : ∀ i, ports rows i, if incidenceDegree rows q ≤ n+Fintype.card I then
        ∏ i, (rowCoeff (u i) (v i) (q i).val * mono x (q i).val) else 0 := by
  classical
  have h (i : I) : (if isOdd (rows i) x then v i else u i) =
      ∑ t : ports rows i, rowCoeff (u i) (v i) t.val * mono x t.val := by
    rw [← row_expansion]
    exact (Finset.sum_attach ..).symm
  simp_rw [h]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro q _
  split_ifs with le
  · rfl
  · exact high_degree_zero rows u v x n nilpotent q (by omega)

theorem count_free_bits [Fintype V] (used : Finset V) :
    (∑ x : V → Bool, ∏ j, (if j ∈ used then bit (R:=R) (x j) else 1)) =
       (2:R)^((Finset.univ \ used).card) := by
  rw [← Fintype.prod_sum (fun (j : V) (b : Bool) => if j∈used then bit (R:=R) b else 1)]
  have h (i : V) : (∑ b : Bool, if i∈used then bit (R:=R) b else 1) =
      if i∉used then 2 else 1 := by
    by_cases mem : i∈used <;> simp [mem, bit]
  simp_rw [h]
  rw [← Finset.prod_filter]
  simp [Finset.sdiff_eq_filter]


/-- The univariate profile has an ordinary natural count at each degree. -/
def distance (rows : I → Finset V) (y : I → Bool) (x : V → Bool) : ℕ :=
  (univ.filter fun i => isOdd (rows i) x ^^ y i).card

noncomputable def distancePolynomial [Fintype V] (rows : I → Finset V) (y : I → Bool) : Polynomial R :=
  ∑ x : V → Bool, Polynomial.X^(distance rows y x)

omit [DecidableEq I] in
theorem profile_coeff [Fintype V] (rows : I → Finset V) (y : I → Bool) (j : ℕ) :
    (distancePolynomial (R:=R) rows y).coeff j =
      ((univ.filter fun x : V → Bool => distance rows y x = j).card : R) := by
  classical
  simp [distancePolynomial, Polynomial.coeff_X_pow, eq_comm]

omit [DecidableEq I] in
theorem profile_lifts [Fintype V] (rows : I → Finset V) (y : I → Bool) (j : ℕ) :
    ((distancePolynomial (R:=ZMod (2^(Fintype.card V+1))) rows y).coeff j).val =
      (univ.filter fun x : V → Bool => distance rows y x = j).card := by
  classical
  rw [profile_coeff, ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have h := (univ.filter fun x : V → Bool => distance rows y x = j).card_le_univ
  simp only [Fintype.card_fun, Fintype.card_bool] at h
  exact h.trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos (Fintype.card V); omega)

private theorem coef_nil (n : ℕ) : (-2 : Polynomial (ZMod (2^(n+1))))^(n+1)=0 := by
  have h : (2 : ZMod (2^(n+1)))^(n+1) = 0 := by
    exact_mod_cast ZMod.natCast_self (2^(n+1))
  have hp : (2 : Polynomial (ZMod (2^(n+1))))^(n+1) = 0 := by
    simpa [show Polynomial.C (2 : ZMod (2^(n+1))) = (2 : Polynomial (ZMod (2^(n+1)))) from map_ofNat Polynomial.C 2] using congrArg (Polynomial.C (R:=ZMod (2^(n+1)))) h
  rw [show (-2 : Polynomial (ZMod (2^(n+1))))=(-1)*2 by ring, mul_pow,hp,mul_zero]

theorem profile_from_incidences [Fintype V] (rows : I → Finset V) (y : I → Bool) :
    let P := Polynomial (ZMod (2^(Fintype.card V+1)))
    let u : I → P := fun i => if y i then Polynomial.X else 1
    let v : I → P := fun i => if y i then 1 else Polynomial.X
    distancePolynomial (R:=ZMod (2^(Fintype.card V+1))) rows y =
      ∑ x : V → Bool, ∑ q : ∀ i, ports rows i,
        if incidenceDegree rows q ≤ Fintype.card V + Fintype.card I then
          ∏ i, (rowCoeff (u i) (v i) (q i).val * mono x (q i).val) else 0 := by
  classical
  intro P u v
  apply Finset.sum_congr rfl
  intro x _
  rw [← compressed_evaluation rows u v x _ (coef_nil _)]
  have h (i : I) : (if isOdd (rows i) x then v i else u i) =
      if isOdd (rows i) x ^^ y i then (Polynomial.X : P) else 1 := by
    cases h₁ : isOdd (rows i) x <;> cases h₂ : y i <;> simp [u,v,h₂]
  simp_rw [h]
  rw [← Finset.prod_filter]
  simp [distance]


omit [DecidableEq I] in
private theorem eliminate_support [Fintype V] (q : I → Finset V) (x : V→Bool) :
    (∏ i, mono (R:=R) x (q i)) =
      ∏ j, if j∈univ.biUnion q then bit (R:=R) (x j) else 1 := by
  classical
  by_cases h : ∀ i j, j∈q i → x j=true
  · have m (i : I) : mono (R:=R) x (q i)=1 := by
      apply Finset.prod_eq_one
      intro j hj; simp [bit,h i j hj]
    have c (j : V) : (if j∈univ.biUnion q then bit (R:=R) (x j) else 1)=1 := by
      split_ifs with hj
      · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
        simp [bit,h i j hi]
      · rfl
    simp only [m,c,prod_const_one]
  · push Not at h
    obtain ⟨i,j,hj,hx⟩ := h
    have zeroBit : bit (R:=R) (x j)=0 := by simp [bit,hx]
    have m : mono (R:=R) x (q i)=0 := prod_eq_zero hj zeroBit
    rw [prod_eq_zero (mem_univ i) m]
    symm
    exact prod_eq_zero (mem_univ j) (by simp [mem_biUnion.mpr ⟨i,mem_univ _,hj⟩,zeroBit])

/-- Eliminate every message bit from the coefficient computation. The sum
now ranges over truncated families of actual incidence subsets only. -/
theorem profile_contraction [Fintype V] (rows : I→Finset V) (y : I→Bool) :
    let P := Polynomial (ZMod (2^(Fintype.card V+1)))
    let u : I→P := fun i => if y i then Polynomial.X else 1
    let v : I→P := fun i => if y i then 1 else Polynomial.X
    distancePolynomial (R:=ZMod (2^(Fintype.card V+1))) rows y =
      ∑ q : ∀ i, ports rows i, if incidenceDegree rows q ≤ Fintype.card V + Fintype.card I then
        (∏ i, rowCoeff (u i) (v i) (q i).val) * (2:P)^((univ \ (univ.biUnion fun i => (q i).val)).card)
        else 0 := by
  classical
  intro P u v
  rw [profile_from_incidences,Finset.sum_comm]
  apply sum_congr rfl
  intro q _
  by_cases h : incidenceDegree rows q ≤ Fintype.card V + Fintype.card I
  · simp only [h,ite_true,prod_mul_distrib, ← mul_sum]
    congr 1
    simp_rw [eliminate_support]
    exact count_free_bits _
  · simp [h]

end SparseLPN.Profile

