import Mathlib

/-! Exact-weight parity, for the paper's Lemma 2. A draw is an ordered
permutation of k distinct marked balls and h distinct unmarked balls. The
marks seen along that order specify a uniform fixed-weight bit string. -/
namespace SparseLPN
namespace ExactWeight
open Real
noncomputable section

def sign (x : Bool) : ℝ := if x then -1 else 1

/-- Signed number of possible sequences of distinct labelled draws. -/
def tally : List Bool → ℕ → ℕ → ℝ
  | [], _, _ => 1
  | x :: xs, k, h => sign x * k * tally xs (k-1) h + h * tally xs k (h-1)

theorem tally_swap (x y : Bool) (xs : List Bool) (k h : ℕ) :
    tally (x :: y :: xs) k h = tally (y :: x :: xs) k h := by
  simp only [tally]
  ring

theorem tally_perm {l r : List Bool} (p : l.Perm r) (k h : ℕ) :
    tally l k h = tally r k h := by
  induction p generalizing k h with
  | nil => rfl
  | cons x _ ih => simp only [tally, ih]
  | swap x y xs => exact tally_swap _ _ _ _ _
  | trans _ _ ih₁ ih₂ => exact (ih₁ ..).trans (ih₂ ..)

def paired : ℕ → ℕ → List Bool
  | 0, z => List.replicate z false
  | w+1, 0 => List.replicate (w+1) true
  | w+1, z+1 => true :: false :: paired w z

theorem paired_counts (w z : ℕ) :
    (paired w z).count true = w ∧ (paired w z).count false = z := by
  induction w generalizing z with
  | zero => simp [paired, List.count_replicate]
  | succ w ih =>
    cases z with
    | zero => simp [paired, List.count_replicate]
    | succ z => simp [paired, (ih z).1, (ih z).2]

theorem mask_perm (xs : List Bool) :
    xs.Perm (paired (xs.count true) (xs.count false)) := by
  rw [List.perm_iff_count]
  intro x
  cases x with
  | true => exact (paired_counts ..).1.symm
  | false => exact (paired_counts ..).2.symm

/-- Without replacement, swapping the two mixed memberships cancels their signs. -/
theorem pair_step (xs : List Bool) (k h : ℕ) :
    tally (true :: false :: xs) k h =
      (h : ℝ) * (h-1 : ℕ) * tally xs k (h-2) -
      (k : ℝ) * (k-1 : ℕ) * tally xs (k-2) h := by
  simp only [tally, sign, Bool.false_eq_true, ↓reduceIte, Nat.sub_sub]
  push_cast
  ring

theorem counts_length (xs : List Bool) :
    xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [*] <;> omega

theorem paired_length (w z : ℕ) : (paired w z).length = w+z := by
  rw [← counts_length, (paired_counts w z).1, (paired_counts w z).2]

theorem tally_abs_le (xs : List Bool) (k h : ℕ) (len : xs.length = k+h) :
    |tally xs k h| ≤ (k+h).factorial := by
  induction xs generalizing k h with
  | nil => simp at len; simp [tally, ← len]
  | cons x xs ih =>
    simp only [List.length_cons] at len
    have hk : (k:ℝ) * |tally xs (k-1) h| ≤ k * (xs.length.factorial:ℝ) := by
      rcases k with _|k
      · simp
      · have h' : xs.length = k+h := by omega
        simpa [h'] using mul_le_mul_of_nonneg_left (ih k h h') (Nat.cast_nonneg (α:=ℝ) (k+1))
    have hh : (h:ℝ) * |tally xs k (h-1)| ≤ h * (xs.length.factorial:ℝ) := by
      rcases h with _|h
      · simp
      · have h' : xs.length = k+h := by omega
        simpa [h'] using mul_le_mul_of_nonneg_left (ih k h h') (Nat.cast_nonneg (α:=ℝ) (h+1))
    calc
      _ ≤ |sign x * k * tally xs (k-1) h| + |(h:ℝ) * tally xs k (h-1)| := abs_add_le .. 
      _ = k * |tally xs (k-1) h| + h * |tally xs k (h-1)| := by
        cases x <;> simp [sign, abs_mul]
      _ ≤ (k+h : ℕ) * (xs.length.factorial:ℝ) := by push_cast; linarith
      _ = _ := by rw [← len, Nat.factorial_succ]; push_cast; ring

/-- Analytic estimate for the relative change of an exponential envelope. -/
private theorem exp_shift {a b t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hab : a - b ≤ t) : exp (-b) ≤ exp (-a) * (1 + 2*t) := by
  have h := Real.abs_exp_sub_one_le (x:=t) (by rwa [abs_of_nonneg ht])
  have hh := le_trans (le_abs_self _) h
  rw [abs_of_nonneg ht] at hh
  calc
    exp (-b) ≤ exp (-a + t) := Real.exp_le_exp.mpr (by linarith)
    _ = exp (-a) * exp t := Real.exp_add ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)

private def envelope (s m N : ℕ) : ℝ := exp (-((s:ℝ)*m/(16*N)))

private theorem envelope_shift {s m s' t N : ℕ} (hN : 0 < N)
    (ht : t ≤ 16*N) (loss : s*(m+1) ≤ s'*m+t) :
    envelope s' m N ≤ envelope s (m+1) N * (1 + 2*((t:ℝ)/(16*N))) := by
  apply exp_shift
  · positivity
  · apply (div_le_one (by positivity)).2; exact_mod_cast ht
  · rw [← sub_div, div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<16*N)]
    have h : (s:ℝ)*(m+1) ≤ (s':ℝ)*m+t := by exact_mod_cast loss
    push_cast; linarith

private def ways (a : ℕ) : ℝ := (a:ℝ)*(a-1:ℕ)
private theorem ways_eq (a : ℕ) : ways a = (a:ℝ)*((a:ℝ)-1) := by
  cases a <;> simp [ways]
private theorem ways_nonneg (a : ℕ) : 0 ≤ ways a := by unfold ways; positivity

/-- Weighted loss in the exponential majorant. Removing two elements of the
smaller color costs more in the exponent but occurs with a smaller coefficient. -/
private theorem envelope_step (a b m N : ℕ) (hab : a ≤ b) (size : 2*m+2 ≤ a+b)
    (bound : a+b ≤ N) :
    ways a * envelope (min (a-2) b) m N + ways b * envelope (min a (b-2)) m N ≤
    ((a:ℝ)+b)*((a:ℝ)+b-1) * envelope a (m+1) N := by
  have hN : 0 < N := by omega
  have smallLoss : a*(m+1) ≤ (min (a-2) b)*m+(a+(a+b)) := by
    rw [min_eq_left (by omega)]
    have h : a ≤ (a-2)+2 := by omega
    have h' := Nat.mul_le_mul_right m h
    nlinarith
  have bigLoss : a*(m+1) ≤ (min a (b-2))*m+3*a := by
    by_cases h : a ≤ b-2
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right (by omega)]
      have h' := Nat.mul_le_mul_right m (show a ≤ (b-2)+2 by omega)
      have hm : m ≤ a := by omega
      nlinarith
  have small := envelope_shift hN (show a+(a+b) ≤ 16*N by omega) smallLoss
  have big := envelope_shift hN (show 3*a ≤ 16*N by omega) bigLoss
  have hcoeff : ways a * (1+2*((a+(a+b):ℕ):ℝ)/(16*N)) +
        ways b * (1+2*((3*a:ℕ):ℝ)/(16*N)) ≤ ((a:ℝ)+b)*((a:ℝ)+b-1) := by
    rw [ways_eq, ways_eq]
    push_cast
    have hn : (a:ℝ)+b ≤ N := by exact_mod_cast bound
    have ha : (a:ℝ) ≤ b := by exact_mod_cast hab
    field_simp [show (N:ℝ) ≠ 0 by positivity]
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)) (sub_nonneg.mpr hn),
      mul_nonneg ((sq_nonneg (a:ℝ))) (sub_nonneg.mpr ha),
      mul_nonneg ((sq_nonneg (a:ℝ))) (Nat.cast_nonneg b),
      mul_nonneg ((sq_nonneg (b:ℝ))) (Nat.cast_nonneg a)]
  calc
    _ ≤ ways a * (envelope a (m+1) N * (1+2*((a+(a+b):ℕ):ℝ)/(16*N))) +
        ways b * (envelope a (m+1) N * (1+2*((3*a:ℕ):ℝ)/(16*N))) := by
          simp only [mul_div_assoc]
          exact add_le_add (mul_le_mul_of_nonneg_left small (ways_nonneg _))
            (mul_le_mul_of_nonneg_left big (ways_nonneg _))
    _ = _ := by
      rw [show ways a * (envelope a (m+1) N * (1+2*((a+(a+b):ℕ):ℝ)/(16*N))) +
          ways b * (envelope a (m+1) N * (1+2*((3*a:ℕ):ℝ)/(16*N))) =
          (ways a * (1+2*((a+(a+b):ℕ):ℝ)/(16*N)) +
           ways b * (1+2*((3*a:ℕ):ℝ)/(16*N))) * envelope a (m+1) N by ring]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)

private theorem tally_paired_bound (w z k h N : ℕ) (len : w+z=k+h) (bound : k+h≤N) :
    |tally (paired w z) k h| ≤ ((w+z).factorial:ℝ) * envelope (min k h) (min w z) N := by
  induction w generalizing z k h with
  | zero =>
    simpa [envelope, ← len] using tally_abs_le (paired 0 z) k h (by rwa [paired_length])
  | succ w ih =>
    cases z with
    | zero =>
      simpa [envelope, ← len] using tally_abs_le (paired (w+1) 0) k h (by rwa [paired_length])
    | succ z =>
      let f : ℝ := (w+z).factorial
      have hf : 0 ≤ f := Nat.cast_nonneg _
      have size : 2*(min w z)+2 ≤ k+h := by omega
      have recK : ways k * |tally (paired w z) (k-2) h| ≤
          ways k * (f * envelope (min (k-2) h) (min w z) N) := by
        by_cases hk : 2 ≤ k
        · exact mul_le_mul_of_nonneg_left (ih z (k-2) h (by omega) (by omega)) (ways_nonneg k)
        · have he : k = 0 ∨ k = 1 := by omega
          rcases he with rfl|rfl <;> simp [ways]
      have recH : ways h * |tally (paired w z) k (h-2)| ≤
          ways h * (f * envelope (min k (h-2)) (min w z) N) := by
        by_cases hh : 2 ≤ h
        · exact mul_le_mul_of_nonneg_left (ih z k (h-2) (by omega) (by omega)) (ways_nonneg h)
        · have he : h = 0 ∨ h = 1 := by omega
          rcases he with rfl|rfl <;> simp [ways]
      have step :
          ways h * envelope (min k (h-2)) (min w z) N +
          ways k * envelope (min (k-2) h) (min w z) N ≤
          ((k:ℝ)+h)*((k:ℝ)+h-1)*envelope (min k h) (min w z+1) N := by
        rcases le_total k h with le|le
        · rw [min_eq_left le, add_comm (ways h * _)]; exact envelope_step k h _ _ le size bound
        · rw [min_eq_right le]
          simpa only [min_comm, Nat.add_comm h k, add_comm (h:ℝ) k] using
            envelope_step h k (min w z) N le (by omega) (by omega)
      have fact : (((w+1)+(z+1)).factorial : ℝ) = f * (((k:ℝ)+h)*((k:ℝ)+h-1)) := by
        rw [show (w+1)+(z+1) = (w+z+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        have eql : (w:ℝ)+1+(z+1)=(k:ℝ)+h := by exact_mod_cast len
        dsimp [f]; push_cast; rw [← eql]; ring
      rw [paired, pair_step, fact, show min (w+1) (z+1) = min w z + 1 by omega]
      calc
        _ ≤ ways h * |tally (paired w z) k (h-2)| + ways k * |tally (paired w z) (k-2) h| := by
          change |ways h * _ - ways k * _| ≤ _
          simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (ways_nonneg _)] using
            abs_sub_le (ways h * tally (paired w z) k (h-2)) 0 (ways k * tally (paired w z) (k-2) h)
        _ ≤ ways h * (f * _) + ways k * (f * _) := add_le_add recH recK
        _ = f * (ways h * envelope (min k (h-2)) (min w z) N +
                 ways k * envelope (min (k-2) h) (min w z) N) := by ring
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left step hf

/-- Enumerate membership bit strings by length and by the two multiplicities. -/
def words : ℕ → ℕ → ℕ → Finset (List Bool)
  | 0, k, h => if k+h=0 then {[]} else ∅
  | n+1, k, h =>
    (if k=0 then ∅ else (words n (k-1) h).image (List.cons true)) ∪
    (if h=0 then ∅ else (words n k (h-1)).image (List.cons false))

theorem mem_words (xs : List Bool) (n k h : ℕ) :
    xs ∈ words n k h ↔ xs.length = n ∧ xs.count true = k ∧ xs.count false = h := by
  induction n generalizing xs k h with
  | zero =>
    cases xs <;> cases k <;> cases h <;> simp [words]
  | succ n ih =>
    cases xs with
    | nil => cases k <;> cases h <;> simp [words]
    | cons x xs =>
      cases x <;> cases k <;> cases h <;>
        simp [words, ih, Finset.mem_image]

private theorem disjoint_heads (s t : Finset (List Bool)) :
    Disjoint (s.image (List.cons true)) (t.image (List.cons false)) := by
  simp [Finset.disjoint_left, Finset.mem_image]

private theorem word_sum (f : List Bool → ℝ) (n k h : ℕ) :
    ∑ v ∈ words (n+1) k h, f v =
      (if k=0 then 0 else ∑ v ∈ words n (k-1) h, f (true::v)) +
      (if h=0 then 0 else ∑ v ∈ words n k (h-1), f (false::v)) := by
  cases k <;> cases h <;> simp [words, Finset.sum_union (disjoint_heads ..),
    Finset.sum_image (fun _ _ _ _ eq => List.cons.inj eq |>.2)]

def hit : List Bool → List Bool → Bool
  | x::xs, y::ys => (x && y) ^^ hit xs ys
  | _, _ => false

theorem sign_xor (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

theorem tally_is_uniform_count (xs : List Bool) (k h : ℕ) (len : xs.length=k+h) :
    tally xs k h = (k.factorial:ℝ)*h.factorial *
      ∑ v ∈ words xs.length k h, sign (hit xs v) := by
  induction xs generalizing k h with
  | nil => obtain ⟨rfl,rfl⟩ : k=0 ∧ h=0 := by simpa using len.symm
           simp [tally, words, hit, sign]
  | cons x xs ih =>
    simp only [List.length_cons] at len ⊢
    rw [word_sum, tally]
    simp only [hit, Bool.and_true, Bool.and_false, Bool.false_xor, sign_xor]
    cases k <;> cases h <;> simp only [Nat.succ_ne_zero, reduceIte, Nat.zero_sub,
      Nat.cast_zero, Nat.succ_sub_one, Nat.factorial_zero, Nat.cast_one, zero_mul, mul_zero,
      add_zero, zero_add, one_mul, mul_one]
    all_goals
      rw [ih _ _ (by omega)]
      try rw [ih _ _ (by omega)]
      simp only [Nat.factorial_succ, Nat.cast_mul, ← Finset.mul_sum]
      ring

private theorem word_count_factorial (n k h : ℕ) (len : n=k+h) :
    (k.factorial:ℝ)*h.factorial*((words n k h).card:ℝ)=n.factorial := by
  induction n generalizing k h with
  | zero => obtain ⟨rfl,rfl⟩ : k=0 ∧ h=0 := by simpa using len.symm
            simp [words]
  | succ n ih =>
    have e := word_sum (fun _ => (1:ℝ)) n k h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at e
    rw [e, Nat.factorial_succ, Nat.cast_mul]
    cases k <;> cases h <;> simp only [Nat.succ_ne_zero, reduceIte, Nat.succ_sub_one,
      Nat.zero_sub, Nat.factorial_zero, Nat.cast_one, zero_add, add_zero, one_mul, mul_one]
    all_goals try omega
    all_goals simp only [Nat.factorial_succ, Nat.cast_mul]
    case succ.zero k =>
      have h' := ih k 0 (by omega)
      simp at h'
      have : n=k := by omega
      subst n; push_cast; nlinarith [congrArg (fun t:ℝ => (k+1)*t) h']
    case zero.succ h =>
      have h' := ih 0 h (by omega)
      simp at h'
      have : n=h := by omega
      subst n; push_cast; nlinarith [congrArg (fun t:ℝ => (h+1)*t) h']
    case succ.succ k h =>
      have e₁ := ih k (h+1) (by omega)
      have e₂ := ih (k+1) h (by omega)
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at e₁ e₂ ⊢
      have hn : (n:ℝ)+1=(k+1)+(h+1) := by exact_mod_cast len
      rw [hn]
      linear_combination (k+1)*e₁+(h+1)*e₂

/-- Probability of odd intersection under the uniform law on fixed-weight masks. -/
def oddProbability (xs : List Bool) (k h : ℕ) : ℝ :=
    ((words xs.length k h).filter (fun v => hit xs v)).card / ((words xs.length k h).card:ℝ)

private theorem sum_signs (xs : List Bool) (S : Finset (List Bool)) :
    ∑ v ∈ S, sign (hit xs v) =
    (S.card:ℝ)-2*((S.filter (fun v => hit xs v)).card:ℝ) := by
  have hsign (v : List Bool) : sign (hit xs v) = 1-2*(if hit xs v then (1:ℝ) else 0) := by
    cases hit xs v <;> norm_num [sign]
  simp_rw [hsign]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

/-- The signed mean of the actual uniform k-subset experiment. -/
theorem bias_as_tally (xs : List Bool) (k h : ℕ) (len : xs.length=k+h) :
    1-2*oddProbability xs k h = tally xs k h / xs.length.factorial := by
  have den := word_count_factorial xs.length k h len
  have positiveCard : 0 < ((words xs.length k h).card:ℝ) := by
    by_contra! nh
    have hz := le_antisymm nh (Nat.cast_nonneg _)
    rw [hz, mul_zero] at den
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) den.symm
  rw [tally_is_uniform_count xs k h len, sum_signs, ← den]
  unfold oddProbability
  field_simp [ne_of_gt positiveCard]

/-- Manuscript Lemma 2, main inequality. The mask xs is any fixed support, the
distribution is uniform on *all* k-ones/h-zeros strings by mem_words. -/
theorem parity_bias (xs : List Bool) (k h : ℕ) (len : xs.length=k+h) :
    |1-2*oddProbability xs k h| ≤
      exp (-((min k h:ℕ):ℝ)*(min (xs.count true) (xs.count false):ℕ) / (16*xs.length)) := by
  rw [bias_as_tally _ _ _ len, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) xs.length.factorial), div_le_iff₀ (by positivity)]
  have e := tally_paired_bound (xs.count true) (xs.count false) k h xs.length
    ((counts_length xs).trans len) (by omega)
  rw [← tally_perm (mask_perm xs) k h, counts_length] at e
  simpa only [envelope, neg_mul, neg_div, mul_comm (xs.length.factorial:ℝ)] using e

/-- Manuscript Lemma 2, including its stated explicit lower-bound constant. -/
theorem parity_odd_lower (xs : List Bool) (k h : ℕ) (len : xs.length=k+h) :
    (1-exp (-(1:ℝ)/16))/2 *
      min 1 (((min k h:ℕ):ℝ)*(min (xs.count true) (xs.count false):ℕ) / xs.length)
      ≤ oddProbability xs k h := by
  let t : ℝ := ((min k h:ℕ):ℝ)*(min (xs.count true) (xs.count false):ℕ) / xs.length
  let p := oddProbability xs k h
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hb : 1-2*p ≤ exp (-t/16) := by
    convert (le_abs_self _).trans (parity_bias xs k h len) using 2; dsimp [t,p]; ring
  change (1-exp (-(1:ℝ)/16))/2 * min 1 t ≤ p
  by_cases hle : t ≤ 1
  · rw [min_eq_right hle]
    have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-(1:ℝ)/16))
      (sub_nonneg.mpr hle) ht (show 1-t+t=1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    rw [show t*(-(1:ℝ)/16) = -t/16 by ring] at hc
    linarith
  · rw [min_eq_left (by linarith)]
    have hc : exp (-t/16) ≤ exp (-(1:ℝ)/16) := Real.exp_le_exp.mpr (by linarith)
    linarith

end
end ExactWeight
end SparseLPN



