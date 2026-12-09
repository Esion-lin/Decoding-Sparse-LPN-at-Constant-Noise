import Mathlib

namespace SparseLPN.Descent
open Finset
variable {V I X : Type*} [DecidableEq V] [Fintype I]

def parity (S T : Finset V) : Bool := decide ((S ∩ T).card%2=1)
def unhappy (e : Bool) (S T : Finset V) : Bool := e ^^ parity S T

def gain (e : I→Bool) (S : I→Finset V) (T : Finset V) (j : V) : ℤ :=
  ∑ i, if j∈S i then (if unhappy (e i) (S i) T then (1:ℤ) else -1) else 0

def loss (e : I→Bool) (S : I→Finset V) (T : Finset V) : ℤ :=
  ∑ i, if unhappy (e i) (S i) T then 1 else 0

open scoped symmDiff

private theorem parity_toggle (S T : Finset V) (j : V) :
    parity S (T ∆ {j}) = (parity S T ^^ decide (j∈S)) := by
  classical
  by_cases hj : j∈S
  · by_cases ht : j∈T
    · have eq : S ∩ (T ∆ {j}) = (S ∩ T).erase j := by
        ext a; simp [Finset.mem_symmDiff]; grind
      have hcard := card_erase_of_mem (Finset.mem_inter.mpr ⟨hj,ht⟩)
      have hpos : 0<(S∩T).card := Finset.card_pos.mpr ⟨j,Finset.mem_inter.mpr ⟨hj,ht⟩⟩
      simp only [parity,eq,hcard,hj,decide_true,Bool.xor_true]
      apply Bool.eq_iff_iff.mpr
      simp; omega
    · have eq : S ∩ (T ∆ {j}) = insert j (S ∩ T) := by
        ext a; simp [Finset.mem_symmDiff]; grind
      have hn : j ∉ S∩T := by simp [ht]
      simp only [parity,eq,card_insert_of_notMem hn,hj,decide_true,Bool.xor_true]
      apply Bool.eq_iff_iff.mpr
      simp; omega
  · have eq : S ∩ (T ∆ {j}) = S∩T := by
      ext a; simp [Finset.mem_symmDiff]; grind
    simp [parity,eq,hj]

/-- A stored gain is the exact residual drop, including a negative one. -/
theorem gain_is_loss_drop (e : I→Bool) (S : I→Finset V) (T : Finset V) (j : V) :
    gain e S T j = loss e S T - loss e S (T ∆ {j}) := by
  rw [loss,loss,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold unhappy
  rw [parity_toggle]
  cases he : e i <;> cases hp : parity (S i) T <;> by_cases hj : j∈S i <;> simp [hj]

/-- Sum of correcting gains, with exact multiplicities L_i = |S_i ∩ T|. -/
theorem total_gain (e : I→Bool) (S : I→Finset V) (T : Finset V) :
    ∑ j∈T, gain e S T j =
      ∑ i, ((S i ∩ T).card:ℤ) * (if e i then -1 else 1) *
        (if parity (S i) T then 1 else -1) := by
  unfold gain
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  have eq : T.filter (fun j => j∈S i) = S i∩T := by ext; simp [and_comm]
  rw [eq]
  cases he : e i <;> cases hp : parity (S i) T <;> simp [unhappy,hp]

/-- Loss separation at a boundary sphere confines every descending path,
including paths selected adaptively with arbitrary tie breaking. -/
theorem confined (rad cost : X→ℕ) (path : ℕ→X) (R steps : ℕ)
    (start : rad (path 0)<R) (barrier : ∀ x, rad x=R → cost (path 0)<cost x)
    (unit : ∀ t<steps, rad (path (t+1)) ≤ rad (path t)+1)
    (desc : ∀ t<steps, cost (path (t+1)) ≤ cost (path t)) :
    rad (path steps)<R ∧ cost (path steps)≤cost (path 0) := by
  induction steps with
  | zero => exact ⟨start,le_rfl⟩
  | succ n ih =>
    obtain ⟨r,c⟩ := ih (fun t ht => unit t (by omega)) (fun t ht => desc t (by omega))
    have d := (desc n (by omega)).trans c
    have u := unit n (by omega)
    refine ⟨?_,d⟩
    by_contra! hn
    exact (not_lt_of_ge d) (barrier _ (by omega))

end SparseLPN.Descent
