import Mathlib

namespace SparseLPN.ReservedBatches
open Finset
variable {G B : Type*} [Fintype G] [Fintype B] [DecidableEq B]

/-- The bad tuples for one target contain exactly the independent choices
from its bad batches, including the empty tuple when q = 0. -/
theorem bad_tuple_count (bad : Finset B) (q : ℕ) :
    Fintype.card {x : Fin q → B // ∀ i, x i ∈ bad} = bad.card ^ q := by
  let e : {x : Fin q → B // ∀ i, x i ∈ bad} ≃ (Fin q → ↥bad) :=
    { toFun := fun x i => ⟨x.val i, x.property i⟩
      invFun := fun y => ⟨fun i => (y i).val, fun i => (y i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

/-- On a fixed host, bound the number of uniform independent batch tuples
that miss at least one target. The targets can be arbitrarily dependent. -/
theorem simultaneous_miss (bad : G → Finset B) (q m : ℕ)
    (h : ∀ g, (bad g).card ≤ m) :
    (univ.filter (fun x : Fin q → B => ∃ g, ∀ i, x i ∈ bad g)).card ≤
      Fintype.card G * m ^ q := by
  classical
  let E (g : G) := univ.filter (fun x : Fin q → B => ∀ i, x i ∈ bad g)
  have cover : univ.filter (fun x : Fin q → B => ∃ g, ∀ i, x i ∈ bad g) =
      univ.biUnion E := by ext x; simp [E]
  rw [cover]
  calc
    _ ≤ ∑ g ∈ (univ : Finset G), (E g).card := card_biUnion_le
    _ ≤ ∑ _g ∈ (univ : Finset G), m ^ q := by
      apply sum_le_sum
      intro g _
      have hc := bad_tuple_count (bad g) q
      simpa [E, Fintype.card_subtype] using hc.le.trans (Nat.pow_le_pow_left (h g) q)
    _ = _ := by simp

end SparseLPN.ReservedBatches
