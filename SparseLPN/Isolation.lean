import Mathlib

namespace SparseLPN.Isolation
open Finset
variable {A Ω : Type*} [DecidableEq A] [Fintype Ω]

/-- A verified routine can return any surviving address on a collision and
must return the unique address on singleton inputs. Encoding its output as a
subset of size at most one also admits the failure response. -/
theorem pointwise (S T : Finset A) (sub : T⊆S)
    (singleton : S.card≤1 → T=S) (v : A→ℝ) (unit : ∀ a, |v a|≤1) :
    |(∑ a ∈ T, v a) - ∑ a ∈ S, v a| ≤ ∑ a ∈ S, ∑ b ∈ S, (if a≠b then (1:ℝ) else 0) := by
  classical
  by_cases h : S.card≤1
  · rw [singleton h,sub_self,abs_zero]
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by positivity))
  have eq := Finset.sum_sdiff sub (f:=v)
  have hb : |∑ a ∈ S \ T, v a| ≤ (S \ T).card := by
    exact (abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun i (_ : i∈S \ T) => unit i)).trans_eq (by simp))
  have hle := Finset.card_le_card (Finset.sdiff_subset (s:=S) (t:=T))
  have hnum : |(∑ a ∈ T, v a) - ∑ a ∈ S, v a| ≤ (S.card:ℝ) := by
    rw [← eq, show (∑ a ∈ T, v a) - ((∑ a ∈ S \ T, v a) + ∑ a ∈ T, v a) = -(∑ a ∈ S \ T, v a) by ring,abs_neg]
    exact hb.trans (by exact_mod_cast hle)
  apply hnum.trans
  calc
    (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro a ha
      obtain ⟨b,hb,ne⟩ : ∃ b∈S, a≠b := by
        by_contra! hh
        have hs : S⊆{a} := fun b h => by simp [hh b h]
        have hc := Finset.card_le_card hs
        simp at hc; omega
      rw [Finset.sum_boole]
      exact_mod_cast Finset.card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,ne⟩⟩

/-- A bound on one ordered-pair collision probability can be used for an
arbitrary fixed host, including hosts with mixed signs. -/
theorem weighted_error (w : Ω→ℝ) (hw : ∀ t, 0≤w t) (S T : Ω→Finset A)
    (sub : ∀ t, T t ⊆ S t) (single : ∀ t, (S t).card ≤ 1 → T t = S t)
    (v : A→ℝ) (unit : ∀ a, |v a|≤1) :
    |(∑ t, w t * ∑ a ∈ T t, v a) - ∑ t, w t * ∑ a ∈ S t, v a| ≤
      ∑ t, w t * ∑ a ∈ S t, ∑ b ∈ S t, (if a≠b then (1:ℝ) else 0) := by
  rw [← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro t _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw t)]
  exact mul_le_mul_of_nonneg_left (pointwise _ _ (sub t) (single t) v unit) (hw t)

/-- Under a uniform choice of exactly l rows from a population, the number
of choices containing all the specified distinct rows is a binomial coefficient. -/
theorem include_count (U K : Finset A) (hKU : K⊆U) (k : ℕ) (hK : K.card≤k) :
    ((U.powersetCard k).filter (fun s => K⊆s)).card = (U.card-K.card).choose (k-K.card) := by
  classical
  rw [← Finset.card_sdiff_of_subset hKU, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun s _ => s \ K)
  · intro s hs
    obtain ⟨⟨su,sc⟩,ks⟩ := (Finset.mem_filter.mp hs).imp_left Finset.mem_powersetCard.mp
    exact Finset.mem_powersetCard.mpr ⟨(fun a ha => Finset.mem_sdiff.mpr ⟨su (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩), by rw [Finset.card_sdiff_of_subset ks,sc]⟩
  · intro s hs t ht eq
    have h₁ := (Finset.mem_filter.mp hs).2
    have h₂ := (Finset.mem_filter.mp ht).2
    simpa [Finset.sdiff_union_of_subset h₁,Finset.sdiff_union_of_subset h₂] using congrArg (· ∪ K) eq
  · intro t ht
    obtain ⟨tu,tc⟩ := Finset.mem_powersetCard.mp ht
    have dj : Disjoint t K := Finset.disjoint_left.mpr (fun a ha => (Finset.mem_sdiff.mp (tu ha)).2)
    refine ⟨t ∪ K, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩, Finset.subset_union_right⟩,?_⟩
    · exact Finset.union_subset (tu.trans Finset.sdiff_subset) hKU
    · rw [Finset.card_union_of_disjoint dj,tc]; omega
    · ext a; have h : a ∈ t → a ∉ K := fun ha => (Finset.mem_sdiff.mp (tu ha)).2; simp [Finset.mem_sdiff]; tauto

end SparseLPN.Isolation
