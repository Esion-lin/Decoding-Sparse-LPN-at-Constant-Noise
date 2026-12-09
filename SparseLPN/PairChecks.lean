import Mathlib

namespace SparseLPN.PairChecks
open Finset
variable {I J G : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- An address chooses one entry in every list. Hosts are uniform on the full
product, so this model permits accidental repeated keys. -/
def key (a : I → J) : ((I × J) → G) →+ G where
  toFun H := ∑ i, H (i, a i)
  map_zero' := by simp
  map_add' H H' := by simp [Finset.sum_add_distrib]

omit [Fintype J] [DecidableEq J] [Fintype G] [DecidableEq G] in
theorem key_onto (a : I → J) (i₀ : I) : Function.Surjective (key (G:=G) a) := by
  intro g
  refine ⟨fun ij => if ij.1 = i₀ then g else 0, ?_⟩
  simp [key]

omit [Fintype J] [Fintype G] [DecidableEq G] in
theorem two_keys_onto {a b : I → J} (ne : a ≠ b) :
    Function.Surjective ((key (G:=G) a).prod (key b)) := by
  classical
  obtain ⟨i₀,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h; exact ne (funext h)
  rintro ⟨g,h⟩
  refine ⟨fun ij => if ij.1=i₀ then (if ij.2=a i₀ then g else h) else 0, ?_⟩
  apply Prod.ext <;> simp [key, hi.symm]

private theorem fiber_card {A B : Type*} [Fintype A] [Fintype B] [AddGroup A]
    [AddGroup B] [DecidableEq B] (f : A →+ B) (hf : Function.Surjective f) (v : B) :
    (univ.filter (fun h => f h = v)).card * Fintype.card B = Fintype.card A := by
  classical
  have he := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective hf v)
  change Nat.card {x : A // f x = v} = _ at he
  have hc := AddSubgroup.card_ker_mul_card_of_surjective hf
  rw [← he] at hc
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hc

theorem single_fiber (a : I → J) (i₀ : I) (g : G) :
    (univ.filter (fun H => key a H = g)).card * Fintype.card G =
      Fintype.card ((I × J) → G) := fiber_card _ (key_onto a i₀) g

theorem double_fiber {a b : I → J} (ne : a ≠ b) (g h : G) :
    (univ.filter (fun H => key a H = g ∧ key b H = h)).card *
      (Fintype.card G * Fintype.card G) = Fintype.card ((I × J) → G) := by
  simpa [Fintype.card_prod, Prod.ext_iff] using
    fiber_card _ (two_keys_onto (G:=G) ne) (g,h)

def hit (g : G) (H : (I × J) → G) (a : I → J) : ℝ := if key a H=g then 1 else 0

def hits (g : G) (H : (I × J) → G) : ℝ := ∑ a, hit g H a

noncomputable def mean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ := (∑ x, f x) / Fintype.card A

private theorem mean_sum {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    mean (fun x => ∑ i, f x i) = ∑ i, mean (fun x => f x i) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

theorem mean_hit (a : I → J) (i₀ : I) (g : G) :
    mean (fun H => hit g H a) = 1 / Fintype.card G := by
  have hc := single_fiber a i₀ g
  have hr : (((univ.filter (fun H => key a H = g)).card : ℕ) : ℝ) * Fintype.card G =
      Fintype.card ((I × J) → G) := by exact_mod_cast hc
  have posG : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have posH : (0:ℝ)<Fintype.card ((I × J) → G) := by exact_mod_cast Fintype.card_pos
  simp only [mean, hit, Finset.sum_boole]
  field_simp
  linarith

theorem mean_two_hits {a b : I → J} (ne : a≠b) (g : G) :
    mean (fun H => hit g H a * hit g H b) = 1 / (Fintype.card G:ℝ)^2 := by
  have hc := double_fiber ne g g
  have hr : (((univ.filter (fun H => key a H = g ∧ key b H = g)).card : ℕ) : ℝ) *
      ((Fintype.card G:ℝ)*(Fintype.card G:ℝ)) = Fintype.card ((I × J) → G) := by exact_mod_cast hc
  have posG : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have posH : (0:ℝ)<Fintype.card ((I × J) → G) := by exact_mod_cast Fintype.card_pos
  have eq (H : (I × J) → G) : hit g H a * hit g H b =
      if key a H = g ∧ key b H = g then 1 else 0 := by
    unfold hit; split_ifs <;> simp_all
  simp only [mean, eq, Finset.sum_boole]
  field_simp
  nlinarith

/-- The two moments hold at the actual critical density, including coincident
entry values in distinct slots. -/
theorem critical_moments (i₀ : I) (g : G) (density : Fintype.card (I → J) = Fintype.card G) :
    mean (hits (I:=I) (J:=J) g) = 1 ∧
    mean (fun H => (hits (I:=I) (J:=J) g H)^2) = 2 - 1 / Fintype.card G := by
  classical
  have posG : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  constructor
  · unfold hits
    rw [mean_sum]
    simp [mean_hit _ i₀, density, ne_of_gt posG]
  · have expand (H : (I × J) → G) : (hits g H)^2 = ∑ a, ∑ b, hit g H a * hit g H b := by
      simp [hits, pow_two, sum_mul, mul_sum]
      rw [Finset.sum_comm]
    have diag (a b : I → J) : mean (fun H => hit g H a * hit g H b) =
        (if a=b then (1 / (Fintype.card G:ℝ) - 1 / (Fintype.card G:ℝ)^2) else 0) +
        1 / (Fintype.card G:ℝ)^2 := by
      by_cases h : a=b
      · subst b
        have idemp (H : (I × J) → G) : hit g H a * hit g H a = hit g H a := by
          unfold hit; split_ifs <;> norm_num
        simp [idemp, mean_hit _ i₀]
      · simp [h, mean_two_hits h]
    simp_rw [expand, mean_sum, diag]
    simp [sum_add_distrib, density]
    field_simp
    ring


theorem critical_hit_probability (i₀ : I) (g : G) (density : Fintype.card (I → J) = Fintype.card G) :
    1/2 ≤ mean (fun H => if hits (I:=I) (J:=J) g H = 0 then 0 else 1) := by
  classical
  obtain ⟨h₁,h₂⟩ := critical_moments i₀ g density
  have hp : 0 < (Fintype.card ((I × J) → G):ℝ) := by exact_mod_cast Fintype.card_pos
  have hpoint (H : (I × J) → G) : 4*hits g H - (hits g H)^2 ≤
      4*(if hits g H=0 then 0 else 1 : ℝ) := by
    split_ifs with hz
    · simp [hz]
    · nlinarith [sq_nonneg (hits g H-2)]
  have h := Finset.sum_le_sum (s:=univ) (fun H _ => hpoint H)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  unfold mean at *
  have h₁' := (div_eq_iff (ne_of_gt hp)).mp h₁
  have h₂' := (div_eq_iff (ne_of_gt hp)).mp h₂
  apply (le_div_iff₀ hp).mpr
  have hx : 0 ≤ 1/(Fintype.card G:ℝ) := by positivity
  nlinarith [mul_nonneg hx hp.le]

end SparseLPN.PairChecks
