module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.RepairLocalLimit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bounding the expected proportion of roots charged to marked clauses
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open Augmentation ConnectEvents ProbabilityTheory

/-- An average lost fraction can be charged to occurrences with real weights.
Only the total insertion rate needs to be small. -/
theorem charged_fraction (hkn : k ≤ n) (m : ℕ) (hn : 0 < (n : ℝ))
    (g : Multiset (RandomClause n k) → ℝ) (hg : ∀ S, g S ∈ Set.Icc (0 : ℝ) n)
    (f : Multiset (RandomClause n k) → RandomClause n k → ℝ)
    (hf : ∀ (j : ℕ) (d : FormulaDraw n k j), g (bag d) ≤ ∑ i, f (bag d) (d i))
    (hi : ∀ S, m * (∑ c, clauseWeight hkn c * f ({c} + S) c) ≤ (n : ℝ) / 32) :
    poissonMass (clauseWeight hkn) (fun S ↦ g S / n) m ≤ 1 / 32 := by
  let G (r : ℕ) (S : Multiset (RandomClause n k)) :=
    if r = 0 then (1 : ℝ) else if r = 1 then g S / n else 0
  let A (r : ℕ) (S : Multiset (RandomClause n k)) (c : RandomClause n k) :=
    if r = 0 then f S c / n else 0
  have hG (r S) : G r S ∈ Set.Icc (0 : ℝ) 1 := by
    have hp := div_nonneg (hg S).1 hn.le
    have hu := (div_le_one hn).mpr (hg S).2
    unfold G
    split_ifs <;> simp [hp, hu]
  have hm (r l : ℕ) (d : FormulaDraw n k l) :
      (r + 1 : ℝ) * G (r + 1) (bag d) ≤ ∑ i, A r (bag d) (d i) := by
    cases r
    · simpa [G, A, sum_div] using div_le_div_of_nonneg_right (hf l d) hn.le
    · simp [G, A]
  have hins (r S) :
      (m : ℝ) * (∑ c, clauseWeight hkn c * A r ({c} + S) c) ≤ 1 / 32 * G r S := by
    cases r
    · simp only [A, G, ↓reduceIte, ← mul_div_assoc, ← sum_div, mul_one]
      rw [div_le_iff₀ hn]
      exact (hi S).trans_eq (by ring)
    · simp only [A, Nat.succ_ne_zero, ↓reduceIte, mul_zero, sum_const_zero]
      exact mul_nonneg (by norm_num) (hG _ _).1
  simpa only [Nat.factorial_one, Nat.cast_one, div_one, pow_one, G, one_ne_zero, ↓reduceIte]
    using poisson_deletion_tail (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
      (by norm_num : (0 : ℝ) ≤ 1 / 32) G hG A hm hins 1

private theorem mass_one (hkn : k ≤ n) (m : ℕ) :
    poissonMass (clauseWeight hkn) (fun _ ↦ 1) m = 1 := by
  have he (j : ℕ) : fixedMass (clauseWeight hkn) (fun _ ↦ 1) j = 1 := by
    simp only [fixedMass, mul_one]
    rw [← Fintype.prod_sum (fun _ : Fin j ↦ clauseWeight hkn)]
    simp [sum_clauseWeight]
  simp only [poissonMass, he, mul_one, poissonMeasure_real_singleton]
  exact (hasSum_one_poissonMeasure m).tsum_eq

private theorem mass_div (hkn : k ≤ n) (m : ℕ) (g : Multiset (RandomClause n k) → ℝ) :
    poissonMass (clauseWeight hkn) (fun S ↦ g S / n) m =
      poissonMass (clauseWeight hkn) g m / n := by
  simp only [poissonMass, fixedMass, ← mul_div_assoc, ← sum_div, tsum_div_const]

/-- Bound the expected number of good roots by charging the remaining roots
to a rare global event, local obstructions and irregular neighborhoods. -/
theorem mean_of_charges (hkn : k ≤ n) (m : ℕ) (hn : 0 < (n : ℝ))
    (a b c d : Multiset (RandomClause n k) → ℝ)
    (ha : ∀ S, a S ∈ Set.Icc (0 : ℝ) n) (hb : ∀ S, b S ∈ Set.Icc (0 : ℝ) n)
    (hc : ∀ S, c S ∈ Set.Icc (0 : ℝ) n) (hd : ∀ S, d S ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ S, (n : ℝ) ≤ a S + b S + c S + d S * n)
    (hr : poissonMass (clauseWeight hkn) b m ≤ (n : ℝ) / 32)
    (hl : poissonMass (clauseWeight hkn) (fun S ↦ c S / n) m ≤ 1 / 32)
    (ht : poissonMass (clauseWeight hkn) d m ≤ 1 / 32) :
    7 * (n : ℝ) / 8 ≤ poissonMass (clauseWeight hkn) a m := by
  let G (i : Bool × Bool) : Multiset (RandomClause n k) → ℝ :=
    if i.1 then (if i.2 then fun S ↦ a S / n else fun S ↦ b S / n)
    else (if i.2 then fun S ↦ c S / n else d)
  have norm {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) n) : x / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hx.1 hn.le, (div_le_one hn).mpr hx.2⟩
  have hG (i S) : G i S ∈ Set.Icc (0 : ℝ) 1 := by
    unfold G
    split_ifs
    exacts [norm (ha _), norm (hb _), norm (hc _), hd _]
  have hsum (S) : 1 ≤ ∑ i, G i S := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, G, ↓reduceIte, Bool.false_eq_true]
    have hh := (le_div_iff₀ hn).mpr ((one_mul (n : ℝ)).le.trans (h S))
    rw [add_div, add_div, add_div, mul_div_cancel_right₀ _ hn.ne'] at hh
    linarith only [hh]
  have hp := poissonMass_union hkn m (F := fun _ ↦ 1) (by simp) hG hsum
  simp only [mass_one, Fintype.sum_prod_type, Fintype.sum_bool, G, ↓reduceIte,
    Bool.false_eq_true, mass_div] at hp
  rw [mass_div] at hl
  have hr' := div_le_div_of_nonneg_right hr hn.le
  rw [div_right_comm, div_self hn.ne'] at hr'
  have ht' : 7 / 8 ≤ poissonMass (clauseWeight hkn) a m / n := by
    linarith only [hp, ht, hr', hl]
  exact (show 7 * (n : ℝ) / 8 = 7 / 8 * n by ring).le.trans ((le_div_iff₀ hn).mp ht')

end

end

end Papers.arxiv_2611_05981.LocalRepair
