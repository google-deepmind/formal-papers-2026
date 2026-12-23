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

public import Papers.arxiv_2611_05981.WitnessHeavy
import Mathlib.Tactic.FieldSimp

/-!
# Bounding the exceptional pool by a geometric tail
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}

theorem triple_eq (k : ℕ) (W : Finset (Fin n)) (a : ℝ) (s : Scope n k) :
    triple W a s.val = ∑ j ∈ range (k + 1),
      if (s.val ∩ W).card = j + 3 then a ^ (j + 3) else 0 := by
  have hc := card_le_card (inter_subset_left (s₁ := s.val) (s₂ := W))
  have hs := (mem_powersetCard.mp s.property).2
  by_cases h : 3 ≤ (s.val ∩ W).card
  · rw [sum_eq_single_of_mem ((s.val ∩ W).card - 3) (mem_range.mpr (by omega)), triple,
      ite_eq_left h, Nat.sub_add_cancel h, ite_eq_left rfl]
    intro j _ hj
    exact ite_eq_right (by omega)
  · rw [triple, ite_eq_right h]
    exact (sum_eq_zero fun j _ ↦ ite_eq_right (by omega)).symm

theorem triple_sum (hn : 0 < n) (hkn : k ≤ n) (W : Finset (Fin n)) {a : ℝ}
    (ha : 0 ≤ a) (hl : a * ((k : ℝ) * W.card / n) ≤ 1 / 2) :
    (∑ s : Scope n k, triple W a s.val) / (n.choose k : ℝ) ≤
      2 * (a * ((k : ℝ) * W.card / n)) ^ 3 := by
  let p := (k : ℝ) * W.card / n
  have hp : 0 ≤ p := by unfold p; positivity
  have hg : ∑ j ∈ range (k + 1), (a * p) ^ j ≤ 2 := by
    simpa using Obstruction.geometric (B := 1) zero_le_one
      (mul_nonneg ha hp) (by rwa [one_mul]) k
  simp only [triple_eq k W a]
  rw [sum_comm, sum_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right (Excess.hit_prob hn hkn (j + 3) W)
    (pow_nonneg ha _)).trans_eq ?_
  change p ^ (j + 3) * a ^ (j + 3) = (a * p) ^ j * (a * p) ^ 3
  rw [← pow_add, mul_pow, mul_comm]

/-- Total tilted intensity of exceptional clauses. -/
@[expose] def surcharge (k m : ℕ) (x : Assignment n) (W : Finset (Fin n)) (T : ℝ) :=
  ∑ c : RandomClause n k, intensity m x c * extra x W T c

theorem surcharge_nonneg (k m : ℕ) (x : Assignment n) (W : Finset (Fin n)) (T : ℝ) :
    0 ≤ surcharge k m x W T :=
  sum_nonneg fun _ _ ↦ mul_nonneg (intensity_nonneg ..) (extra_nonneg ..)

theorem surcharge_bound (hk : 0 < k) (h : k ≤ n) (m : ℕ) (x : Assignment n)
    (hl : 2 * exp (2 * T) * ((k : ℝ) * W.card / n) ≤ 1 / 2) :
    surcharge k m x W T ≤ rate n k m * (n / (k : ℝ)) *
      (2 * (2 * exp (2 * T) * ((k : ℝ) * W.card / n)) ^ 3) := by
  have hn := hk.trans_le h
  have hc := Nat.choose_pos h
  have hp : 0 < (2 : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hk.ne')
  have hu : unitRate n k m * (n.choose k : ℝ) = rate n k m * (n / (k : ℝ)) := by
    rw [unitRate, rate, CoreLaw.rate_value]
    field_simp
  have hs := (div_le_iff₀ (Nat.cast_pos.mpr hc)).mp (triple_sum hn h W (by positivity) hl)
  rw [surcharge, Fintype.sum_sigma, ← hu]
  refine (sum_le_sum fun s _ ↦ extra_scope m x W T s).trans ?_
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs.trans_eq (mul_comm _ _)) (unit_nonneg ..)

end

end

end Papers.arxiv_2611_05981.Witness
