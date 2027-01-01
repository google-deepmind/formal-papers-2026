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

public import Papers.arxiv_2611_05981.WitnessChance
public import Papers.arxiv_2611_05981.CorePlanted
public import Papers.arxiv_2611_05981.NeighborhoodCoding
public import Papers.arxiv_2611_05981.WitnessConstraints
public import Papers.arxiv_2611_05981.ExcessScopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Exact intensities of planted forcing clauses
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}

open CoreLaw

/-- Poisson rate of one allowed sign pattern on a single given scope. -/
@[expose] def unitRate (n k m : ℕ) :=
  m / ((n.choose k : ℝ) * ((2 : ℝ) ^ k - 1))

/-- Signed clause intensities in the planted experiment of Section 8. -/
@[expose] def intensity (m : ℕ) (x : Assignment n) (c : RandomClause n k) :=
  if (sat (drawClause c) x).Nonempty then unitRate n k m else 0

/-- Forcing intensity per variable. -/
@[expose] def rate (n k m : ℕ) : ℝ := plantRate n k m

/-- Mean number of occurrences for one ordered pair of different variables,
given the size of the enlarged set W. -/
@[expose] def entryRate (k m : ℕ) (W : Finset (Fin n)) :=
  ((n - W.card).choose (k - 2) : ℝ) * unitRate n k m

theorem unit_nonneg (n k m : ℕ) : 0 ≤ unitRate n k m :=
  div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))

theorem intensity_nonneg (m : ℕ) (x : Assignment n) (c : RandomClause n k) :
    0 ≤ intensity m x c := ite_nonneg (unit_nonneg ..) le_rfl

theorem intensity_eq (hk : 0 < k) (h : k ≤ n) (m : ℕ) (x : Assignment n)
    (c : RandomClause n k) :
    intensity m x c = m * plantWeight h x c := by
  have hp : 0 < (2 : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hk.ne')
  have hc := Nat.choose_pos h
  have ha := accept_pos hk
  simp only [intensity, unitRate, plantWeight, LocalRepair.Row.uniform_weight,
    card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  split
  · field_simp
  · simp

theorem total (hk : 0 < k) (h : k ≤ n) (m : ℕ) (x : Assignment n) :
    ∑ c : RandomClause n k, intensity m x c = m := by
  simp only [intensity_eq hk h, ← mul_sum, sum_plantWeight hk h, mul_one]

theorem unit_rate (hk : 0 < k) (h : k ≤ n) (m : ℕ) :
    ((n - 1).choose (k - 1) : ℝ) * unitRate n k m = rate n k m := by
  have he : (n.choose k : ℝ) * k = n * ((n - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast (show n.choose k * k = n * (n - 1).choose (k - 1) by
      simpa using Nat.choose_mul (n := n) (show 1 ≤ k by omega))
  have hp : 0 < (2 : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hk.ne')
  have hc := Nat.choose_pos h
  have hn := hk.trans_le h
  rw [unitRate, rate, rate_value]
  field_simp
  linear_combination -(m : ℝ) * he

theorem forcing (hk : 0 < k) (h : k ≤ n) (m : ℕ) (x : Assignment n) (v : Fin n) :
    ∑ c : RandomClause n k with Forces (drawClause c) x v, intensity m x c = rate n k m := by
  have hc : #{c : RandomClause n k | Forces (drawClause c) x v} = (n - 1).choose (k - 1) := by
    rw [← Fintype.card_subtype]
    exact LocalRepair.rowClause_card hk x v
  rw [← unit_rate hk h, ← hc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hi ↦ ?_
  rw [intensity, show sat (drawClause c) x = {v} from (mem_filter.mp hi).2,
    ite_eq_left (singleton_nonempty _)]

end

end

end Papers.arxiv_2611_05981.Witness
