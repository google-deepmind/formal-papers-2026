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

public import Papers.arxiv_2611_05981.WitnessTables
import Mathlib.Tactic.Ring

/-!
# Weight of words penalized for missing symbols
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

variable {A B : Type} [Fintype A] [Fintype B]
  {u t ξ ρ : ℝ} {j l r : ℕ}

/-- A zero entry of a count vector incurs one factor of ξ. -/
@[expose] def penalty (ξ : ℝ) (d : A → ℕ) := ∏ i, if d i = 0 then ξ else 1

theorem penalty_eq (ξ : ℝ) (d : A → ℕ) :
    penalty ξ d = ξ ^ (univ.filter fun i ↦ d i = 0).card := by
  rw [penalty, ← prod_filter, prod_const]

theorem penalty_probe (hx : 0 ≤ ξ) (hy : ξ ≤ 1) :
    Probe (penalty (A := A) ξ) := by
  refine ⟨fun d ↦ prod_nonneg fun _ _ ↦ ite_nonneg hx zero_le_one, 1, fun d ↦ ?_⟩
  rw [penalty_eq]
  exact pow_le_one₀ hx hy

/-- Mark one occurrence of a symbol. -/
@[expose] def tick [DecidableEq A] (i : A) : A → ℕ := fun j ↦ if j = i then 1 else 0

theorem read_tick [DecidableEq A] (d : A → ℕ) : read tick d = d := by
  funext i
  simp [read, tick]

theorem cell_series (u ξ : ℝ) :
    HasSum (fun j : ℕ ↦ u ^ j / j.factorial * if j = 0 then ξ else 1) (exp u - 1 + ξ) := by
  have ht := (NormedSpace.expSeries_div_hasSum_exp u).add
    (hasSum_ite_eq (0 : ℕ) (ξ - 1))
  rw [← Real.exp_eq_exp_ℝ, show exp u + (ξ - 1) = exp u - 1 + ξ by ring] at ht
  refine ht.congr_fun fun j ↦ ?_
  by_cases h : j = 0
  · subst j
    simp
  · simp [h]

theorem alphabet [DecidableEq A] (hu : 0 ≤ u) (hx : 0 ≤ ξ) (hy : ξ ≤ 1) :
    series (fun _ : A ↦ u) tick (penalty ξ) 0 = (exp u - 1 + ξ) ^ Fintype.card A := by
  have ht := table_series (fun _ : A ↦ hu) tick (penalty_probe hx hy) 0
  have hs := prod_series (fun _ : A ↦ fun j : ℕ ↦ mul_nonneg
    (div_nonneg (pow_nonneg hu j) (Nat.cast_nonneg j.factorial))
    (ite_nonneg (p := j = 0) hx zero_le_one)) (fun _ ↦ cell_series u ξ)
  rw [prod_const, card_univ] at hs
  refine ht.unique (hs.congr_fun fun d ↦ ?_)
  rw [zero_add, read_tick, factorial, penalty, prod_mul_distrib]

/-- Sum of the penalties of all length-j words on A. -/
@[expose] def words (A : Type) [Fintype A] [DecidableEq A] (ξ : ℝ) (j : ℕ) :=
  ∑ x : Fin j → A, penalty ξ (∑ i, tick (x i))

theorem words_nonneg (A : Type) [Fintype A] [DecidableEq A] (hx : 0 ≤ ξ) (j : ℕ) :
    0 ≤ words A ξ j :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ ite_nonneg hx zero_le_one

theorem words_coeff [DecidableEq A] (u ξ : ℝ) (j : ℕ) :
    coeff (fun _ : A ↦ u) tick (penalty ξ) j 0 = u ^ j / j.factorial * words A ξ j := by
  simp only [coeff, applyShifts, tsum_fintype, zero_add, tupleWeight_eq, prod_const,
    card_fin, words, shift, mul_sum]

theorem words_le (A : Type) [Fintype A] [DecidableEq A] (hu : 0 ≤ u) (hx : 0 ≤ ξ)
    (hy : ξ ≤ 1) (j : ℕ) :
    u ^ j / j.factorial * words A ξ j ≤ (exp u - 1 + ξ) ^ Fintype.card A := by
  have h := series_coeff (fun _ : A ↦ hu) tick (penalty_probe hx hy) 0
  rw [alphabet hu hx hy] at h
  simp only [words_coeff] at h
  exact (h.summable.le_tsum j
    (fun _ _ ↦ mul_nonneg (by positivity) (words_nonneg _ hx _))).trans_eq h.tsum_eq

end

end

end Papers.arxiv_2611_05981.Witness
