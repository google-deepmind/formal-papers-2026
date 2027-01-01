/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2608_08616.CostedLoop

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact indexed draws from independent unbiased bits

Generate a word of length ceil(log₂ m), retrying if its value is outside the first
m indices. The step counter in this refinement counts requested random bits.
All unsuccessful words contribute their full lengths. The law holds for arbitrary
nonnegative continuations, in particular when the number of later draws depends on
the returned index.
-/

public section

open Finset
open scoped ENNReal

namespace Papers.arxiv_2608_08616

/-- Build a word low bits first, drawing one independent bit for each position. -/
@[expose] noncomputable def bitWord : ℕ → CostedPMF ℕ
  | 0 => costPure 0
  | l + 1 => costBind (bitWord l) fun x =>
    costMap 0 (fun b => if b then 2 ^ l + x else x) fairBit

lemma bitWord_bits (a b : ℝ≥0∞) (l : ℕ) :
    costExp a b (bitWord l) (fun _ => 0) = b * l := by
  induction l with
  | zero => simp [bitWord, costExp_costPure]
  | succ l ih =>
    simp only [bitWord, costExp_costBind, costExp_costMap, Nat.cast_zero, mul_zero, zero_add,
      costExp_fairBit, add_zero]
    rw [costExp_const, ih, Nat.cast_succ, mul_add, mul_one]

lemma bitWord_uniform (l : ℕ) (g : ℕ → ℝ≥0∞) :
    costExp 0 0 (bitWord l) g =
      ((2 ^ l : ℕ) : ℝ≥0∞)⁻¹ * ∑ i ∈ range (2 ^ l), g i := by
  induction l generalizing g with
  | zero => simp [bitWord, costExp_costPure]
  | succ l ih =>
    simp only [bitWord, costExp_costBind, costExp_costMap, zero_mul, zero_add, costExp_fairBit,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih, ← Finset.mul_sum, Finset.sum_add_distrib, pow_succ', two_mul, Finset.sum_range_add]
    rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    ring

/-- Size of the binary range used for one attempt. -/
@[expose] def binaryRange (m : ℕ) : ℕ := 2 ^ Nat.clog 2 m

lemma binaryRange_bounds {m : ℕ} (hm : 0 < m) :
    m ≤ binaryRange m ∧ binaryRange m ≤ 2 * m := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  by_cases h : 1 < m
  · have hp := Nat.pow_pred_clog_lt_self 2 h
    rw [binaryRange]
    cases hc : Nat.clog 2 m with
    | zero => rw [pow_zero]; omega
    | succ k =>
      rw [hc, Nat.pred_succ] at hp
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ hp.le
  · have he : m = 1 := by omega
    simp [he, binaryRange]

section Indexed

variable (α : Type*) [Fintype α]

/-- Read an index, rejecting precisely the unused suffix of the binary range. -/
@[expose] noncomputable def indexTrial : CostedPMF (Option α) :=
  costMap 0 (fun x => if h : x < Fintype.card α then some ((Fintype.equivFin α).symm ⟨x, h⟩)
    else none) (bitWord (Nat.clog 2 (Fintype.card α)))

lemma indexTrial_law (g : α → ℝ≥0∞) :
    costExp 0 0 (indexTrial α) (fun o => o.elim 0 g) =
      (binaryRange (Fintype.card α) : ℝ≥0∞)⁻¹ * ∑ x, g x := by
  let m := Fintype.card α
  let f := fun x => if h : x < m then g ((Fintype.equivFin α).symm ⟨x, h⟩) else 0
  have hsub : range m ⊆ range (2 ^ Nat.clog 2 m) := range_mono (Nat.le_pow_clog (by decide) m)
  have hsum : ∑ x ∈ range (2 ^ Nat.clog 2 m), f x = ∑ x, g x := by
    rw [← (Fintype.equivFin α).symm.sum_comp g, sum_fin_eq_sum_range]
    refine (sum_subset hsub ?_).symm
    intro x _ hx
    exact dite_eq_right (mt mem_range.mpr hx)
  rw [indexTrial, costExp_costMap, zero_mul, zero_add, bitWord_uniform]
  congr 1
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
  dsimp only [f, m]
  split <;> rfl

lemma indexTrial_success :
    trialSuccess (indexTrial α) =
      (binaryRange (Fintype.card α) : ℝ≥0∞)⁻¹ * Fintype.card α := by
  rw [trialSuccess, indexTrial_law, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

variable [Nonempty α]

lemma indexTrial_half : (1 : ℝ≥0∞) / 2 ≤ trialSuccess (indexTrial α) := by
  let m := Fintype.card α
  have hm : 0 < m := Fintype.card_pos
  have h := binaryRange_bounds hm
  have hpos : 0 < (binaryRange m : ℝ≥0∞) := Nat.cast_pos.mpr (hm.trans_le h.1)
  rw [indexTrial_success, ENNReal.div_le_iff two_ne_zero ENNReal.ofNat_ne_top,
    mul_assoc, mul_comm (Fintype.card α : ℝ≥0∞)]
  refine le_trans (le_of_eq (ENNReal.inv_mul_cancel hpos.ne' (ENNReal.natCast_ne_top _)).symm)
    (mul_le_mul' le_rfl ?_)
  exact_mod_cast h.2

lemma indexTrial_pos : trialSuccess (indexTrial α) ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (ENNReal.half_pos one_ne_zero) (indexTrial_half α))

/-- Uniform indexed draw implemented using only fair bits. -/
@[expose] noncomputable def drawFromBits : CostedPMF α :=
  rejectLoop (Classical.choice inferInstance) (indexTrial α)

lemma drawFromBits_law (g : α → ℝ≥0∞) :
    costExp 0 0 (drawFromBits α) g = ∑' x, uniformPMF α x * g x := by
  have hm : 0 < binaryRange (Fintype.card α) := lt_of_lt_of_le Fintype.card_pos
    (binaryRange_bounds Fintype.card_pos).1
  rw [drawFromBits, costExp_rejectLoop _ _ _ (indexTrial_pos α), indexTrial_law,
    indexTrial_success, ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr
      (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hm.ne'))]
  simp only [uniformPMF_apply, tsum_fintype, ← Finset.mul_sum, ENNReal.div_eq_inv_mul]

/-- Erasing the bit counter gives precisely the indexed uniform primitive. -/
theorem drawFromBits_uniform : (drawFromBits α).map CostedOutcome.val = uniformPMF α := by
  classical
  refine PMF.ext fun x => ?_
  have h := drawFromBits_law α (fun y => if x = y then 1 else 0)
  rw [PMF.map_apply]
  simpa only [costExp, zero_mul, zero_add, mul_ite, mul_one, mul_zero, tsum_ite_eq'] using h

/-- Expected number of unbiased bits consumed by one draw, with all retries. -/
@[expose] noncomputable def indexBitCost : ℝ≥0∞ :=
  (Nat.clog 2 (Fintype.card α) : ℝ≥0∞) / trialSuccess (indexTrial α)

lemma indexBitCost_le :
    indexBitCost α ≤ 2 * (Nat.clog 2 (Fintype.card α) : ℝ≥0∞) := by
  rw [indexBitCost, ENNReal.div_le_iff (indexTrial_pos α)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (trialSuccess_le_one _)), mul_comm 2, mul_assoc]
  refine le_trans (le_of_eq (mul_one _).symm) (mul_le_mul' le_rfl ?_)
  simpa only [one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] using
    mul_le_mul' (le_refl (2 : ℝ≥0∞)) (indexTrial_half α)

lemma drawFromBits_cost (a b : ℝ≥0∞) :
    costExp a b (drawFromBits α) (fun _ => 0) = b * indexBitCost α := by
  have h0 : (fun o : Option α => o.elim (0 : ℝ≥0∞) fun _ => 0) = fun _ => 0 := by
    funext o
    cases o <;> rfl
  rw [drawFromBits, costExp_rejectLoop _ _ _ (indexTrial_pos α), h0, indexTrial,
    costExp_costMap, Nat.cast_zero, mul_zero, zero_add, bitWord_bits, indexBitCost, indexTrial,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ac_rfl

/-- Joint expectation against an arbitrary continuation, charging one step per bit. -/
theorem costExp_drawFromBits (a b : ℝ≥0∞) (g : α → ℝ≥0∞) :
    costExp a b (drawFromBits α) g =
      b * indexBitCost α + ∑' x, uniformPMF α x * g x := by
  simpa only [zero_add, drawFromBits_cost, drawFromBits_law] using
    costExp_add a b (drawFromBits α) (fun _ => 0) g

/-- Quantitative version of exact finite sampling for every nonempty indexed domain.
The implementation uses no constraint queries, and even a singleton needs no bits. -/
theorem drawFromBits_spec :
    HasFiniteCost (drawFromBits α) ∧ pmfExpQueries (drawFromBits α) = 0 ∧
      pmfExpSteps (drawFromBits α) ≤ 2 * (Nat.clog 2 (Fintype.card α) : ℝ) := by
  have hq : costExp 1 0 (drawFromBits α) (fun _ => 0) = 0 := by
    rw [drawFromBits_cost, zero_mul]
  have ht : costExp 0 1 (drawFromBits α) (fun _ => 0) ≤
      ENNReal.ofReal (2 * (Nat.clog 2 (Fintype.card α) : ℝ)) := by
    rw [drawFromBits_cost, one_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast]
    exact indexBitCost_le α
  have hf : HasFiniteCost (drawFromBits α) := hasFiniteCost_of_costExp
    (by rw [hq]; exact ENNReal.zero_ne_top) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht)
  refine ⟨hf, ?_, pmfExpSteps_le_of_costExp_le (by positivity) ht⟩
  rw [hf.costExp_queries] at hq
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hq) (pmfExpQueries_nonneg _)

end Indexed

end Papers.arxiv_2608_08616
