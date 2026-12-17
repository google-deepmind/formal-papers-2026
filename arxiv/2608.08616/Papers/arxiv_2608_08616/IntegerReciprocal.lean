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

public import Papers.arxiv_2608_08616.IntegerProduct

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 3 with signed integers and operand-dependent costs

The pair `(a, p)` stores the running sum and product. We pay for the zero test, and
on a nonzero result we reserve space in the time budget for multiplication and addition
before updating either register.

The proof of the bit-complexity estimate in Section 5.3 uses the fact that a nonzero
integer has magnitude at least one. Both the continuation indicator and the absolute
value are bounded by its square. The input second moment is at most `1/10`, so a
potential linear in the magnitudes of the registers pays for the digit operations.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_08616

lemma costExp_secondMoment {μ : CostedPMF ℝ} (h : HasFiniteMoments μ) :
    costExp 0 0 μ (fun x => ENNReal.ofReal (x ^ 2)) =
      ENNReal.ofReal (pmfSecondMoment μ) := by
  rw [pmfSecondMoment, pmfExp, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    h.summable_sq]
  refine tsum_congr fun z => ?_
  simp only [zero_mul, zero_add, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (μ.apply_ne_top z)]

lemma QuerySimulation.square {ν : CostedPMF ℤ} {μ : CostedPMF ℝ}
    (h : QuerySimulation Int.cast ν μ) (hf : HasFiniteMoments μ) :
    costExp 0 0 ν (fun y => (y.natAbs : ℝ≥0∞) ^ 2) =
      ENNReal.ofReal (pmfSecondMoment μ) := by
  rw [← costExp_secondMoment hf, ← h.law]
  refine costExp_congr _ _ _ fun y => ?_
  have he : (y.natAbs : ℝ) = |(y : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _), he, sq_abs]

namespace IntRecip

/-- A zero stops the loop. A nonzero multiplies the product and adds it once. -/
@[expose] def next (s : ℤ × ℤ) (y : ℤ) : ℤ ⊕ (ℤ × ℤ) :=
  if y = 0 then Sum.inl s.1 else
    let p := s.2 * y
    Sum.inr (s.1 + p, p)

/-- The fresh product has at most the sum of the two input widths. This allows
reserving the addition cost before evaluating the product. -/
@[expose] def charge (s : ℤ × ℤ) (y : ℤ) : ℕ :=
  if y = 0 then 1 else
    1 + intWidth s.2 * intWidth y + intWidth s.1 + (intWidth s.2 + intWidth y)

/-- The body used for analyzing completed runs. -/
@[expose] noncomputable def step (ν : CostedPMF ℤ) (s : ℤ × ℤ) :
    CostedPMF (ℤ ⊕ (ℤ × ℤ)) :=
  costBind ν fun y => addCost 0 (charge s y) (costPure (next s y))

lemma step_pos (ν : CostedPMF ℤ) (s : ℤ × ℤ) (z : CostedOutcome (ℤ ⊕ (ℤ × ℤ)))
    (hz : z ∈ (step ν s).support) : 0 < z.steps := by
  obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  simp only [addCost, costPure, PMF.pure_map, PMF.mem_support_pure_iff, zero_add] at hy
  subst z
  simp only [charge]
  split_ifs <;> omega

/-- Interpretation of the two integer registers in the moment calculation. -/
@[expose] def readState (s : ℤ × ℤ) : RecipPair := ⟨s.1, s.2⟩

lemma step_sim {ν : CostedPMF ℤ} {μ : CostedPMF ℝ} (h : QuerySimulation Int.cast ν μ)
    (s : ℤ × ℤ) :
    QuerySimulation (Sum.map Int.cast readState) (step ν s) (recipStep μ (readState s)) := by
  unfold step recipStep
  refine h.transform _ _ _ _ fun y => ?_
  by_cases hy : y = 0 <;> simp [next, readState, hy]

private lemma charge_le (s : ℤ × ℤ) (y : ℤ) (hy : y ≠ 0) :
    charge s y + (2 + (s.1 + s.2 * y).natAbs + (s.2 * y).natAbs) ≤
      1 + (1 + s.1.natAbs + s.2.natAbs) * (10 * y.natAbs ^ 2) := by
  have h₁ : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy
  have h₂ : y.natAbs ≤ y.natAbs ^ 2 := Nat.le_self_pow (by decide) _
  have h₃ := Int.natAbs_add_le s.1 (s.2 * y)
  rw [Int.natAbs_mul] at h₃ ⊢
  rw [charge, ite_eq_right hy]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.mul_le_mul (intWidth_le _) (intWidth_le _))) (intWidth_le _))
    (Nat.add_le_add (intWidth_le _) (intWidth_le _))) le_rfl).trans ?_
  nlinarith [Nat.mul_le_mul_left s.1.natAbs (h₁.trans h₂),
    Nat.mul_le_mul_left s.2.natAbs h₁, Nat.mul_le_mul_left s.2.natAbs h₂,
    Nat.zero_le (s.1.natAbs * y.natAbs ^ 2), Nat.zero_le (s.2.natAbs * y.natAbs ^ 2)]

private lemma step_bound (C : ℝ≥0∞) (s : ℤ × ℤ) (y : ℤ) :
    (charge s y : ℝ≥0∞) + Sum.elim (fun _ => 0)
      (fun r => 2 * C + (2 + r.1.natAbs + r.2.natAbs)) (next s y) ≤
    1 + (C + (1 + s.1.natAbs + s.2.natAbs)) * (10 * (y.natAbs : ℝ≥0∞) ^ 2) := by
  by_cases hy : y = 0
  · subst y
    simp [next, charge]
  · rw [next, ite_eq_right hy, Sum.elim_inr]
    have hc : (charge s y : ℝ≥0∞) + (2 + (s.1 + s.2 * y).natAbs + (s.2 * y).natAbs) ≤
        1 + (1 + (s.1.natAbs : ℝ≥0∞) + s.2.natAbs) * (10 * (y.natAbs : ℝ≥0∞) ^ 2) := by
      exact_mod_cast charge_le s y hy
    have hh : (2 : ℝ≥0∞) ≤ 10 * (y.natAbs : ℝ≥0∞) ^ 2 := by
      have h₁ : 1 ≤ y.natAbs := Int.natAbs_pos.mpr hy
      exact_mod_cast (show 2 ≤ 10 * y.natAbs ^ 2 by nlinarith)
    calc
      _ = C * 2 + (charge s y +
          (2 + ((s.1 + s.2 * y).natAbs : ℝ≥0∞) + (s.2 * y).natAbs)) := by ring
      _ ≤ _ := (add_le_add (mul_le_mul_right hh C) hc).trans (le_of_eq (by ring))

private lemma loop_work (ν : CostedPMF ℤ) (ht : ∀ s, LoopTerminates (step ν) s)
    (h₂ : 10 * costExp 0 0 ν (fun y => (y.natAbs : ℝ≥0∞) ^ 2) ≤ 1) (s : ℤ × ℤ) :
    work (loopPMF 1 (step ν) s) ≤ 2 * work ν + (2 + s.1.natAbs + s.2.natAbs) := by
  refine costExp_loopPMF_le 0 1 1 (G := fun r => 2 * work ν + (2 + r.1.natAbs + r.2.natAbs))
    (fun r => ?_) (ht s)
  rw [step, costExp_costBind]
  simp only [costExp_addCost, costExp_costPure, zero_mul, one_mul, zero_add]
  rw [costExp_eq_weighted, zero_mul, zero_add, one_mul]
  refine (add_le_add le_rfl (costExp_mono 0 0 ν (step_bound (work ν) r))).trans ?_
  rw [costExp_add, costExp_zero_const, costExp_zero_mul_left, costExp_zero_mul_left]
  refine (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_right h₂ _))).trans ?_
  unfold work
  exact le_of_eq (by ring)

private lemma loop_width (ν : CostedPMF ℤ) (ht : ∀ s, LoopTerminates (step ν) s)
    (h₂ : 10 * costExp 0 0 ν (fun y => (y.natAbs : ℝ≥0∞) ^ 2) ≤ 1) (s : ℤ × ℤ) :
    meanWidth (loopPMF 1 (step ν) s) ≤ 1 + (s.1.natAbs : ℝ≥0∞) + s.2.natAbs := by
  let G := fun r : ℤ × ℤ => 1 + (r.1.natAbs : ℝ≥0∞) + r.2.natAbs
  refine costExp_loopPMF_le 0 0 1 (G := G) (fun r => ?_) (ht s)
  rw [step, costExp_costBind]
  simp only [costExp_addCost, costExp_costPure, zero_mul, zero_add]
  calc
    _ ≤ costExp 0 0 ν (fun y => 1 + (r.1.natAbs : ℝ≥0∞) +
        r.2.natAbs * (10 * (y.natAbs : ℝ≥0∞) ^ 2)) := by
      refine costExp_mono _ _ _ fun y => ?_
      by_cases hy : y = 0
      · subst y
        simp only [next, ↓reduceIte, Sum.elim_inl, Int.natAbs_zero, Nat.cast_zero]
        exact_mod_cast (show intWidth r.1 ≤ 1 + r.1.natAbs + r.2.natAbs * (10 * 0 ^ 2) by
          have := intWidth_le r.1
          omega)
      · rw [next, ite_eq_right hy, Sum.elim_inr]
        unfold G
        have hh := Int.natAbs_add_le r.1 (r.2 * y)
        rw [Int.natAbs_mul] at hh
        simp only [Int.natAbs_mul]
        exact_mod_cast (show 1 + (r.1 + r.2 * y).natAbs + r.2.natAbs * y.natAbs ≤
          1 + r.1.natAbs + r.2.natAbs * (10 * y.natAbs ^ 2) by
            nlinarith [Nat.mul_le_mul_left r.2.natAbs
              (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) y.natAbs),
              Nat.zero_le (r.2.natAbs * y.natAbs ^ 2)])
    _ ≤ _ := by
      rw [costExp_add, costExp_zero_const, costExp_zero_mul_left, costExp_zero_mul_left]
      exact add_le_add le_rfl ((mul_le_mul_right h₂ _).trans_eq (mul_one _))

theorem profile {ν : CostedPMF ℤ} {μ : CostedPMF ℝ}
    (h : QuerySimulation Int.cast ν μ) (hf : HasFiniteMoments μ)
    (h₂ : pmfSecondMoment μ ≤ 1 / 10)
    (ht : ∀ s, LoopTerminates (step ν) s) :
    let ρ := loopPMF 1 (step ν) (1, 1)
    work ρ ≤ 2 * work ν + 4 ∧ meanWidth ρ ≤ 3 := by
  have hq : 10 * costExp 0 0 ν (fun y => (y.natAbs : ℝ≥0∞) ^ 2) ≤ 1 := by
    rw [h.square hf]
    refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h₂) _).trans ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
  constructor
  · refine (loop_work ν ht hq (1, 1)).trans ?_
    norm_num
  · refine (loop_width ν ht hq (1, 1)).trans ?_
    norm_num

end IntRecip

namespace Budgeted

/-- Algorithm 3 on binary integers. Each iteration checks the residual budgets before
the next invocation and before computing the updated pair. -/
@[expose] noncomputable def intReciprocal (M : Budgeted ℤ) : Budgeted ℤ :=
  loop (fun s => M.bind fun y =>
    compute 0 (IntRecip.charge s y) (fun _ => IntRecip.next s y)) (1, 1)

lemma Implements.intReciprocal {M : Budgeted ℤ} {ν : CostedPMF ℤ}
    (hi : M.Implements ν) (ht : ∀ s, LoopTerminates (IntRecip.step ν) s) :
    M.intReciprocal.Implements (loopPMF 1 (IntRecip.step ν) (1, 1)) := by
  unfold Budgeted.intReciprocal
  refine loop_implements 1 ?_ (IntRecip.step_pos ν) ht (1, 1)
  intro s
  unfold IntRecip.step
  exact hi.bind fun _ => compute_implements _ _ _

/-- The input second moment and continuation probability in Lemma 5.6 suffice for
constant expected arithmetic overhead and constant expected output length. -/
theorem Priced.reciprocal {M : Budgeted ℤ} {μ : CostedPMF ℝ} {T : ℕ}
    (h : M.Priced Int.cast μ T) (hf : HasFiniteMoments μ)
    (hτ : pmfNonzeroProb μ ≤ 1 / 40) (h₂ : pmfSecondMoment μ ≤ 1 / 10) :
    M.intReciprocal.IntProfile Int.cast (recipSeriesPMF μ) (2 * T + 4) 3 := by
  obtain ⟨ν, hi, hs, hw⟩ := h
  have ht := recipStep_terminates (hτ.trans_lt (by norm_num))
  have hv := QuerySimulation.terminates (IntRecip.step_sim hs) ht
  obtain ⟨htime, hwidth⟩ := IntRecip.profile hs hf h₂ hv
  refine ⟨_, hi.intReciprocal hv, ?_, ?_, ?_⟩
  · simpa only [IntRecip.readState, Int.cast_one, recipSeriesPMF] using
      QuerySimulation.loop (IntRecip.step_sim hs) ht 1 1 (1, 1)
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    exact htime.trans (add_le_add (mul_le_mul_right hw _) le_rfl)
  · rw [Nat.cast_ofNat]
    exact hwidth

end Budgeted

end Papers.arxiv_2608_08616
