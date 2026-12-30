/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PaperAuditLabelBound

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Standardized scores and the unit-variance form of the phase bound
-/

noncomputable section
namespace QuantumLearning.PaperAudit.Independent

open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Stream
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology (effects_psd)
open QuantumLearning.Reset.Labels
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

open Finset
open QuantumLearning.GuardedPhase (cube signal)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {C d r : ι → ℝ}

/-- `standard` is given by `√(C i) * r i`. -/
def standard (C r : ι → ℝ) (i : ι) := √(C i) * r i

omit [Fintype ι] [DecidableEq ι] in
theorem standard_sq (hC : ∀ i, 0 < C i) (i : ι) :
    standard C r i ^ 2 = C i * r i ^ 2 := by
  rw [standard,mul_pow,Real.sq_sqrt (hC i).le]

theorem unit_residual (hC : ∀ i, 0 < C i)
    (h : ∀ i, r i ^ 2 + GuardedPhase.cost C r ≤ 1) (i : ι) :
    standard C r i ^ 2 / C i ≤ (1 / (1 + C i)) *
        (1 - ∑ j ∈ univ.erase i, standard C r j ^ 2) ∧
    standard C r i ^ 2 / C i ≤ 1 - ∑ j, standard C r j ^ 2 := by
  have hr := h i
  simp only [standard_sq hC, mul_div_cancel_left₀ _ (hC i).ne']
  constructor
  · rw [GuardedPhase.cost,← add_sum_erase _ _ (mem_univ i)] at hr
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (add_pos zero_lt_one (hC i))]
    linarith only [hr]
  · exact le_sub_iff_add_le.mpr hr

omit [DecidableEq ι] in
theorem unit_vector (hd : ∀ i, 0 ≤ d i) (hC : ∀ i, 0 < C i)
    (h : ∀ i, r i ^ 2 + GuardedPhase.cost C r ≤ 1) :
    let R := 1 - ∑ j, standard C r j ^ 2
    let b := fun i => |standard C r i| / √(C i * R)
    0 < R ∧ b ∈ cube ι ∧ R = 1 / (1 + GuardedPhase.cost C b) ∧
      |signal d r| ≤ √R * signal d b := by
  intro R b
  have hR : R = 1 - GuardedPhase.cost C r := by simp only [R, standard_sq hC, GuardedPhase.cost]
  have hs (i : ι) : r i ^ 2 ≤ R := by rw [hR]; exact le_sub_iff_add_le.mpr (h i)
  have hp : 0 < R := by
    by_contra! hn
    have hz (i : ι) : r i = 0 := sq_eq_zero_iff.mp (le_antisymm ((hs i).trans hn) (sq_nonneg _))
    have hneg : (1 : ℝ) ≤ 0 := by simpa [hR, GuardedPhase.cost, hz] using hn
    exact one_pos.not_ge hneg
  have eq (i : ι) : b i = |r i| / √R := by
    have H := Real.sqrt_pos.mpr (hC i)
    dsimp only [b, standard]
    rw [abs_mul,abs_of_pos H,Real.sqrt_mul (hC i).le,mul_div_mul_left _ _ H.ne']
  have scale (i : ι) : √R * b i = |r i| := by
    rw [eq,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
  refine ⟨hp,?_,?_,?_⟩
  · intro i
    rw [eq]
    refine ⟨div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _),
      (div_le_one (Real.sqrt_pos.mpr hp)).mpr ?_⟩
    exact le_of_sq_le_sq (by rw [sq_abs,Real.sq_sqrt hp.le]; exact hs i) (Real.sqrt_nonneg _)
  · have hcost : R * GuardedPhase.cost C b = GuardedPhase.cost C r := by
      rw [GuardedPhase.cost,GuardedPhase.cost,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← Real.sq_sqrt hp.le, ← mul_pow, scale, sq_abs]
    rw [eq_div_iff (add_pos_of_pos_of_nonneg zero_lt_one
      (GuardedPhase.cost_nonneg hC b)).ne',mul_add,mul_one,hcost,hR,sub_add_cancel]
  · rw [signal,signal,mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
    rw [mul_left_comm,scale,abs_mul,abs_of_nonneg (hd i)]

end QuantumLearning.PaperAudit.Independent

end

end Papers.quantum_learning_and_measurement
