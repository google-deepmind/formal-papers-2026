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

public import Papers.quantum_learning_and_measurement.OrderGauge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Partition of all single-bit edges into two positive parts
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls



/-- `allocated` is given by `∑ j, if low i = low j then 0 else fee F s i j`. -/
def allocated (F : CM) (s : Ix → ℝ) (i : Ix) :=
  ∑ j, if low i = low j then 0 else fee F s i j

/-- `across` is given by `Matrix.of fun i j => if i = j then (allocated F s i : ℂ) else if low i =
low j then 0 else F i j`. -/
def across (F : CM) (s : Ix → ℝ) : CM :=
  Matrix.of fun i j => if i = j then (allocated F s i : ℂ)
    else if low i = low j then 0 else F i j

variable {F : CM} {s : Ix → ℝ}

theorem across_h (h : F.IsHermitian) (s : Ix → ℝ) : (across F s).IsHermitian := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [across]
  by_cases l : low i = low j
  · simp [across,e,Ne.symm e,l]
  · simp only [conjTranspose_apply,across,Matrix.of_apply,ite_eq_right e,ite_eq_right (Ne.symm e),
      ite_eq_right l,ite_eq_right (Ne.symm l)]
    exact h.apply i j

theorem across_row (F : CM) (s : Ix → ℝ) (i : Ix) :
    charge (across F s) s i = (across F s i i).re := by
  simp only [across,Matrix.of_apply,ite_true,eq_self,Complex.ofReal_re,allocated,charge]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i = j
  · simp [e,fee]
  by_cases l : low i = low j <;> simp [fee,e,l]

theorem rest_row (F : CM) (s : Ix → ℝ) (i : Ix) :
    charge (F - across F s) s i + charge (across F s) s i = charge F s i := by
  rw [charge,charge,charge,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i = j
  · simp [e,fee]
  by_cases l : low i = low j <;> simp [fee,e,l,across]

theorem allocate (p : F.PosSemidef) (sp : ∀ j, 0 < s j)
    (b : ∀ i, charge F s i ≤ (F i i).re) :
    (F - across F s).PosSemidef ∧ (across F s).PosSemidef := by
  have h := across_h p.isHermitian s
  refine ⟨dominates_psd (p.isHermitian.sub h) sp ?_,dominates_psd h sp (fun i =>
      (across_row F s i).le)⟩
  intro i
  rw [Matrix.sub_apply, Complex.sub_re, le_sub_iff_add_le, ← across_row, rest_row]
  exact b i

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
