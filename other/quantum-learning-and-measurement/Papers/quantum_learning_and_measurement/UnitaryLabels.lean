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

public import Papers.quantum_learning_and_measurement.UnitaryIndicator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The centered indicator covariance test from an arbitrary joint tester
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory


open Phase.VectorMemory

variable {p r h m : ℕ} {D : Matrix (Fin r) (Fin p) ℝ} {K : MatrixPath r p}
    {q : Fin h → ℝ} {R : Matrix (Fin r) (Fin h) ℝ} {G : Matrix (Fin h) (Fin p) ℝ}

/-- `labelReport` is given by `if w = j then 1 else 0`. -/
def labelReport (h : ℕ) (j w : Fin h) : ℝ := if w = j then 1 else 0

/-- `gradients` is given by `Matrix.of fun w i => deriv (fun t : ℝ => P (Pi.single i t) w) 0`. -/
def gradients (P : (Fin p → ℝ) → Fin h → ℝ) : Matrix (Fin h) (Fin p) ℝ :=
  Matrix.of fun w i => deriv (fun t : ℝ => P (Pi.single i t) w) 0

theorem label_mean (P : (Fin p → ℝ) → Fin h → ℝ) (θ : Fin p → ℝ) (w : Fin h) :
    reportedMean P (labelReport h) θ w = P θ w := by simp [reportedMean,labelReport]

theorem label_gain (P : (Fin p → ℝ) → Fin h → ℝ) :
    reportedGain P (labelReport h) = gradients P := by
  ext w i
  simp only [reportedGain,gradients,Matrix.of_apply,label_mean]

theorem label_cov {P : (Fin p → ℝ) → Fin h → ℝ} (hp : ∑ w, P 0 w = 1) :
    reportedCov P (labelReport h) = indicatorCov (P 0) := by
  ext i j
  simp only [reportedCov,Matrix.of_apply,centerReports,label_mean,mul_sub,sub_mul,
    Finset.sum_sub_distrib,← Finset.sum_mul,hp,indicatorCov,Matrix.sub_apply,
    Matrix.diagonal_apply,vecMulVec_apply]
  simp [labelReport,eq_comm (a:=j) (b:=i)]
  split
  · subst j
    ring
  ring

variable {n : Type} [Fintype n] [DecidableEq n]
  {A : Option (Fin p) → Mat n} {U : (Fin p → ℝ) → Mat n}
  {J : Fin h → Mat (Slots m n)}

theorem labels_feasible [Nonempty n] (hu : Sensor U A) (ht : JointTester J) (hm : 0 < m) :
    ∃ ρ L, Feasible m A (gradients (outputLaw J U))
      (indicatorCov (outputLaw J U 0)) ρ L := by
  obtain ⟨ρ,L,hf⟩ := reports_feasible hm ht hu (labelReport h)
  rw [label_gain,label_cov (output_normalized ht hu 0)] at hf
  exact ⟨ρ,L,hf⟩

end Phase.UnitaryMemory


end

end Papers.quantum_learning_and_measurement
