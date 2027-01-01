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

public import Papers.quantum_learning_and_measurement.UnitaryNecessity

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Arbitrary reports and automatic centering

An arbitrary finite table of real estimates has a differentiable mean
along each coordinate of a unitary sensor. Centering by its nominal
expectation leaves its actual derivative matrix unchanged.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator

variable {m p r : ℕ} {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]
    {H : Ω → Mat (Slots m n)} {f : (Fin p → ℝ) → Mat n}
    {A : Option (Fin p) → Mat n}

/-- `reportedMean` is given by `∑ ω, P θ ω * Y a ω`. -/
def reportedMean (P : (Fin p → ℝ) → Ω → ℝ) (Y : Fin r → Ω → ℝ)
    (θ : Fin p → ℝ) (a : Fin r) : ℝ := ∑ ω, P θ ω * Y a ω

/-- `centerReports` is given by `Y a ω - reportedMean P Y 0 a`. -/
def centerReports (P : (Fin p → ℝ) → Ω → ℝ) (Y : Fin r → Ω → ℝ)
    (a : Fin r) (ω : Ω) : ℝ := Y a ω - reportedMean P Y 0 a

/-- `reportedCov` is given by `Matrix.of fun a b => ∑ ω, P 0 ω * centerReports P Y a ω *
centerReports P Y b ω`. -/
def reportedCov (P : (Fin p → ℝ) → Ω → ℝ) (Y : Fin r → Ω → ℝ) :
    Matrix (Fin r) (Fin r) ℝ := Matrix.of fun a b =>
  ∑ ω, P 0 ω * centerReports P Y a ω * centerReports P Y b ω

/-- `reportedGain` is given by `Matrix.of fun a i => deriv (fun t : ℝ => reportedMean P Y
(Pi.single i t) a) 0`. -/
def reportedGain (P : (Fin p → ℝ) → Ω → ℝ) (Y : Fin r → Ω → ℝ) :
    Matrix (Fin r) (Fin p) ℝ := Matrix.of fun a i =>
  deriv (fun t : ℝ => reportedMean P Y (Pi.single i t) a) 0

lemma report_shift {P : (Fin p → ℝ) → Ω → ℝ} (hn : ∀ θ, ∑ ω, P θ ω = 1)
    (Y : Fin r → Ω → ℝ) (θ : Fin p → ℝ) (a : Fin r) :
    reportedMean P (centerReports P Y) θ a = reportedMean P Y θ a - reportedMean P Y 0 a := by
  simp only [reportedMean, centerReports, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hn, one_mul]

theorem reported_derivative (hm : 0 < m) (ht : JointTester H) (hf : Sensor f A)
    (Y : Fin r → Ω → ℝ) (a : Fin r) (i : Fin p) :
    HasDerivAt (fun t : ℝ => reportedMean (outputLaw H f) Y (Pi.single i t) a)
      (reportedGain (outputLaw H f) Y a i) 0 := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun ω _ => (output_derivative hm ht hf ω i).mul_const (Y a ω))
  exact hd.differentiableAt.hasDerivAt

theorem centered_estimates (hm : 0 < m) (ht : JointTester H) (hf : Sensor f A)
    (Y : Fin r → Ω → ℝ) :
    Estimates (outputLaw H f) (centerReports (outputLaw H f) Y)
      (reportedGain (outputLaw H f) Y) (reportedCov (outputLaw H f) Y) := by
  have hs := report_shift (output_normalized ht hf) Y
  refine ⟨fun a => (hs 0 a).trans (sub_self _), fun _ _ => rfl, fun a i => ?_⟩
  have he : (fun t : ℝ => ∑ y, outputLaw H f (Pi.single i t) y *
      centerReports (outputLaw H f) Y a y) =
      (fun t => reportedMean (outputLaw H f) Y (Pi.single i t) a -
        reportedMean (outputLaw H f) Y 0 a) := funext fun _ => hs _ _
  rw [he]
  exact (reported_derivative hm ht hf Y a i).sub_const _

/-- The actual covariance and derivative matrices of every finite real
estimator satisfy the program, with no moment assumptions as input. -/
theorem reports_feasible [Nonempty n] (hm : 0 < m) (ht : JointTester H) (hf : Sensor f A)
    (Y : Fin r → Ω → ℝ) :
    ∃ (ρ : Mat n) (L : Matrix (Fin r) (Option (Fin p)) ℂ),
      Feasible m A (reportedGain (outputLaw H f) Y) (reportedCov (outputLaw H f) Y) ρ L :=
  tester_feasible hm ht hf (centered_estimates hm ht hf Y)

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
