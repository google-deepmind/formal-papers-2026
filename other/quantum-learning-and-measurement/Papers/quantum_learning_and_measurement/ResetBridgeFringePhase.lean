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

public import Papers.quantum_learning_and_measurement.ResetBridgeFringeDisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Single-site information in the dephasing experiment
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}

variable {v : ℝ} {Z : Mat Wire}


/-- `halfChord` is given by `(√(1-v^2) : ℂ)*unitSlope Z`. -/
def halfChord (v : ℝ) (Z : Mat Wire) := (√(1-v^2) : ℂ)*unitSlope Z
/-- `velocity` is given by `(phaseDerivative v * Z).trace`. -/
def velocity (v : ℝ) (Z : Mat Wire) := (phaseDerivative v * Z).trace

/-- `localRate` is given by `v / √(1-v^2) * min (√(1-v^2)) (√(1-‖multiplier v Z‖^2))`. -/
def localRate (v : ℝ) (Z : Mat Wire) :=
  v / √(1-v^2) * min (√(1-v^2)) (√(1-‖multiplier v Z‖^2))

lemma positive (hv : Valid v) : 0 < 1-v^2 := by
  nlinarith only [hv.1,hv.2]

lemma rate_nonneg (hv : Valid v) (Z : Mat Wire) : 0 ≤ localRate v Z :=
  mul_nonneg (div_nonneg hv.1.le (Real.sqrt_nonneg _))
    (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem endpoints (hv : Valid v) (hZ : cross channelSpace Z) :
    ‖multiplier v Z + halfChord v Z‖ ≤ 1 ∧ ‖multiplier v Z - halfChord v Z‖ ≤ 1 := by
  simpa only [one_mul,halfChord] using disk_labels hv hZ (norm_one (α:=ℂ))

theorem velocity_eq (v : ℝ) (Z : Mat Wire) :
    velocity v Z = (v:ℂ)*unitSlope Z := by
  simpa only [velocity,one_smul,one_mul] using derivative_eq v 1 Z

theorem velocity_chord (hv : Valid v) (Z : Mat Wire) :
    velocity v Z = ((v / √(1-v^2) : ℝ) : ℂ)*halfChord v Z := by
  rw [velocity_eq,halfChord,← mul_assoc,← Complex.ofReal_mul,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (positive hv)).ne']

theorem frozen (hv : Valid v) (hZ : cross channelSpace Z)
    (hz : ‖multiplier v Z‖ = 1) : velocity v Z = 0 := by
  obtain ⟨hp,hm⟩ := endpoints hv hZ
  rw [velocity_chord hv,unit_boundary hp hm hz,mul_zero]

theorem chord_bound (hv : Valid v) (hZ : cross channelSpace Z) :
    value (multiplier v Z) (velocity v Z) ≤
      (v/√(1-v^2) * √(1-‖multiplier v Z‖^2))^2 := by
  obtain ⟨hp,hm⟩ := endpoints hv hZ
  have hn : 0 ≤ 1-‖multiplier v Z‖^2 := by
    nlinarith only [multiplier_le hv hZ,norm_nonneg (multiplier v Z)]
  rw [velocity_chord hv,value_smul,mul_pow,Real.sq_sqrt hn]
  exact mul_le_mul_of_nonneg_left (information hp hm) (sq_nonneg _)

theorem circle_bound (hv : Valid v) (hZ : cross channelSpace Z) :
    value (multiplier v Z) (velocity v Z) ≤ v^2 := by
  rcases (multiplier_le hv hZ).eq_or_lt with h | h
  · rw [frozen hv hZ h,value]
    simpa using sq_nonneg v
  obtain ⟨w,hw,he⟩ := (optimum h (velocity v Z)).1
  rw [← he,quotient,div_le_iff₀ (positive_denominator h hw),velocity_eq,
    mul_left_comm w,Complex.re_ofReal_mul,mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  linarith only [local_circle hv hZ hw]

theorem local_bound (hv : Valid v) (hZ : cross channelSpace Z) :
    value (multiplier v Z) (velocity v Z) ≤ localRate v Z ^ 2 := by
  rw [localRate,mul_min_of_nonneg _ _ (div_nonneg hv.1.le (Real.sqrt_nonneg _)),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (positive hv)).ne']
  rcases le_total v (v/√(1-v^2) * √(1-‖multiplier v Z‖^2)) with h | h
  · rw [min_eq_left h]
    exact circle_bound hv hZ
  · rw [min_eq_right h]
    exact chord_bound hv hZ

end QuantumLearning.GuardedPhase.Fringe

end

end Papers.quantum_learning_and_measurement
