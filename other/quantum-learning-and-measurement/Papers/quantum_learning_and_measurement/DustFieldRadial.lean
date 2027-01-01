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

public import Papers.quantum_learning_and_measurement.DustFieldMotion
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Time derivatives of the inverse cube of distance
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate


/-- `inverseCube` is given by `1/(Real.sqrt (q t))^3`. -/
def inverseCube (q : ℝ → ℝ) (t : ℝ) := 1/(Real.sqrt (q t))^3
/-- `inverseRate` is given by `-3*g t/(Real.sqrt (q t))^5`. -/
def inverseRate (q g : ℝ → ℝ) (t : ℝ) := -3*g t/(Real.sqrt (q t))^5
/-- `inverseCurvature` is given by `15*(g t)^2/(Real.sqrt (q t))^7 - 3*k t/(Real.sqrt (q t))^5`.
-/
def inverseCurvature (q g k : ℝ → ℝ) (t : ℝ) :=
  15*(g t)^2/(Real.sqrt (q t))^7 - 3*k t/(Real.sqrt (q t))^5

variable {q g k : ℝ → ℝ} {t : ℝ}

theorem rate_cube (h : HasDerivAt q (2 * g t) t) (hp : 0 < q t) :
    HasDerivAt (inverseCube q) (inverseRate q g t) t := by
  have hx := Real.sqrt_pos.mpr hp
  have hy := (h.sqrt hp.ne').fun_pow 3
  convert (hasDerivAt_const t (1:ℝ)).fun_div hy (pow_pos hx 3).ne' using 1
  · rfl
  · unfold inverseRate
    norm_num
    field_simp

theorem curve_cube (h : HasDerivAt q (2 * g t) t) (hg : HasDerivAt g (k t) t)
    (hp : 0 < q t) :
    HasDerivAt (inverseRate q g) (inverseCurvature q g k t) t := by
  have hx := Real.sqrt_pos.mpr hp
  have hy := (h.sqrt hp.ne').fun_pow 5
  convert (hg.const_mul (-3:ℝ)).fun_div hy (pow_pos hx 5).ne' using 1
  · rfl
  · unfold inverseCurvature
    norm_num
    field_simp
    ring

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
