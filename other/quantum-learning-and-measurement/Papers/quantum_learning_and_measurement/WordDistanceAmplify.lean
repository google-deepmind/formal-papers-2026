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

public import Papers.quantum_learning_and_measurement.WordDistanceClassical
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One hundred thirty-nine fresh measurements per adaptive choice
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


theorem half_power : ((199:ℝ)/200)^139 ≤ 1/2 := by norm_num

theorem amplify_small {y : ℝ} (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    (1-y/100)^139 ≤ 1-y := by
  have h := (convexOn_pow (𝕜 := ℝ) 139).2
    (show (1:ℝ) ∈ Ici 0 from by simp)
    (show (199:ℝ)/200 ∈ Ici 0 from by norm_num)
    (show 0 ≤ 1-2*y by linarith only [hy.2])
    (show 0 ≤ 2*y by linarith only [hy.1]) (by ring)
  simp only [smul_eq_mul,mul_one,one_pow] at h
  rw [show 1-2*y+2*y*(199/200)=1-y/100 by ring] at h
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_left half_power (show 0 ≤
      2*y by linarith only [hy.1])])

theorem amplify {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hb : y ≤ 100 * x) : (1-x)^139 ≤ max (1-y) (1/2) := by
  rcases le_total y (1/2) with h | h
  · apply le_max_of_le_left
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hx.2)
      (show 1-x ≤ 1-y/100 by linarith only [hb]) _).trans (amplify_small ⟨hy.1,h⟩)
  · apply le_max_of_le_right
    exact (pow_le_pow_left₀ (sub_nonneg.mpr hx.2)
      (show 1-x ≤ 199/200 by linarith only [hb,h]) _).trans half_power

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
