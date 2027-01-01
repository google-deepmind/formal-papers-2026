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

public import Papers.quantum_learning_and_measurement.KerrGeneralCapture

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Admissibility of the initial polar data in angular coordinates
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow.Infall

open Set Filter Topology


theorem inclination {a e l q θ h : ℝ}
    (ax : Real.sin θ = 0 → l = 0)
    (k : q = h ^ 2 + Real.cos θ ^ 2 * (a ^ 2 * (1 - e ^ 2) + (l / Real.sin θ) ^ 2)) :
    Data a e l q (Real.cos θ) (-Real.sin θ * h) := by
  refine ⟨Real.cos_sq_le_one _,?_,?_⟩
  · rw [k,flattening]
    nlinarith only [sq_nonneg h,mul_nonneg (sq_nonneg (Real.cos θ)) (sq_nonneg (l/Real.sin θ))]
  · have sf : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linarith only [Real.sin_sq_add_cos_sq θ]
    rw [polar,k,flattening,sf]
    by_cases s : Real.sin θ = 0
    · simp [s,ax s]
    · field_simp
      ring

end QuantumLearning.Tidal.Flow.Infall


end

end Papers.quantum_learning_and_measurement
