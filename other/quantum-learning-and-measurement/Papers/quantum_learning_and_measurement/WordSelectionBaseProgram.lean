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

public import Papers.quantum_learning_and_measurement.WordSelectionProgram

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing a starting velocity by a single matrix optimization
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}
    {r b K : ℝ}

/-- `baseProgram` is given by `0 ≤ b ∧ ∃ W, D = W*Vᴴ+V*Wᴴ ∧ MatrixBound S b W`. -/
def baseProgram (S : Submodule ℝ (Mat n)) (V D : Mat n) (b : ℝ) :=
  0 ≤ b ∧ ∃ W, D = W*Vᴴ+V*Wᴴ ∧ MatrixBound S b W

variable [Nonempty n]

theorem base_minimum (hv : traceless S) (hV : X = V * Vᴴ) (hD : D = W * Vᴴ + V * Wᴴ) :
    IsLeast {b | baseProgram S V D b} (jOne S X D / 4) := by
  have hh := jOne_nonneg hv hV hD
  obtain ⟨B,he,hb⟩ := base_exists hv hV hD
  refine ⟨⟨by positivity,B,he,(block_iff hv (by positivity)).mpr ?_⟩,?_⟩
  · simpa [div_pow,Real.sq_sqrt hh, show (2:ℝ)^2=4 by norm_num] using hb
  rintro t ⟨ht,C,hC,h⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm t]
  exact jOne_upper hv hV hC (fun F hf =>
    mul_le_mul_of_nonneg_left ((block_iff hv ht).mp h F hf) (by norm_num))

theorem base_from_minimum (hv : traceless S) (hV : X = V * Vᴴ)
    (he : D = W * Vᴴ + V * Wᴴ) (hp : MatrixBound S b W)
    (hm : IsLeast {t | baseProgram S V D t} b) : Base S X D V W := by
  have hh := jOne_nonneg hv hV he
  have hb := hm.unique (base_minimum hv hV he)
  exact ⟨he,fun F hf => ((block_iff hv hm.1.1).mp hp F hf).trans_eq (by
    rw [hb,div_pow,Real.sq_sqrt hh]; ring)⟩

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
