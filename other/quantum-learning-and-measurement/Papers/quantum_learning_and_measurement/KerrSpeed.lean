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

public import Papers.quantum_learning_and_measurement.KerrInvariant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The relative speed determined by the incoming scalar product
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- `product` is given by `(normSq (plus u v) - normSq u - normSq v) / 2`. -/
def product (u v : Momentum) := (normSq (plus u v) - normSq u - normSq v) / 2
/-- `relativeGamma` is given by `-product (source 6) (source (-6))`. -/
def relativeGamma := -product (source 6) (source (-6))
/-- `speedKms` is given by `299792.458 * Real.sqrt (1 - 1/relativeGamma^2)`. -/
def speedKms := 299792.458 * Real.sqrt (1 - 1/relativeGamma^2)

theorem boost_pair : relativeGamma = 2*invariant^2-1 := by
  unfold relativeGamma product
  rw [(incoming_state (.inl rfl)).shell,(incoming_state (.inr rfl)).shell]
  change -((normSq total - -1 - -1)/2) = _
  rw [total_norm]
  ring

theorem speed_kms : speedKms ∈ Ioo 946.709468 946.709470 := by
  have hl : 1.0000049861494152 < relativeGamma := by
    rw [boost_pair,mass_identity]; linarith only [gap_range.1]
  have hu : relativeGamma < 1.0000049861494162 := by
    rw [boost_pair,mass_identity]; linarith only [gap_range.2]
  have hp : 1 < relativeGamma^2 := by nlinarith
  have hl' : 1.0000049861494152^2 < relativeGamma^2 := by nlinarith
  have hu' : relativeGamma^2 < 1.0000049861494162^2 := by nlinarith
  have hp' : 0 < relativeGamma^2 := zero_lt_one.trans hp
  have hm : 0 < 1 - 1 / relativeGamma^2 :=
    sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith))
  have he : speedKms^2 = 299792.458^2 * (1-1/relativeGamma^2) := by
    unfold speedKms
    rw [mul_pow,Real.sq_sqrt hm.le]
  have hr : 0 < speedKms := by unfold speedKms; positivity
  have h₁ : 946.709468^2 < speedKms^2 := by
    rw [he]
    field_simp
    linarith only [hl']
  have h₂ : speedKms^2 < 946.709470^2 := by
    rw [he]
    field_simp
    linarith only [hu']
  constructor <;> nlinarith only [h₁,h₂,hr]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
