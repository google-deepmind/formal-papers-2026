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

public import Papers.quantum_learning_and_measurement.StopBridgeFlat

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}

namespace Timing

variable {α u v a b : ℝ} {k g s j : ℕ} {ls : List ℕ}

/-- `stretch` is given by `Real.sqrt (u^2 + 2*α*a*u + a^2)`. -/
def stretch (α u a : ℝ) := Real.sqrt (u^2 + 2*α*a*u + a^2)

theorem stretch_nonneg (α u a : ℝ) : 0 ≤ stretch α u a := Real.sqrt_nonneg _

theorem stretch_sq (hα : 0 ≤ α) (hu : 0 ≤ u) (ha : 0 ≤ a) :
    stretch α u a ^ 2 = u^2 + 2*α*a*u + a^2 := Real.sq_sqrt (by positivity)

theorem stretch_zero (α : ℝ) (ha : 0 ≤ a) : stretch α 0 a = a := by
  rw [stretch,mul_zero,add_zero,zero_pow (by decide),zero_add,Real.sqrt_sq ha]

theorem stretch_mono (hα : 0 ≤ α) (hu : 0 ≤ u) (ha : 0 ≤ a) (hv : u ≤ v) :
    stretch α u a ≤ stretch α v a := by
  unfold stretch
  gcongr

theorem stretch_lower (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u) (ha : 0 ≤ a) :
    u + α*a ≤ stretch α u a := by
  apply (sq_le_sq₀ (by positivity) (stretch_nonneg _ _ _)).mp
  rw [stretch_sq hα hu ha]
  have h := pow_le_pow_left₀ (mul_nonneg hα ha) (mul_le_of_le_one_left ha h1) 2
  linarith only [h]

theorem stretch_upper (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u) (ha : 0 ≤ a) :
    stretch α u a ≤ u+a := by
  apply (sq_le_sq₀ (stretch_nonneg _ _ _) (by positivity)).mp
  rw [stretch_sq hα hu ha]
  linarith only [mul_le_of_le_one_left (mul_nonneg ha hu) h1]

theorem excess (hα : 0 ≤ α) (hu : 0 ≤ u) (ha : 0 < a) :
    stretch α u a - (u+α*a) =
      (1-α^2)*a^2 / (stretch α u a + (u+α*a)) := by
  have hv : 0 < stretch α u a := by unfold stretch; positivity
  rw [eq_div_iff (by positivity),mul_comm,← sq_sub_sq,stretch_sq hα hu ha.le]
  ring

theorem stretch_chord (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (hb : a ≤ b) :
    b * stretch α u a ≤ (b-a)*u + a*stretch α u b := by
  have hb' := ha.trans hb
  have hd := sub_nonneg.mpr hb
  have hx := stretch_nonneg α u a
  have hy := stretch_nonneg α u b
  have hh := mul_le_mul_of_nonneg_left (stretch_lower hα h1 hu hb')
    (show 0 ≤ a*(b-a)*u by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,stretch_sq hα hu ha,add_sq,mul_pow a,stretch_sq hα hu hb']
  linarith only [hh]

theorem stretch_ratio (hα : 0 ≤ α) (h1 : α ≤ 1) (hu : 0 ≤ u)
    (ha : 0 < a) (hb : a ≤ b) :
    (stretch α u a - u)/a ≤ (stretch α u b - u)/b := by
  rw [div_le_div_iff₀ ha (ha.trans_le hb)]
  linarith only [stretch_chord hα h1 hu ha.le hb]

end Timing
end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
