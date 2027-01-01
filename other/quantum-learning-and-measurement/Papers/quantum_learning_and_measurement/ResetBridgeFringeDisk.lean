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

public import Papers.quantum_learning_and_measurement.ResetBridgeFringeSLD

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A chord of the unit disk bounds the obtainable information
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Fringe

variable {z u w : ℂ}


theorem lens (hp : ‖z + u‖ ≤ 1) (hm : ‖z - u‖ ≤ 1) :
    ‖u‖^2 + 2*|(conj z*u).re| ≤ 1-‖z‖^2 := by
  have a := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have b := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [Complex.sq_norm,Complex.normSq_add,← Complex.sq_norm,← Complex.sq_norm] at a
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm] at b
  have e : (conj z*u).re = (z*conj u).re := by simp [Complex.mul_re]
  rw [e]
  rcases le_total 0 (z*conj u).re with h | h
  · rw [abs_of_nonneg h]
    linarith only [a]
  · rw [abs_of_nonpos h]
    linarith only [b]

theorem unit_boundary (hp : ‖z + u‖ ≤ 1) (hm : ‖z - u‖ ≤ 1) (hz : ‖z‖ = 1) :
    u = 0 := by
  have h : ‖u‖ ≤ 0 := by
    have hu := lens hp hm
    rw [hz] at hu
    nlinarith only [hu,abs_nonneg (conj z*u).re]
  exact norm_le_zero_iff.mp h

theorem inside (hp : ‖z + u‖ ≤ 1) (hm : ‖z - u‖ ≤ 1) : ‖z‖ ≤ 1 := by
  nlinarith only [lens hp hm,abs_nonneg (conj z*u).re,sq_nonneg ‖u‖]

theorem information (hp : ‖z + u‖ ≤ 1) (hm : ‖z - u‖ ≤ 1) :
    value z u ≤ 1-‖z‖^2 := by
  rcases (inside hp hm).eq_or_lt with h | h
  · rw [unit_boundary hp hm h,value]
    simp [h]
  have ha := abs_nonneg (conj z*u).re
  have h₁ : |(conj z*u).re| ≤ 1-‖z‖^2-‖u‖^2 := by linarith only [lens hp hm,ha]
  have h₂ : |(conj z*u).re| ≤ 1-‖z‖^2 := by linarith only [h₁,sq_nonneg ‖u‖]
  rw [value,add_comm,← le_sub_iff_add_le,div_le_iff₀ (positive_gap h),← sq_abs, sq]
  exact mul_le_mul h₁ h₂ ha (ha.trans h₁)

theorem value_smul (z u : ℂ) (r : ℝ) :
    value z ((r:ℂ)*u) = r^2 * value z u := by
  rw [value,value,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    mul_left_comm (conj z),Complex.re_ofReal_mul,mul_pow]
  ring

theorem zero_measurement {Ω : Type} [Fintype Ω] (E : Ω → Mat Q) (z : ℂ) :
    oneFisher E (state z) (differential 0) = 0 := by
  have he : differential 0 = 0 := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [differential]
  simp [oneFisher,he,rp]

end QuantumLearning.GuardedPhase.Fringe

end

end Papers.quantum_learning_and_measurement
