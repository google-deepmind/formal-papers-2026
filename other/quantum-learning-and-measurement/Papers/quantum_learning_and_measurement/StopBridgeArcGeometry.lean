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

public import Papers.quantum_learning_and_measurement.StopBridgeNoiseLimit

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}


namespace Arc
variable {u v s α k : ℝ}

/-- `width` is given by `2 * arccos ε`. -/
def width (ε : ℝ) := 2 * arccos ε

/-- `left` is given by `π - arccos ε`. -/
def left (ε : ℝ) := π - arccos ε

/-- `right` is given by `π + arccos ε`. -/
def right (ε : ℝ) := π + arccos ε

theorem width_eq (ε : ℝ) : right ε - left ε = width ε := by
  unfold right left width
  ring

theorem width_pos (he : ε < 1) : 0 < width ε :=
  mul_pos (by norm_num) (arccos_pos.mpr he)

theorem width_le (he : 0 ≤ ε) : width ε ≤ π := by
  unfold width
  linarith [arccos_le_pi_div_two.mpr he]

theorem left_nonneg (ε : ℝ) : 0 ≤ left ε := sub_nonneg.mpr (arccos_le_pi ε)

theorem right_le (ε : ℝ) : right ε ≤ 2 * π := by
  unfold right
  linarith [arccos_le_pi ε]

theorem qualifies_chord (he : 0 ≤ ε) (he' : ε ≤ 1) (ht : t ∈ Set.Icc (left ε) (right ε)) :
    2 * ε ≤ ‖circle t - 1‖ := by
  rw [chord ⟨(left_nonneg ε).trans ht.1,ht.2.trans (right_le ε)⟩,
    show t / 2 = π/2 - ((π-t)/2) by ring,sin_pi_div_two_sub,← cos_abs,
    ← cos_arccos (by linarith : -1 ≤ ε) he']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (arccos_le_pi ε) ?_
  unfold left right at ht
  rw [abs_le]
  constructor <;> linarith [arccos_nonneg ε,ht.1,ht.2]

theorem circle_mul (s t : ℝ) : circle (s + t) = circle s * circle t := by
  rw [circle_exp,circle_exp,circle_exp,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem distance_le (hst : s ≤ t) (h : t - s ≤ π) :
    2 / π * (t-s) ≤ ‖circle t - circle s‖ := by
  have hst' : 0 ≤ t - s := sub_nonneg.mpr hst
  have hu : circle t - circle s = (circle (t-s) - 1) * circle s := by
    rw [sub_mul,one_mul,← circle_mul,sub_add_cancel]
  rw [hu,norm_mul,circle_norm,mul_one,chord ⟨hst',by linarith [pi_pos]⟩]
  linarith only [mul_le_sin (by linarith : 0 ≤ (t-s)/2) (by linarith)]

theorem distance (h : |t - s| ≤ π) : 2 / π * |t-s| ≤ ‖circle t - circle s‖ := by
  rcases le_total s t with hs | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)] at h ⊢
    exact distance_le hs h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)] at h ⊢
    rw [norm_sub_rev]
    exact distance_le ht h

end Arc
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
