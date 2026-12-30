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

public import Papers.quantum_learning_and_measurement.ReceiverSkyCubicGate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An explicit initial angle and mixer for every width of the two arcs
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `beta` is given by `Real.arcsin (1/(2*w))/2`. -/
def beta (w : ℝ) := Real.arcsin (1/(2*w))/2
/-- `interleaved` is given by `twoWindows (Real.cos (beta w)) (Real.sin (beta w)) (Real.sin
(2*beta w)) (Real.cos (2*beta w)) z`. -/
def interleaved (w : ℝ) (z : ℂ) :=
  twoWindows (Real.cos (beta w)) (Real.sin (beta w))
    (Real.sin (2*beta w)) (Real.cos (2*beta w)) z

/-- `arcP` is given by `‖(plusMinus (interleaved (crest a) z)) 0‖^2`. -/
def arcP (a : ℝ) (z : ℂ) := ‖(plusMinus (interleaved (crest a) z)) 0‖^2
/-- `arcValue` is given by `(1+ripple (crest a) a)/2`. -/
def arcValue (a : ℝ) := (1+ripple (crest a) a)/2

theorem prepare_angle {w : ℝ} (h : 1 / 2 ≤ w) :
    Real.sin (2*beta w) = 1/(2*w) := by
  have hp : 0 < w := by linarith
  rw [beta,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.sin_arcsin (by linarith only [show 0 < 1/(2*w) by positivity])
    ((div_le_one (by positivity : 0 < 2*w)).mpr (by linarith))

theorem arc_bounded (a : ℝ) : unitProbability (arcP a) := by
  intro z hz
  have hh : ‖plusMinus (interleaved (crest a) z)‖=1 :=
    (pm_norm _).trans (two_windows_norm (Real.cos_sq_add_sin_sq _)
       (Real.sin_sq_add_cos_sq _) hz)
  have h := qubit_norm (plusMinus (interleaved (crest a) z))
  rw [hh,one_pow] at h
  exact ⟨sq_nonneg _,le_trans (le_add_of_nonneg_right (sq_nonneg _)) h.ge⟩

theorem arc_response {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) (z : ℂ) (hz : ‖z‖ = 1) :
    arcP a z = (1+ripple (crest a) z.re)/2 := by
  have h := (crest_range ha hu).1
  have h₁ (t : ℝ) : 2*Real.cos t*Real.sin t = Real.sin (2*t) := by
    rw [Real.sin_two_mul];ring
  have h₂ (t : ℝ) : Real.cos t^2-Real.sin t^2 = Real.cos (2*t) := by
    rw [Real.cos_two_mul]
    linarith only [Real.sin_sq_add_cos_sq t]
  rw [arcP,interleaved,two_windows_response (Real.cos_sq_add_sin_sq _)
    (Real.sin_sq_add_cos_sq _) (h₁ _) (h₂ _) hz,prepare_angle h.le,ripple]
  have hn : 0 < crest a := by linarith
  field_simp
  ring

theorem arcs_attained {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    separatesArcs a (arcP a) (arcValue a) := by
  intro z w hz hw h₁ h₂
  rw [arc_response ha hu z hz,arc_response ha hu w hw,arcValue]
  have h₃ := ripple_lower ha h₁ ((Complex.re_le_norm z).trans_eq hz)
  have h₄ := ripple_lower ha (show a ≤ -w.re by linarith)
    (le_trans (neg_le_abs _) ((Complex.abs_re_le_norm w).trans_eq hw))
  rw [ripple_sign] at h₄
  linarith only [h₃,h₄]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
