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

public import Papers.quantum_learning_and_measurement.LearnBridgeBitMean
public import Papers.quantum_learning_and_measurement.LearnBridgeQuadratures

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Complex coefficient access from two choices of randomized bit
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {δ W : ℝ} {ps : List (Pulse E R)} {qs : List (Pulse F S)} {e : E} {d : F}

/-- `BitGap` is given by `∀ imag x, |x| ≤ 1 → |probability ps e imag x - probability qs d imag x|
≤ δ`. -/
def BitGap (ps : List (Pulse E R)) (qs : List (Pulse F S))
    (e : E) (d : F) (δ : ℝ) :=
  ∀ imag x, |x| ≤ 1 → |probability ps e imag x - probability qs d imag x| ≤ δ

theorem coeff_sum (ps : List (Pulse E R)) (he : ‖e‖ = 1) (hx : |x| ≤ 1) :
    Summable (fun j => coeff ps e j * (x : ℂ)^j) := by
  simpa only [smul_eq_mul, mul_comm] using ((coeff_controlled ps he).absolute hx).of_norm

theorem bit_difference (hu : BitGap ps qs e d δ) (he : ‖e‖ = 1) (hd : ‖d‖ = 1)
    (imag : Bool) (hx : |x| ≤ 1) :
    |report imag (∑' j, (coeff ps e j - coeff qs d j) * (x : ℂ)^j)| ≤ 2*δ := by
  simp_rw [sub_mul]
  rw [((coeff_sum ps he hx).tsum_sub (coeff_sum qs hd hx)), map_sub,
    probability_series ps he imag hx, probability_series qs hd imag hx,
    sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (hu imag x hx) (by norm_num)

theorem coeff_global (he : ‖e‖ = 1) (hR : 0 ≤ R) (hw : (R + R) * ps.length ≤ W)
    (j : ℕ) : ‖coeff ps e j‖ ≤ bound W j := by
  refine (coeff_controlled ps he j).trans ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw _) (by positivity)

theorem bit_observed (hu : BitGap ps qs e d δ) (he : ‖e‖ = 1) (hd : ‖d‖ = 1)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hw : (R + R) * ps.length ≤ W)
    (hw' : (S + S) * qs.length ≤ W) :
    Observed (fun j => coeff ps e j - coeff qs d j) W δ := by
  constructor
  · intro j
    exact ((norm_sub_le _ _).trans (add_le_add (coeff_global he hR hw j)
      (coeff_global hd hS hw' j))).trans_eq (by unfold majorant bound; ring)
  intro x hx
  exact ⟨bit_difference hu he hd false hx, bit_difference hu he hd true hx⟩


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
