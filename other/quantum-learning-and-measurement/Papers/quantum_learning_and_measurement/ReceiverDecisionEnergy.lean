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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionAttain

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A qubit rotation followed by any of the constructed isometries is admissible
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


variable {A E : Type*} [Fintype A]

theorem observation (a b c d x y u v : ℝ) :
    (Real.sqrt (intensity a b c d x y) - Real.sqrt (intensity a b c d u v))^2 ≤
    intensity a b c d (x-u) (y-v) := by
  let z : ℂ := ⟨a*x+b*y,c*x+d*y⟩
  let w : ℂ := ⟨a*u+b*v,c*u+d*v⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le z w) 2
  rw [sq_abs,Complex.sq_norm,Complex.norm_def,Complex.norm_def] at h
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,z,w,← pow_two] at h
  refine h.trans_eq ?_
  unfold intensity
  ring

theorem rotation (x y : ℝ) :
    (Real.cos x - Real.cos y)^2 + (Real.sin x - Real.sin y)^2 ≤ (x-y)^2 := by
  have he := Real.sin_sq_eq_half_sub ((x-y)/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_sub] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _)
    (Real.abs_sin_le_abs (x:=(x-y)/2)) 2
  rw [sq_abs,sq_abs] at hh
  linarith only [he,hh,Real.sin_sq_add_cos_sq x,Real.sin_sq_add_cos_sq y]

theorem readout_chord (M : Readout A) (x y : ℝ) :
    ‖root (prob M x) - root (prob M y)‖ ≤ |x-y| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,sq_abs]
  have h := M.complete (Real.cos x-Real.cos y) (Real.sin x-Real.sin y)
  refine le_trans ?_ (h.le.trans (rotation x y))
  apply Finset.sum_le_sum
  intro i _
  simp only [PiLp.sub_apply,root,Real.norm_eq_abs,sq_abs]
  exact observation _ _ _ _ _ _ _ _

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `coherent` in A qubit rotation followed by any of the constructed isometries is admissible. -/
def coherent (L : Phase E) (M : Readout A) : Sensor E A where
  law x := prob M (L.eval x)
  normalized _ := normalized _ _
  chord x y := (readout_chord M _ _).trans (by rw [← map_sub]; exact L.bound _)

theorem coherent_law (L : Phase E) (M : Readout A) (x : E) :
    (coherent L M).law x = prob M (L.eval x) := rfl

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
