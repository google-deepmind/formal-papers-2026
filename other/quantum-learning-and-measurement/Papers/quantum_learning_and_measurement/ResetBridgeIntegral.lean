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

public import Papers.quantum_learning_and_measurement.ResetBridgeSchedules
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrating the single singular factor

Compare on each half of the open segment with an explicit square-root
primitive. The endpoints need only continuity.
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {p : ℝ → ℝ} {a c : ℝ}

lemma increasing_half (hp : Continuous p)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ d, HasDerivAt p d t ∧ 0 ≤ d) :
    p 0 ≤ p (1/2) := by
  have hm : MonotoneOn p (Set.Icc 0 (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hp.continuousOn
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,h,_⟩ := hd t ht
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,h,h'⟩ := hd t ht
      rwa [h.deriv]
  exact hm ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num)

lemma half_segment (hp : Continuous p)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ d, HasDerivAt p d t ∧
      |d| ≤ a / Real.sqrt (2 * t) + 2 * c) :
    |p (1/2) - p 0| ≤ a + c := by
  let f := fun t : ℝ => a * Real.sqrt (2*t) + 2*c*t
  have hc : Continuous f := by unfold f; fun_prop
  have hv (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) (1/2)) :
      HasDerivAt f (a / Real.sqrt (2*t) + 2*c) t := by
    have h : HasDerivAt (fun s => 2*s) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
    have h' := (h.sqrt (mul_pos (by norm_num) ht.1).ne').const_mul a
    convert h'.add ((hasDerivAt_id' t).const_mul (2*c)) using 1
    ring
  have h₁ : f 0 - p 0 ≤ f (1/2) - p (1/2) := by
    apply increasing_half (hc.sub hp)
    intro t ht
    obtain ⟨d,h,h'⟩ := hd t ht
    exact ⟨_,(hv _ ht).sub h,sub_nonneg.mpr ((le_abs_self d).trans h')⟩
  have h₂ : f 0 + p 0 ≤ f (1/2) + p (1/2) := by
    apply increasing_half (hc.add hp)
    intro t ht
    obtain ⟨d,h,h'⟩ := hd t ht
    exact ⟨_,(hv _ ht).add h,by linarith only [(neg_le_abs d).trans h']⟩
  have hl : f 0 = 0 := by simp [f]
  have hr : f (1/2) = a+c := by unfold f;norm_num;ring
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem full_segment (hp : Continuous p)
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ d, HasDerivAt p d t ∧
      |d| ≤ a / Real.sqrt (2 * min t (1 - t)) + 2 * c) :
    |p 1 - p 0|/2 ≤ a+c := by
  have h₁ : |p (1/2) - p 0| ≤ a+c := by
    apply half_segment hp
    rintro t ⟨ht,ht'⟩
    simpa only [min_eq_left (show t ≤ 1-t by linarith)] using hd t ⟨ht,by linarith⟩
  have h₂ : |p (1/2) - p 1| ≤ a+c := by
    let q := fun t : ℝ => p (1-t)
    have hh : |q (1/2) - q 0| ≤ a+c := by
      apply half_segment (hp.comp (continuous_const.sub continuous_id'))
      rintro t ⟨ht,ht'⟩
      obtain ⟨d,h,h'⟩ := hd (1-t) ⟨by linarith,by linarith⟩
      rw [sub_sub_cancel,min_eq_right (by linarith)] at h'
      refine ⟨_,h.comp t ((hasDerivAt_const t 1).sub (hasDerivAt_id' t)),?_⟩
      simpa using h'
    simpa only [q,sub_zero,show (1:ℝ)-1/2=1/2 by ring] using hh
  rw [abs_sub_comm] at h₂
  linarith only [abs_sub_le (p 1) (p (1/2)) (p 0),h₁,h₂]

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
