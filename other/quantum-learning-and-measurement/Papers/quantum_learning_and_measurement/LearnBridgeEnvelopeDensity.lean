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

public import Papers.quantum_learning_and_measurement.LearnBridgeIsolation
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A common integrable error bound on sufficiently short time cells
-/

open MeasureTheory Set
noncomputable section
namespace QuantumLearning.Control.Spin
open Probe

variable {f w : ℝ → ℝ} {l r u v ε δ : ℝ}

/-- `clip` is given by `max (-1) (min 1 x)`. -/
def clip (x : ℝ) := max (-1) (min 1 x)

theorem clip_bound (x : ℝ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_error {x y : ℝ} (hy : |y| ≤ 1) :
    |clip x-y| ≤ |x-y| := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  unfold clip
  rcases le_total x (-1) with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, abs_of_nonpos (by linarith : -1-y ≤ 0),
      abs_of_nonpos (by linarith : x-y ≤ 0)]
    linarith
  rcases le_total x 1 with h' | h'
  · rw [min_eq_right h', max_eq_right h]
  rw [min_eq_left h', max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
    abs_of_nonneg (by linarith : 0 ≤ 1-y), abs_of_nonneg (by linarith : 0 ≤ x-y)]
  linarith

theorem integrable_envelope (hf : Envelope f) (l r : ℝ) : IntegrableOn f (Ico l r) := by
  have hh : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico l r) :=
    continuous_const.integrableOn_Icc.mono_set Ico_subset_Icc_self
  exact Integrable.mono' hh hf.1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hf.2 t)

/-- `Dominates` is given by `∀ u v, l ≤ u → u ≤ v → v ≤ r → v-u < δ → ∃ x : ℝ, |x| ≤ 1 ∧ ∀ t ∈ Ico
u v, |x - f t| ≤ w t`. -/
def Dominates (f w : ℝ → ℝ) (l r δ : ℝ) :=
  ∀ u v, l ≤ u → u ≤ v → v ≤ r → v-u < δ →
    ∃ x : ℝ, |x| ≤ 1 ∧ ∀ t ∈ Ico u v, |x - f t| ≤ w t

theorem smooth_domination (hf : Envelope f) (hlr : l ≤ r) (hε : 0 < ε) :
    ∃ w : ℝ → ℝ, IntegrableOn w (Ico l r) ∧ (∫ t in Ico l r, w t) ≤ ε ∧
      ∃ δ > 0, Dominates f w l r δ := by
  have hi := integrable_envelope hf l r
  obtain ⟨h,_,herr,hc,hh⟩ := Integrable.exists_hasCompactSupport_integral_sub_le hi (half_pos hε)
  let η := ε / 2 / (r-l+1)
  have hpos : 0 < r-l+1 := by linarith
  have hη : 0 < η := by unfold η; positivity
  have hu : UniformContinuousOn h (Icc l r) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  have hh₁ : IntegrableOn (fun t => ‖f t - h t‖) (Ico l r) := (Integrable.sub hi hh).norm
  have hh₂ : IntegrableOn (fun _ : ℝ => η) (Ico l r) :=
    continuous_const.integrableOn_Icc.mono_set Ico_subset_Icc_self
  refine ⟨fun t => ‖f t - h t‖ + η, Integrable.add hh₁ hh₂, ?_, δ,hδ,?_⟩
  · rw [integral_add hh₁ hh₂, setIntegral_const, Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr hlr), smul_eq_mul]
    have he : (r-l+1)*η = ε/2 := mul_div_cancel₀ _ hpos.ne'
    nlinarith
  intro u v hu₁ hu₂ hv hl
  refine ⟨clip (h u),clip_bound _, fun t ht => ?_⟩
  have hd' : dist u t < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1)]
    linarith [ht.2]
  have hab := hd u ⟨hu₁,hu₂.trans hv⟩ t ⟨hu₁.trans ht.1,ht.2.le.trans hv⟩ hd'
  rw [Real.dist_eq] at hab
  change _ ≤ ‖f t - h t‖ + η
  rw [Real.norm_eq_abs, abs_sub_comm (f t), add_comm]
  exact (clip_error (hf.2 t)).trans ((abs_sub_le _ (h t) _).trans (add_le_add hab.le le_rfl))


end QuantumLearning.Control.Spin
end

end Papers.quantum_learning_and_measurement
