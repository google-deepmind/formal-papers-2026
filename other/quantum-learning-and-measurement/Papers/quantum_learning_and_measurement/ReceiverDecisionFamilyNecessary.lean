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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionFamilyDistance

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Worst-case upper bounds without assuming the worst waveform occurs
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real


universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set E} {N : Submodule ℝ E}


theorem sin_gap (x y : ℝ) (h : x ≤ y) : Real.sin y ≤ Real.sin x + (y-x) := by
  have hb := Real.abs_sin_sub_sin_le y x
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hb
  linarith only [(le_abs_self _).trans hb]

theorem square_gap (x y : ℝ) (h : x ≤ y) :
    Real.sin y^2 ≤ Real.sin x^2 + 2*(y-x) := by
  have ha := Real.abs_sin_sub_sin_le y x
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at ha
  have hb : |Real.sin y + Real.sin x| ≤ 2 := by
    exact (abs_add_le _ _).trans (by linarith only [Real.abs_sin_le_one y,Real.abs_sin_le_one x])
  have hc := mul_le_mul ha hb (abs_nonneg _) (sub_nonneg.mpr h)
  rw [← abs_mul] at hc
  linarith only [(le_abs_self _).trans hc]

theorem calibrated_upper (hs : S.Nonempty) (hb : Small S N) (R : Sensor E Bool)
    {p : ℝ} (hp : ∀ e ∈ S, ∀ x ∈ N, p ≤ averageSuccess R e x) :
    p ≤ (1+Real.sin (least S N))/2 := by
  have h : 2*p-1-Real.sin (least S N)+least S N ≤ least S N := by
    apply greatest hs
    intro e he
    have a := success_bound R e N (hp e he)
    rw [odds,separation,clip,min_eq_left (hb _ he)] at a
    linarith only [a,sin_gap _ _ (lower N he)]
  linarith only [h]

theorem uncalibrated_upper (hs : S.Nonempty) (hb : Small S N) {R : Sensor E Bool}
    (ha : apparatus.{u} R) {p : ℝ}
    (hp : ∀ e ∈ S, ∀ x ∈ N, p ≤ randomSign R e x) :
    p ≤ (1+Real.sin (least S N)^2)/2 := by
  have h : (2*p-1-Real.sin (least S N)^2)/2+least S N ≤ least S N := by
    apply greatest hs
    intro e he
    have a := random_upper ha (hp e he)
    rw [signOdds,separation,clip,min_eq_left (hb _ he)] at a
    linarith only [a,square_gap _ _ (lower N he)]
  linarith only [h]

end QuantumLearning.Receiver.Decision.Family


end

end Papers.quantum_learning_and_measurement
