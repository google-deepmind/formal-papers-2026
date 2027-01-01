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

public import Papers.quantum_learning_and_measurement.DustContraction

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Matched calibration of the contact law can leave opposite predictions for capture
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Population

open Set MeasureTheory
open scoped ComplexConjugate



variable {r : ℝ} {c d : ℂ → ℝ} {s : Set ℂ}

/-- `sameOnDisks` is given by `∀ R : ℝ, Measure.map f (volume.restrict (reference R)) =
Measure.map g (volume.restrict (reference R))`. -/
def sameOnDisks (f g : ℂ → ℝ) :=
  ∀ R : ℝ, Measure.map f (volume.restrict (reference R)) =
    Measure.map g (volume.restrict (reference R))

theorem baseline_match (hr : 0 < r) (hc : IntegrableOn c (impact r)) (ε : ℝ)
    {w v : ℂ} (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    captured r (reference r) c (law r ε w) = captured r (reference r) c (law r ε v) := by
  have h := reference_inside hr
  have hm : MeasurableSet (reference r) := measurableSet_closedBall
  rw [split_capture hm h hc (law_integral _ _ _),split_capture hm h hc (law_integral _ _ _),
    weighted_law hr h,weighted_law hr h,wedge_moment hr,wedge_moment hr,hw,hv]

theorem identical_inputs (hr : 0 < r) :
    let c := fun _ : ℂ => (0:ℝ)
    let f := law r variation Complex.I
    let g := law r variation 1
    ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ g ∧
    f ∈ permitted r (1-variation) 1 ∧ g ∈ permitted r (1-variation) 1 ∧
    sameOnDisks f g ∧ captured r (reference r) c f = captured r (reference r) c g ∧
    change r c f < 0 ∧ 0 < change r c g := by
  have hv : 0 ≤ variation := by norm_num [variation]
  have hc := const_integral r 0
  refine ⟨law_smooth _ _ _,law_smooth _ _ _,law_permitted hr Complex.norm_I hv,
    law_permitted hr norm_one hv,?_,baseline_match hr hc variation Complex.norm_I norm_one,
    (negative_change hr hc).2.trans (by norm_num),lt_trans (by norm_num) (positive_change hr hc).1⟩
  intro R
  simpa only [mul_one] using same_distribution R r variation 1

/-- The obstruction concerns the observation supplied, independently of
how a decision is made with that observation. -/
theorem no_sign_rule (hr : 0 < r) {A : Type*} {record : (ℂ → ℝ) → A}
    (h : ∀ f g, sameOnDisks f g →
      captured r (reference r) (fun _ => 0) f = captured r (reference r) (fun _ => 0) g →
      record f = record g)
    (predict : A → ℝ) :
    ∃ f ∈ permitted r (1-variation) 1, ContDiff ℝ ⊤ f ∧
      ((change r (fun _ => 0) f < 0 ∧ 1/2 ≤ predict (record f)) ∨
       (0 < change r (fun _ => 0) f ∧ predict (record f) ≤ 1/2)) := by
  obtain ⟨a,b,c,d,e,i,j,k⟩ := identical_inputs hr
  have hs := h _ _ e i
  rcases le_total (1/2) (predict (record (law r variation Complex.I))) with h₁|h₂
  · exact ⟨_,c,a,Or.inl ⟨j,h₁⟩⟩
  · rw [hs] at h₂
    exact ⟨_,d,b,Or.inr ⟨k,h₂⟩⟩

end QuantumLearning.Receiver.Grain.Population


end

end Papers.quantum_learning_and_measurement
