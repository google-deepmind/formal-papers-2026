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

public import Papers.quantum_learning_and_measurement.ReceiverSkyTuned

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An executable Hamiltonian experiment for the two uncertain signals
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : Set E} {a b : E} {q : ℝ} {N : Submodule ℝ E}

theorem spin_guarantee (hq : 0 ≤ q) (ho : q ≤ 1) (hs : supported A B a b N q)
    (hd : 3 * (π / 2) ≤ rangeOf a b N) :
    ∃ (r : E → ℝ) (hr : paid r),
      (∀ x ∈ A, ∀ z ∈ N, arcValue (edge q) ≤ (spinExperiment hr (edge q)).law (x+z) false) ∧
      (∀ y ∈ B, ∀ z ∈ N, arcValue (edge q) ≤ (spinExperiment hr (edge q)).law (y+z) true) := by
  obtain ⟨r,hr,ha,hb⟩ := arc_control ho hs hd
  obtain ⟨he,he'⟩ := edge_range hq ho
  refine ⟨r,hr,?_,?_⟩
  · intro x hx z hz
    rw [(spin_law hr _ _).1,arc_response he he' _ (tone_unit _),arcValue]
    have h := ripple_lower he (ha x hx z hz) ((Complex.re_le_norm _).trans_eq (tone_unit _))
    linarith only [h]
  · intro y hy z hz
    rw [(spin_law hr _ _).2,arc_response he he' _ (tone_unit _),arcValue]
    have h := hb y hy z hz
    have ht := ripple_lower he (show edge q ≤ -(tone (2*r (y+z))).re by linarith only [h])
      ((neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (tone_unit _)))
    rw [ripple_sign] at ht
    linarith only [ht]

theorem spin_hamiltonian (hq : 0 ≤ q) (ho : q ≤ 1) (hs : supported A B a b N q)
    (hd : 3 * (π / 2) ≤ rangeOf a b N) :
    ∃ (f : E → Qubit) (h : Run E Qubit f (fun x y => ‖x-y‖)),
        familyGuarantee A B N (experiment h countBasis) (arcValue (edge q)) := by
  obtain ⟨r,hr,h₁,h₂⟩ := spin_guarantee hq ho hs hd
  exact ⟨_,Run.relax hr (spin_run r (crest (edge q))),from_conditional
    (spinExperiment hr (edge q)) le_rfl h₁ h₂⟩

theorem quarter_beyond_linear (hs : supported A B a b N (1 / 2))
    (he : spansErrors A B a b (1 / 2)) (hd : 3 * (π / 2) ≤ rangeOf a b N) :
    (∃ (f : E → Qubit) (h : Run E Qubit f (fun x y => ‖x-y‖)),
       familyGuarantee A B N (experiment h countBasis) 0.97822531) ∧
    (∀ (L : Phase E) (M : Readout Bool) (p : ℝ),
       familyGuarantee A B N (coherent L M) p → p < 0.85355340) := by
  obtain ⟨f,h,hf⟩ := spin_hamiltonian (by norm_num) (by norm_num) hs hd
  have hc : edge (1/2) = splitFactor := by
    rw [edge,show (1:ℝ)/2*(π/2)=π/4 by ring,Real.cos_pi_div_four,splitFactor]
  constructor
  · refine ⟨f,h,?_⟩
    rw [hc] at hf
    intro x hx y hy t ht
    exact quarter_probabilities.2.2.1.le.trans (hf x hx y hy t ht)
  · intro L M p hp
    have hb := linear_upper (by norm_num) (by norm_num) he N L M hp
    rw [clip,min_eq_right (by linarith [Real.pi_pos]),win,
      show (1-1/2)*(π/2)=π/4 by ring,Real.sin_pi_div_four] at hb
    exact hb.trans_lt quarter_probabilities.1.2

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
