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

public import Papers.quantum_learning_and_measurement.ReceiverSkyAdaptiveRecord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One qubit beats all finite classical records at three equal uses
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

theorem written_ceiling {P : ℂ → ℝ} {p : ℝ} (h : classicalRecord 3 P)
    (hp : separatesArcs splitFactor P p) : p ≤ 1/2+Real.sqrt 14/8 := by
  obtain ⟨ha,hb⟩ := both_labels h
  have hx : certifiedPath P := all_paths ha
  have hy : certifiedPath (fun z => 1-P z) := all_paths hb
  have hc : folded (fun z => 1-P z) corner = -folded P corner := by unfold folded;ring
  have hw : weigh P + weigh (fun z => 1-P z) = 7 := by unfold weigh;ring
  unfold certifiedPath at hx hy
  rw [hc,abs_neg] at hy
  have h₁ := folded_lower hp corner corner_unit le_rfl
  have ht := h₁.trans (le_abs_self _)
  have hi : Real.sqrt 14 * (2*p-1) ≤ 7/2 := by
    exact (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)).trans
      (by linarith only [hx,hy,hw])
  have hj := mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg 14)
  rw [← mul_assoc,← sq,Real.sq_sqrt (by norm_num)] at hj
  linarith only [hj]

theorem record_gap :
    (∀ (P : ℂ → ℝ) (p : ℝ), classicalRecord 3 P → separatesArcs splitFactor P p →
       p < 0.96770718) ∧
    hasThreeUses (arcP splitFactor) ∧ unitProbability (arcP splitFactor) ∧
    separatesArcs splitFactor (arcP splitFactor) (arcValue splitFactor) ∧
    0.97822531 < arcValue splitFactor := by
  have ha := quarter_cos
  refine ⟨?_,arc_three _,arc_bounded _,arcs_attained (by linarith) (by linarith),
    quarter_probabilities.2.2.1⟩
  intro P p h hp
  apply (written_ceiling h hp).trans_lt
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 14)
  nlinarith only [hh,Real.sqrt_nonneg 14]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
