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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffDetection
public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffKnown
public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffForeground
public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffOffset
public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffDrift
public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffCombined
public import Papers.quantum_learning_and_measurement.ReceiverDecisionCutoffCurvature

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All six operational error thresholds and the comparison at 0.01 per cent
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Drift.Cutoff

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `Boundary` is given by `∀ δ : ℝ, 0 ≤ δ → δ ≤ 2 → ((δ < cutoff a → Better m δ averageSuccess ∧
Better m δ eitherSign) ∧ (cutoff b ≤ δ → ¬ Better m δ averageSuccess ∧ ¬ Better m δ
eitherSign))`. -/
def Boundary (m : Mask) (a b : ℕ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 2 →
    ((δ < cutoff a → Better m δ averageSuccess ∧ Better m δ eitherSign) ∧
     (cutoff b ≤ δ → ¬ Better m δ averageSuccess ∧ ¬ Better m δ eitherSign))

theorem boundary {a b : ℕ} {m : Mask} (h : Thresholds m a b) : Boundary m a b := by
  intro δ hd hu
  obtain ⟨ha,_,hb⟩ := exact_test m hd hu
  rw [ha,hb]
  constructor
  · intro hl
    exact ⟨separated h hd hl,separated h hd hl⟩
  · intro hh
    simp [Identify,masked h hh]

theorem boundaries :
    Boundary knownOnly 100995849767146165469 100995849767146165470 ∧
    Boundary foreground 100623811269651780983 100623811269651780984 ∧
    Boundary offset 1135928586452451496 1135928586452451497 ∧
    Boundary drift 12157093131954391 12157093131954392 ∧
    Boundary combined 11719782899896141 11719782899896142 ∧
    Boundary curvature 17508144507487 17508144507488 :=
  ⟨boundary boundKnown,
   boundary boundForeground,
   boundary boundOffset,
   boundary boundDrift,
   boundary boundCombined,
   boundary boundCurvature⟩

theorem fixed_error :
    Better combined (1/10000) eitherSign ∧
      ¬ Better curvature (1/10000) averageSuccess := by
  constructor
  · exact ((boundary boundCombined _ (by norm_num) (by norm_num)).1
      (by norm_num [cutoff,units])).2
  · exact ((boundary boundCurvature _ (by norm_num) (by norm_num)).2
      (by norm_num [cutoff,units])).1

end QuantumLearning.Receiver.Decision.Drift.Cutoff


end

end Papers.quantum_learning_and_measurement
