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

public import Papers.quantum_learning_and_measurement.GateTetraSeparation
public import Papers.quantum_learning_and_measurement.ResetBridgeGap
public import Papers.quantum_learning_and_measurement.PaperWitnessPhysicalExposure
public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleHistory
public import Papers.quantum_learning_and_measurement.ReceiverLimitWorst

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Evaluate the four unconditional constructions on individual inputs.
For the storage comparison both competing protocols are attained. -/

open Matrix Phase Phase.UnitaryMemory
open scoped Real ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperWitness.Constructions


open GateTetra in
theorem rotations :
    ∃ H : Label → Mat (Slots 2 D), JointTester H ∧
      (H 0 * copies 2 (choiOp (gate 0))).trace = 1 ∧
      (H 0 * copies 2 (choiOp (gate 3))).trace = 0 ∧
      0 < 1 - optimum := by
  obtain ⟨_,⟨H,ht,h⟩,_,he,_⟩ := GateTetra.separation
  exact ⟨H,ht,by simpa using h 0 0,by simpa using h 0 3,lt_trans (by norm_num) he⟩

open GatePair GatePair.Gap GatePair.Gap.Check in
theorem archive :
    Tree.exactCalls 234 sixOrders.tree ∧
    ∃ v w, sixOrders.qubits true false Tree.prior v ∧
      sixOrders.general false false Tree.prior w ∧ 34/10000000 < v-w := by
  obtain ⟨v,hv,_,hu⟩ := physical_gap
  obtain ⟨_,_,_,_,_,calls,_⟩ := six_order_experiment
  have hw := (sixOrders.optimal false false Tree.prior).1.1
  exact ⟨calls,v,_,hv,hw,(hu _ hw).2⟩

open Receiver Receiver.Decision Receiver.Grain in
theorem sky :
    let last := 2*finish + flight
    ∃ R : Receiver.Decision.Sensor (Tape Times) Bool, Lab R ∧ R.law (steady 1) true = 0 ∧
      50001/10^73 ≤ averageSuccess R (received last (π/6)) (steady 1) - 1/2 ∧
      (9625/10000)*circularOptimum < secured := by
  obtain ⟨R,hr,h₀,g,h⟩ := same_radiation
  have hs : steady 1 ∈ constantSky := ⟨1,rfl⟩
  obtain ⟨_,_,_,h₁,_⟩ := h (2*finish + flight) (π/6) Physical.offset Physical.offset_norm
  exact ⟨R,hr,h₀ _ hs,h₁ _ hs,g⟩

open Receiver Receiver.Robust

/-- `gain` in the companion construction. -/
def gain (w : Fit) (δ c : ℝ) :=
  let q : Fit := (1,-1)
  let ps := field δ points
  ∃ gs f s, gs.flatten = ps ∧ gs.map List.length = [46,38,33,37,46] ∧
    grouped gs = selected ∧ Survey (prescribed w) q gs f s ∧ Selective f 1 ∧
    (∀ d, f d 0 = 0) ∧ 0 < s ∧ c * best (Survey arbitrary q [ps]) singleTiming.fit < 1/s

theorem positive_design {w : Fit} {δ c : ℝ} (hd : 0 ≤ δ) (h : improves w δ c) :
    gain w δ c := by
  obtain ⟨_,ho,hp⟩ := example_legal hd
  exact h _ (1,-1) ho hp

theorem both_errors :
    ∃ w, Inside storeFit.center storedRadius w ∧
      gain w (1/10000) (466886/100000) ∧ gain w (1/1000) (40189/10000) := by
  obtain ⟨w,hw,_,_,h₁,h₂⟩ := shared_error
  exact ⟨w,hw,positive_design (by norm_num) h₁,positive_design (by norm_num) h₂⟩


end QuantumLearning.PaperWitness.Constructions
end

end Papers.quantum_learning_and_measurement
