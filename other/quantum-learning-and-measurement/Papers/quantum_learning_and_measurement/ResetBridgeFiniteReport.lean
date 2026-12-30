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

public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteWorst
public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteRowsA
public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteRowsB
public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteRowsC
public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteRowsD
public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteRowsE
public import Papers.quantum_learning_and_measurement.ResetBridgeFiniteRowsF

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The worst finite-angle discrepancy over all 402 settings
-/

noncomputable section
namespace QuantumLearning.GatePair.Three.FiniteTest

open Set Filter Topology

/-- `tested` is given by `sampleA ++ sampleB ++ sampleC ++ sampleD ++ sampleE ++ sampleF`. -/
def tested := sampleA ++ sampleB ++ sampleC ++ sampleD ++ sampleE ++ sampleF

theorem size : tested.length = 402 := by
  simp only [tested,List.length_append,checkedA.1,checkedB.1,checkedC.1,
    checkedD.1,checkedE.1,checkedF.1]

theorem validated {w : Row} (h : w ∈ tested) : pass w = true := by
  have hs : tested.all pass = true := by
    simp only [tested,List.all_append,checkedA.2,checkedB.2,checkedC.2,checkedD.2,checkedE.2,
        checkedF.2]
    rfl
  exact List.all_eq_true.mp hs w h

theorem reported_bounds {w : Row} (h : w ∈ tested) :
    Domain probe (prob w) (stop w) ∧
    |limitValue w - atScale w.reportedLimit| ≤ 0.0000000000000006 ∧
    |directValue w - atScale w.reportedDirect| ≤ 0.0000000000000012 ∧
    savedGap w < 0.0000000237 ∧ discrepancy w < 0.0000000237 := by
  obtain ⟨h₀,h₁,h₂,h₃,_,h₄⟩ := agreement w (validated h)
  exact ⟨h₀,h₁,h₂,h₃.trans_lt (by norm_num),h₄.trans_lt (by norm_num)⟩

theorem sharpest_row :
    ∃ w ∈ tested, prob w = 0.28 ∧ stop w = 0 ∧
      savedGap w = 0.000000023683058300 ∧
      0.000000023683059136 ≤ discrepancy w ∧ discrepancy w ≤ 0.000000023683059170 ∧
      ∀ v ∈ tested, savedGap v ≤ savedGap w ∧ discrepancy v ≤ discrepancy w ∧
        (discrepancy v = discrepancy w → prob v = 0.28 ∧ stop v = 0) := by
  obtain ⟨w,hw,hx⟩ := List.any_eq_true.mp contains_peak
  have hm : w ∈ tested := by
    simp only [tested,List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr hw))))
  have hz := validated hm
  obtain ⟨⟨hp,ht⟩,hs,h₁,h₂⟩ := exact_peak w hz hx
  refine ⟨w,hm,hp,ht,hs,h₁,h₂,?_⟩
  intro v hv
  refine ⟨(agreement v (validated hv)).2.2.2.1.trans_eq hs.symm,
    maximal w v hz (validated hv) hx,?_⟩
  intro he
  change distinguished v
  by_contra hn
  linarith only [away v (validated hv) hn,h₁,he]

end QuantumLearning.GatePair.Three.FiniteTest


end

end Papers.quantum_learning_and_measurement
