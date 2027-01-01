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

public import Papers.quantum_learning_and_measurement.ReceiverPart00
public import Papers.quantum_learning_and_measurement.ReceiverPart01
public import Papers.quantum_learning_and_measurement.ReceiverPart02
public import Papers.quantum_learning_and_measurement.ReceiverPart03
public import Papers.quantum_learning_and_measurement.ReceiverPart04
public import Papers.quantum_learning_and_measurement.ReceiverPart05
public import Papers.quantum_learning_and_measurement.ReceiverPart06
public import Papers.quantum_learning_and_measurement.ReceiverPart07
public import Papers.quantum_learning_and_measurement.ReceiverPart08
public import Papers.quantum_learning_and_measurement.ReceiverPart09
public import Papers.quantum_learning_and_measurement.ReceiverPart10
public import Papers.quantum_learning_and_measurement.ReceiverPart11
public import Papers.quantum_learning_and_measurement.ReceiverPart12
public import Papers.quantum_learning_and_measurement.ReceiverPart13
public import Papers.quantum_learning_and_measurement.ReceiverPart14
public import Papers.quantum_learning_and_measurement.ReceiverPart15
public import Papers.quantum_learning_and_measurement.ReceiverPart16
public import Papers.quantum_learning_and_measurement.ReceiverPart17
public import Papers.quantum_learning_and_measurement.ReceiverPart18
public import Papers.quantum_learning_and_measurement.ReceiverPart19

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# All 199 possible interior readout times
-/

noncomputable section
namespace QuantumLearning.Receiver


theorem all_boundaries (k : ℕ) (hl : 1 ≤ k) (hu : k < 200) :
    EndBounds distances allowance cutCeiling k := by
  by_cases h : k < 11
  · exact interval00 k (by omega) h
  have lower0 : 11 ≤ k := by omega
  clear h
  by_cases h : k < 21
  · exact interval01 k (by omega) h
  have lower1 : 21 ≤ k := by omega
  clear h
  by_cases h : k < 31
  · exact interval02 k (by omega) h
  have lower2 : 31 ≤ k := by omega
  clear h
  by_cases h : k < 41
  · exact interval03 k (by omega) h
  have lower3 : 41 ≤ k := by omega
  clear h
  by_cases h : k < 51
  · exact interval04 k (by omega) h
  have lower4 : 51 ≤ k := by omega
  clear h
  by_cases h : k < 61
  · exact interval05 k (by omega) h
  have lower5 : 61 ≤ k := by omega
  clear h
  by_cases h : k < 71
  · exact interval06 k (by omega) h
  have lower6 : 71 ≤ k := by omega
  clear h
  by_cases h : k < 81
  · exact interval07 k (by omega) h
  have lower7 : 81 ≤ k := by omega
  clear h
  by_cases h : k < 91
  · exact interval08 k (by omega) h
  have lower8 : 91 ≤ k := by omega
  clear h
  by_cases h : k < 101
  · exact interval09 k (by omega) h
  have lower9 : 101 ≤ k := by omega
  clear h
  by_cases h : k < 111
  · exact interval10 k (by omega) h
  have lower10 : 111 ≤ k := by omega
  clear h
  by_cases h : k < 121
  · exact interval11 k (by omega) h
  have lower11 : 121 ≤ k := by omega
  clear h
  by_cases h : k < 131
  · exact interval12 k (by omega) h
  have lower12 : 131 ≤ k := by omega
  clear h
  by_cases h : k < 141
  · exact interval13 k (by omega) h
  have lower13 : 141 ≤ k := by omega
  clear h
  by_cases h : k < 151
  · exact interval14 k (by omega) h
  have lower14 : 151 ≤ k := by omega
  clear h
  by_cases h : k < 161
  · exact interval15 k (by omega) h
  have lower15 : 161 ≤ k := by omega
  clear h
  by_cases h : k < 171
  · exact interval16 k (by omega) h
  have lower16 : 171 ≤ k := by omega
  clear h
  by_cases h : k < 181
  · exact interval17 k (by omega) h
  have lower17 : 181 ≤ k := by omega
  clear h
  by_cases h : k < 191
  · exact interval18 k (by omega) h
  have lower18 : 191 ≤ k := by omega
  clear h
  exact interval19 k (by omega) hu

end QuantumLearning.Receiver

end

end Papers.quantum_learning_and_measurement
