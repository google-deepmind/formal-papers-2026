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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledCompare

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Rational parameters for adaptive redistribution of the call budget
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

/-- `low` in rational parameters for adaptive redistribution of the call budget. -/
def low : ℕ → ℝ
  | 0 => 0.9898705
  | 1 => 0.9923975
  | 2 => 0.9926877
  | 3 => 0.9949486
  | _ => 1

/-- `high` in rational parameters for adaptive redistribution of the call budget. -/
def high : ℕ → ℝ
  | 0 => 100
  | 1 => 1.0026098
  | 2 => 1.0025073
  | 3 => 1.0017169
  | _ => 1

/-- `clean` is given by `0.9949486`. -/
def clean : ℝ := 0.9949486
/-- `discount` is given by `0.9949485`. -/
def discount : ℝ := 0.9949485
/-- `rate` is given by `0.9999475`. -/
def rate : ℝ := 0.9999475
/-- `score` is given by `0.65`. -/
def score : ℝ := 0.65
/-- `fault` is given by `0.000005`. -/
def fault : ℝ := 0.000005

lemma stage (k : ℕ) : 0.9898 ≤ low k ∧ low k ≤ 1 ∧ 1 ≤ high k ∧ high (k+1) ≤ 1.003 := by
  match k with
  | 0 | 1 | 2 | 3 | _+4 => norm_num [low,high]

lemma tail (k : ℕ) (hk : 4 ≤ k) : low k = 1 ∧ high k = 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  exact ⟨rfl,rfl⟩

theorem query_check (k : ℕ) :
    Check (a^2) (high k-low k) (high k-clean*high (k+1)) (clean*(high (k+1)-low (k+1))) := by
  match k with
  | 0 | 1 | 2 | 3 | _+4 => norm_num [Check,low,high,clean,a]

theorem read_check (k : ℕ) (hk : k < 4) :
    Check (1/4) (high k-low k) (high k-score) (score-1) := by
  interval_cases k <;> norm_num [Check,low,high,score]

theorem charge_check :
    (1-fault)/clean + fault*(1.003/0.9898) ≤ 1/discount ∧
    low 0 ≤ rate*discount^2 := by
  norm_num [fault,clean,discount,rate,low]

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
