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

public import Papers.quantum_learning_and_measurement.WordDistanceConfidence

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Why the single-round acceptance gap need not determine the number of trials
-/

noncomputable section
namespace QuantumLearning.WordDistance

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate


open Receiver.Decision

/-- `toss` is given by `if a then p else 1-p`. -/
def toss (p : ℝ) (a : Bool) : ℝ := if a then p else 1-p

theorem toss_law {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : Law (toss p) := by
  constructor
  · intro i
    cases i
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  · simp [toss]

theorem fair_change {q : ℝ} (hq : 0 ≤ q) :
    (Real.sqrt q - Real.sqrt (1/2))^2 ≤ 2*(q-1/2)^2 := by
  have h : 1/2 ≤ (Real.sqrt q + Real.sqrt (1/2))^2 := by
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg (1/2))
      (le_add_of_nonneg_left (Real.sqrt_nonneg q)) 2
    rwa [Real.sq_sqrt (by norm_num)] at he
  have he : q-1/2=(Real.sqrt q+Real.sqrt (1/2))*(Real.sqrt q-Real.sqrt (1/2)) := by
    rw [← sq_sub_sq,Real.sq_sqrt hq,Real.sq_sqrt (by norm_num)]
  rw [he,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.sqrt q-Real.sqrt (1/2)))]

theorem two_coins {p : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 2)) :
    p/2 ≤ distSq (toss 0) (toss p) ∧ distSq (toss (1/2)) (toss (1/2+p)) ≤ 2*p^2 := by
  have h0 := hp.1
  have h1 := hp.2
  constructor
  · simp [distSq,affinity,toss]
    have he := Real.sq_sqrt (show 0 ≤ 1-p by linarith)
    nlinarith [sq_nonneg (1-Real.sqrt (1-p))]
  · have he := root_sum (toss_law (p := 1/2) (by norm_num))
      (toss_law (p := 1/2+p) (by constructor <;> linarith))
    rw [Fintype.sum_bool] at he
    simp only [toss,ite_true,Bool.false_eq_true,ite_false,show (1:ℝ)-1/2=1/2 by norm_num] at he
    linarith only [he,fair_change (show 0 ≤ 1/2+p by linarith),
      fair_change (show 0 ≤ 1-(1/2+p) by linarith)]

end QuantumLearning.WordDistance


end

end Papers.quantum_learning_and_measurement
