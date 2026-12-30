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

public import Papers.quantum_learning_and_measurement.GateTetraStable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One permissible error for every ten thousand labels
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


variable {n : ℕ} {X : Label → Mat Space} {s t : ℝ}

/-- `pass` is given by `expected X E (fun d => if d ≤ m then 1 else 0)`. -/
def pass (X : Label → Mat Space) (E : Panel n) (m : ℕ) :=
  expected X E (fun d => if d ≤ m then 1 else 0)

lemma expectation_bound {E : Panel n} (h : channelFault X s) (hp : ∀ j, (E j).PosSemidef)
    (f k : ℕ → ℝ) (c : ℝ) (he : ∀ d, c * f d ≤ k d) :
    c * expected X E f ≤ expected X E k := by
  simp only [expected,Finset.mul_sum]
  exact Finset.sum_le_sum (fun g _ => Finset.sum_le_sum fun j _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he _) (prob_pos h hp _ _))

lemma failure_formula {E : Panel n} {C : Mat Space → Prop} (he : admissibleOn C E)
    (h : ∀ j, C (X j)) (m : ℕ) :
    1 - pass X E m = expected X E (fun d => 1 - (if d ≤ m then 1 else 0)) := by
  have hx : expected X E (fun _ => 1) - pass X E m =
      expected X E (fun d => 1 - (if d ≤ m then 1 else 0)) := by
    simp only [expected,pass,sub_mul,Finset.sum_sub_distrib]
  rwa [expected_one he h] at hx

lemma ordinary_tail {E : Panel n} (he : admissibleOn memory E)
    (h : channelFault X s) (m : ℕ) :
    (1/2:ℝ)^m * pass X E m ≤ (1 - s*(1-optimum)/2)^n := by
  have hx := cost_moment h he (show 0 < (1/2:ℝ) by norm_num) (by norm_num)
  rw [show (1/2:ℝ)+(1-1/2)*rate s = 1-s*(1-optimum)/2 by unfold rate; ring] at hx
  refine le_trans (expectation_bound h he.1 _ _ _ ?_) hx
  intro d
  split
  next hd =>
    rw [mul_one]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  next => rw [mul_zero]; positivity

lemma perfect_tail (h : channelFault X s) (n m : ℕ) :
    (2:ℝ)^m * (1 - pass X (built effect : Panel n) m) ≤ (1 + (1-s))^n := by
  have hx := effect_moment (n:=n) h (show (1:ℝ) ≤ 2 by norm_num)
  norm_num at hx
  rw [failure_formula (joint_list n) (fun j => (h.2.2 j).1)]
  refine le_trans (expectation_bound h (joint_list n).1 _ _ _ ?_) hx
  intro d
  split
  next => rw [sub_self,mul_zero]; positivity
  next hd =>
    rw [sub_zero,mul_one]
    exact pow_le_pow_right₀ (by norm_num) (le_of_not_ge hd)

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
