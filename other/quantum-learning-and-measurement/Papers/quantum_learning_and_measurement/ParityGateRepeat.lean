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

public import Papers.quantum_learning_and_measurement.ParityGateRoutine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Separate two-call experiments followed by their parity
-/

noncomputable section
namespace QuantumLearning.SwitchParity

open Set Filter Topology
open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
    InnerProductSpace

variable {n : ℕ}

/-- `recordMean` is given by `∑ j, (bitSign j:ℂ)*p a j`. -/
def recordMean (p : Report n) (a : Assignment n) :=
  ∑ j, (bitSign j:ℂ)*p a j

lemma mix_sign (u v : Bool) :
    (bitSign (u ^^ v) : ℂ) = (bitSign u:ℂ)*(bitSign v:ℂ) := by
  cases u <;> cases v <;> norm_num [bitSign]

lemma sum_mean (q : Read → Report n) (a : Assignment n) :
    recordMean (collectPaths q) a = ∑ r, recordMean (q r) a := by
  simp only [recordMean,collectPaths,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma final_mean (w : Assignment n → ℂ) (g : Bool) (a : Assignment n) :
    recordMean (say g (coin w)) a = (bitSign g:ℂ)*w a := by
  simp [recordMean,say,coin,Matrix.trace_smul]

theorem repeat_pairs (R : Recipe) (S : Finset (Fin n)) (s : Stage (n := n))
    (hs : ∀ i ∈ S, s i = .fresh) (g : Bool) (w : Assignment n → ℂ) :
    ∃ p, Lab n s (straight n) (coin w) p ∧
      ∀ a, recordMean p a = (bitSign g:ℂ)*w a*∏ i ∈ S, R.signed (a i) := by
  induction S using Finset.induction_on generalizing s g w with
  | empty =>
    refine ⟨_,.finish g (coin w),fun a => ?_⟩
    rw [final_mean,Finset.prod_empty,mul_one]
  | @insert i S hi ih =>
    have ht : ∀ j ∈ S, advancePair s i j = .fresh := by
      intro j hj
      have hne : j ≠ i := ne_of_mem_of_not_mem hj hi
      rw [advancePair,Function.update_of_ne hne,Function.update_of_ne hne]
      exact hs _ (Finset.mem_insert_of_mem hj)
    have hq (r : Read) := ih (advancePair s i) ht (g ^^ r.1) (fun a => w a*R.prob (a i) r)
    choose q hq hr using hq
    refine ⟨_,run_pair R w i (hs _ (Finset.mem_insert_self _ _)) q hq,fun a => ?_⟩
    rw [sum_mean,Finset.prod_insert hi,Recipe.signed,response]
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hr,mix_sign,Recipe.prob]
    ring

end QuantumLearning.SwitchParity

end

end Papers.quantum_learning_and_measurement
