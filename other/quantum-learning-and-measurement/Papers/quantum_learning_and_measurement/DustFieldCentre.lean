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

public import Papers.quantum_learning_and_measurement.DustFieldOpposition

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The barycentre frame for the entire fourth derivative
-/

noncomputable section
namespace QuantumLearning.Receiver.Grain.Field

open Set Filter Topology
open scoped ComplexConjugate

variable {ι : Type*}

lemma project_cancel (s : Finset ι) (m : ι → ℝ) (x : ι → XYZ) (b : Basis) (t : ℝ)
    (hh : ∀ k, (∑ i ∈ s, m i * x i k t) = 0) :
    dipole s (fun i => (m i:ℂ)) (fun i => project b (x i) t) = 0 := by
  simp only [dipole,project,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have he := congrArg Complex.ofReal (hh k)
  rw [Complex.ofReal_sum,Complex.ofReal_zero] at he
  simp only [Complex.ofReal_mul] at he
  calc
    _ = b k * ∑ i ∈ s, (m i:ℂ)*x i k t := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by rw [he,mul_zero]

variable [DecidableEq ι]

theorem jerk_balance (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis) (t : ℝ) :
    dipole s (fun i => (m i:ℂ)) (fun i => project b (rates s m x v i) t) = 0 := by
  refine project_cancel s m _ b t fun k => ?_
  refine cancel_pairs s m (fun i j => jerk (m j) (x j-x i) (v j-v i) k t) ?_
  intro i j
  simpa only [neg_sub] using reverse_jerk (m i) (m j) (x j-x i) (v j-v i) k t

theorem snap_balance (s : Finset ι) (m : ι → ℝ) (x v : ι → XYZ) (b : Basis) (t : ℝ) :
    dipole s (fun i => (m i:ℂ)) (fun i => project b (changes s m x v i) t) = 0 := by
  refine project_cancel s m _ b t fun k => ?_
  refine cancel_pairs s m (fun i j =>
    snap (m j) (x j-x i) (v j-v i) (planets s m x j - planets s m x i) k t) ?_
  intro i j
  simpa only [neg_sub] using reverse_snap (m i) (m j) (x j-x i) (v j-v i)
    (planets s m x j - planets s m x i) k t

end QuantumLearning.Receiver.Grain.Field


end

end Papers.quantum_learning_and_measurement
