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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorJoint

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

omit [Fintype κ] [DecidableEq κ] in
theorem shifted (e : Experiment κ Ω) (i : κ) (g a : ℝ) :
    (∑ y, e.p y * (2*g + a * e.increment y i)^2) =
       4*g^2 + a^2 * ∑ y, e.p y * e.increment y i ^ 2 := by
  have he (y : Ω) : e.p y * (2*g + a * e.increment y i)^2 =
      4*g^2 * e.p y + (4*g*a) * (e.p y * e.increment y i) +
        a^2 * (e.p y * e.increment y i ^ 2) := by ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum,e.total,e.centered,
    mul_zero,add_zero,mul_one]

omit [DecidableEq κ] in
theorem joint_energy (e : Experiment κ Ω) (g : κ → ℝ) (a : ℝ) :
    (∑ i, ∑ y, e.p y * (2*g i + a * e.increment y i)^2) =
       4 * (∑ i, g i ^ 2) + a^2 * e.info := by
  simp only [shifted,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [Finset.sum_comm,e.info_eq]
  simp only [Finset.mul_sum]

omit [DecidableEq κ] in
theorem young (e : Experiment κ Ω) (g : κ → ℝ) (a c : ℝ) (b : Ω → κ → ℝ) :
    2*c * (∑ i, ∑ y, b y i * (a * e.p y * (2*g i + a * e.increment y i))) ≤
      a^2 * (∑ y, e.p y * ∑ i, b y i ^ 2) + c^2 * (4 * (∑ i, g i ^ 2) + a^2 * e.info) := by
  rw [← joint_energy]
  have hmain : (∑ y, e.p y * ∑ i, b y i ^ 2) =
      ∑ i, ∑ y, e.p y * b y i ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hmain]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => ?_
  have h := mul_nonneg (e.nonneg y) (sq_nonneg (a*b y i - c * (2*g i + a*e.increment y i)))
  linarith only [h]

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
