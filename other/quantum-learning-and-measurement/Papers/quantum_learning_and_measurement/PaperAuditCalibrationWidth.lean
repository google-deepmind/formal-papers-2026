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

public import Papers.quantum_learning_and_measurement.LearnBridgeTransfer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Passing from a matrix tolerance to the error of a future test
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last Lower
open scoped Kronecker

universe u

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y H : Mat (B × T × A)}

variable {ε : ℝ}

theorem half_width {D : Type*} [Fintype D] [DecidableEq D] (ρ K : Mat D) :
    Accurate ρ K (ε / 16) ↔
    let C := (ε / 2) • reference ρ (Fintype.card D : ℝ)⁻¹;
    -C ≤ K - ρ ∧ K - ρ ≤ C := by
  unfold Accurate
  rw [show 8 * (ε / 16) = ε / 2 by ring]

/-- Total variation uses half the sum of absolute errors. The nearest
physical fit is controlled against the same set of measurements. -/
theorem projected_at_half_width (hx : pre.Deterministic X)
    (h : let ρ := normalized X
         let C := (ε / 2) • reference ρ (Fintype.card (B × T × A) : ℝ)⁻¹;
         -C ≤ H - ρ ∧ H - ρ ≤ C) :
    pre.dist (rescale H) X / 2 ≤ ε / 2 ∧
    pre.dist X (nearest pre (rescale H)) / 2 ≤ ε ∧
    ∀ {Ω : Type*} [Fintype Ω] (f : Ω → Mat (B × T × A)), Effects pre f →
      (∑ y, |pair (f y) X - pair (f y) (nearest pre (rescale H))|) / 2 ≤ ε := by
  have ha : Accurate (normalized X) H (ε / 16) := (half_width _ _).2 h
  exact ⟨by linarith only [raw_strategy hx ha], all_tests hx ha, fun f hf =>
    all_effects hx ha f hf⟩

end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
