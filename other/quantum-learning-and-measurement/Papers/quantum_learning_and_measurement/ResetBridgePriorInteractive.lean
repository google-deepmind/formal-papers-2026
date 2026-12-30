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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorEvents

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
open QuantumLearning.Block QuantumLearning.Block.Lower QuantumLearning.Block.Last
variable {B A T P κ Ω : Type}
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype P] [DecidableEq P] [Nonempty P]
  [Fintype κ] [DecidableEq κ] [Fintype Ω]
  {ε γ N : ℝ} {n r : ℕ} {pre : Earlier T}
variable {W : Type} [MeasurableSpace W]

open Real
variable {p : Source B (T × A) → Set W → ℝ}

theorem interaction (h : Interactive (pre.start A) r n p) (hb : 2 ≤ Fintype.card B)
    (hr : 1 ≤ r) (he : 0 < ε) (he' : 48 * gain * ε < 1) (hγ : 0 < γ)
    {Y : W → Mat (B × T × A)} (hm : Measurable Y)
    (hs : ∀ X, 1 / 2 + γ ≤ (h.simulate.law X).real {y | pre.dist X.val (Y y) / 2 ≤ ε}) :
    let D : ℝ := Fintype.card (B × T × A)
    max (D^2) (D^3 / √r) / (12 * factor γ * ε^2) ≤ n := by
  refine combine hr (Nat.cast_nonneg n) he hγ
    (arbitrary h.simulate hb he he' hγ (tester pre B A) Y ?_ hm ?_)
  · intro X Z y
    refine ((tester pre B A).triangle X Z (Y y)).trans ?_
    exact add_le_add ((tester_le pre X Z).trans (half_le_self (norm_nonneg _))) le_rfl
  · intro X
    exact (hs X).trans_eq (h.simulate.law_real X (measurableSet_le
      (((pre.dist_continuous X.val).div_const 2).measurable.comp hm) measurable_const))

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
