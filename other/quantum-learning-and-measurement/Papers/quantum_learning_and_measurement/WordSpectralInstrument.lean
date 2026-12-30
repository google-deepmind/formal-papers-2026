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

public import Papers.quantum_learning_and_measurement.WordSpectralQuantum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Purifying positive joint effects without imposing causal constraints
-/

noncomputable section
namespace QuantumLearning.WordSpectral

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
    QuantumLearning.GatePair Real

variable {m : ℕ} {n q d : Type} [Fintype n] [DecidableEq n] [Fintype q] [Fintype d]
  {U V : Mat n} {A : Matrix q (Slots m n) ℂ}
variable {H : q → Mat (Slots m n)} {B : Strategy m n}

/-- `liftTest` is given by `Matrix.of fun i j => CFC.sqrt (H i.1) i.2 j`. -/
def liftTest (H : q → Mat (Slots m n)) : Matrix (q × Slots m n) (Slots m n) ℂ :=
  Matrix.of fun i j => CFC.sqrt (H i.1) i.2 j

omit [Fintype q] in
theorem pin (h : ∀ j, (H j).PosSemidef) (C : Mat (Slots m n)) (j : q) :
    marginal (total (liftTest H) C) j j = (H j * C).trace := by
  let R := CFC.sqrt (H j)
  have hr : Rᴴ * R = H j := by
    rw [show Rᴴ = R from (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (H j))).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ (h j).nonneg
  have he : marginal (total (liftTest H) C) j j = (R * C * Rᴴ).trace := by
    simp only [R,total,trace,diag_apply,marginal,Matrix.of_apply,liftTest,Matrix.mul_apply,
      Matrix.conjTranspose_apply]
  rw [he,trace_mul_comm,← Matrix.mul_assoc,hr]

theorem purified (h : JointTester H) : OnUnits (liftTest H) := by
  apply on_units
  intro X hx
  rw [← marginal_trace]
  have ht : ((∑ j,H j) * copies m (choiOp X)).trace = 1 :=
    h.normalized _ (fun _ => unitary_channel _ hx)
  rw [Matrix.sum_mul,trace_sum] at ht
  exact (Finset.sum_congr rfl fun j _ => pin h.positive _ j).trans ht

end QuantumLearning.WordSpectral


end

end Papers.quantum_learning_and_measurement
