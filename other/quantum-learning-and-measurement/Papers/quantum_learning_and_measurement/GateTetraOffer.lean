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

public import Papers.quantum_learning_and_measurement.GateTetraCharge
public import Papers.quantum_learning_and_measurement.WordFamilyTensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A normalized positive upper bound at the optimal price
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker


/-- `offer` is given by `(4 * optimum * slack)⁻¹ • book`. -/
def offer : Mat Space := (4 * optimum * slack)⁻¹ • book

/-- `guess` is given by `choiOp (gate g) ⊗ₖ choiOp (gate g)`. -/
def guess (g : Label) : Mat Space := choiOp (gate g) ⊗ₖ choiOp (gate g)

lemma guess_eq (g : Label) : guess g = pure (both g) := by
  rw [guess,pure,both,product_outer]
  rfl

lemma guess_pos (g : Label) : (guess g).PosSemidef := by
  rw [guess_eq]
  exact pure_pos _

lemma optimum_pos : 0 < optimum := by linarith [error_bounds.2]

lemma offer_pos : offer.PosSemidef :=
  book_pos.smul (show 0 ≤ (4 * optimum * slack)⁻¹ by
    exact inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) optimum_pos.le) slack_positive.le))

lemma offer_price {H : Mat Space} (h : Ordered H) : rp H offer = 1 := by
  rw [offer,rp_smul,rp,price_all h,price_scalar,inv_mul_cancel₀]
  exact (mul_pos (mul_pos (by norm_num) optimum_pos) slack_positive).ne'

lemma guess_bound (g : Label) :
    ((4 * optimum) • offer - guess g).PosSemidef := by
  have hx := (Matrix.le_iff.mp (book_dominates g)).smul
    (inv_nonneg.mpr slack_positive.le)
  rw [Complex.coe_smul,smul_sub,smul_smul,inv_mul_cancel₀ slack_positive.ne',one_smul] at hx
  rw [offer,smul_smul,guess_eq]
  have hu : 4 * optimum * (4 * optimum * slack)⁻¹ = slack⁻¹ := by
    have hh := slack_positive.ne'
    have hu := optimum_pos.ne'
    field_simp
  rwa [hu]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
