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

public import Papers.quantum_learning_and_measurement.GatePairCall

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharpness for all input pairs and all ancillary dimensions

The hybrid inequality applies even when the two encoded inputs differ.
The equal-input estimate follows by tracing out an arbitrary ancilla.
Thus the isometry constructed for the clipped rule actually attains
the minimum output overlap at each step.
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair

variable {n q : Type} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
  [Nonempty n]

omit [Nonempty n] in
theorem lift_iso {U : Mat n} (h : Uᴴ * U = 1) :
    (U ⊗ₖ (1 : Mat q))ᴴ * (U ⊗ₖ (1 : Mat q)) = 1 := by
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,h,
    Matrix.one_mul,one_kronecker_one]

theorem Gate.probe (U : Gate n) (y : Ket (n × q)) :
    ‖y‖^2 * U.angle.k ≤
      ‖⟪act (U.minus ⊗ₖ (1 : Mat q)) y, act (U.plus ⊗ₖ (1 : Mat q)) y⟫_ℂ‖ := by
  let B : Matrix n q ℂ := Matrix.of fun i j => y (i,j)
  have hy : pureVec B = y := by ext ⟨i,j⟩; rfl
  have ht : (B*Bᴴ).trace = ↑(‖y‖^2) := by
    rw [trace_mul_comm, ← pureVec_inner, hy, self]
  rcases (sq_nonneg ‖y‖).eq_or_lt with h|h
  · rw [← h,zero_mul]; exact norm_nonneg _
  have hρ := (posSemidef_self_mul_conjTranspose B).smul (inv_pos.mpr h).le
  have h' := U.lower hρ (by
    rw [trace_smul,ht,Complex.real_smul,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne')])
  rw [Matrix.smul_mul, Matrix.smul_mul, trace_smul, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr h).le, le_inv_mul_iff₀ h] at h'
  rw [← hy, ← pureKet_act, ← pureKet_act, pureKet_inner, hy]
  exact h'

theorem Gate.converse (U : Gate n) (x y : Ket (n × q)) :
    (Gram.pair x y).cut U.angle ≤
      ‖⟪act (U.minus ⊗ₖ (1 : Mat q)) x, act (U.plus ⊗ₖ (1 : Mat q)) y⟫_ℂ‖ := by
  let L := U.minus ⊗ₖ (1 : Mat q)
  let R := U.plus ⊗ₖ (1 : Mat q)
  have hl : Lᴴ * L = 1 := lift_iso U.left
  have hr : Rᴴ * R = 1 := lift_iso U.right
  have he : Gram.pair (act L x) (act L y) = Gram.pair x y := by
    exact Gram.ext (iso_sq hl x) (iso_sq hl y) (congrArg norm (act_isometric hl x y))
  rw [← he]
  exact hybrid U.angle (act L x) (act L y) (act R y)
    ((iso_sq hr y).trans (iso_sq hl y).symm)
    (by rw [iso_sq hl]; exact U.probe y)

/-- `Gate.values` in sharpness for all input pairs and all ancillary dimensions. -/
def Gate.values (U : Gate n) (G : Gram) : Set ℝ :=
  {c | ∃ (q : Type) (f : Fintype q) (d : DecidableEq q),
    letI := f
    letI := d
    ∃ x y : Ket (n × q), Gram.pair x y = G ∧
      ‖⟪act (U.minus ⊗ₖ (1 : Mat q)) x,act (U.plus ⊗ₖ (1 : Mat q)) y⟫_ℂ‖ = c}

theorem Gate.optimal (U : Gate n) (G : Gram) : IsLeast (U.values G) (G.cut U.angle) := by
  obtain ⟨v,hv,he⟩ := U.encode G
  refine ⟨⟨n ⊕ n,inferInstance,inferInstance,v false,v true,hv.pair_eq,he⟩,?_⟩
  rintro _ ⟨q,f,d,x,y,hxy,rfl⟩
  rw [← hxy]
  exact U.converse x y

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
