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

public import Papers.quantum_learning_and_measurement.EchoTwoState
public import Papers.quantum_learning_and_measurement.EchoObstructDiamond

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The channel output on the plus input
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace Phase.UnitaryMemory
open QuantumLearning.Block.Lower

/-- `echoTwoPlus` has type `Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2)` in the channel output on the
plus input. -/
def echoTwoPlus : Mat (Fin 2 × Fin 2) →ₗ[ℂ] Mat (Fin 2) where
  toFun C := Matrix.of fun i j => (∑ p, ∑ q, C (i,p) (j,q))/2
  map_add' X Y := by
    ext i j : 1
    simp [Finset.sum_add_distrib, add_div]
  map_smul' z X := by
    ext i j : 1
    simp [← Finset.mul_sum, mul_div_assoc]

theorem echoTwoPlus_apply (C : Mat (Fin 2 × Fin 2)) (i j : Fin 2) :
    echoTwoPlus C i j = (∑ p, ∑ q, C (i,p) (j,q))/2 := rfl

theorem echoTwoPlus_psd {C : Mat (Fin 2 × Fin 2)} (hc : C.PosSemidef) :
    (echoTwoPlus C).PosSemidef := by
  let L : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun i j => if i = j.1 then 1 else 0
  have he : echoTwoPlus C = (1/2 : ℂ) • (L*C*Lᴴ) := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
    simp [echoTwoPlus_apply, L, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;> ring
  rw [he]
  exact (hc.mul_mul_conjTranspose_same L).smul (by
    norm_num [Complex.nonneg_iff] : (0:ℂ) ≤ 1/2)

theorem echoTwoPlus_trace {C : Mat (Fin 2 × Fin 2)} (hc : Channel C) :
    (echoTwoPlus C).trace = 1 := by
  have h (p q : Fin 2) : C (0,p) (0,q) + C (1,p) (1,q) = if p = q then 1 else 0 := by
    simpa [QuantumLearning.CombFactor.traceOut, Fin.sum_univ_two, Matrix.one_apply] using
      congrArg (fun X : Mat (Fin 2) => X p q) hc.2
  have h1 := h 0 0
  have h2 := h 0 1
  have h3 := h 1 0
  have h4 := h 1 1
  simp at h1 h2 h3 h4
  rw [Matrix.trace_fin_two]
  simp only [echoTwoPlus_apply, Fin.sum_univ_two]
  linear_combination (h1 + h2 + h3 + h4)/2

theorem echoTwoPlus_choi (V : Mat (Fin 2)) :
    echoTwoPlus (echoChoi V) = echoPlusOut V := by
  ext i j : 1
  simp [echoTwoPlus_apply, echoPlusOut, echoPlus, echoChoi, choiOp, vecMulVec, choiKet,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem echoTwoPlus_diamond (C B : Mat (Fin 2 × Fin 2)) :
    ‖2 * echoTwoPlus C 0 1 - 2 * echoTwoPlus B 0 1‖ / 4 ≤ echoHalfDiamond C B := by
  have hp : echoPlus.PosSemidef := by
    simpa [echoPlusOut] using echoPlusOut_psd 1
  have ht : echoPlus.trace = 1 := by
    simpa [echoPlusOut] using echoPlusOut_trace (B := 1) (by simp)
  let R : Mat (Fin 2) := Matrix.single 0 0 1
  have hr : R.PosSemidef := by
    have hh := Matrix.posSemidef_conjTranspose_mul_self R
    simpa [R, Matrix.single_mul_single_same] using hh
  have hn : traceNorm (echoPlus ⊗ₖ R) ≤ 1 := by
    rw [traceNorm, CFC.abs_of_nonneg _ (hp.kronecker hr).nonneg,
      Matrix.trace_kronecker, ht, one_mul, Matrix.trace_single_eq_same, Complex.one_re]
  have ha (A : Mat (Fin 2 × Fin 2)) :
      echoAmplified A (echoPlus ⊗ₖ R) (0,0) (1,0) = echoTwoPlus A 0 1 := by
    simp [echoAmplified, echoPlus, R, echoTwoPlus_apply, Fin.sum_univ_two]
    ring
  have hh := bound_entry
    (echoAmplified C (echoPlus ⊗ₖ R) - echoAmplified B (echoPlus ⊗ₖ R)) (0,0) (1,0)
  rw [Matrix.sub_apply, ha, ha] at hh
  rw [← _root_.mul_sub, norm_mul, Complex.norm_ofNat]
  exact le_trans (by linarith only [hh]) (echoHalfDiamond_bound C B hn)

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
