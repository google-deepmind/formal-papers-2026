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

public import Papers.quantum_learning_and_measurement.CombFactorSpectrum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform control of tester output errors

The independent Bell tester gives the reverse inequality. Its dimension
is exactly the history dimension, and its wires are proportional to a
unitary matrix.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open scoped Matrix.Norms.Elementwise

/-- `Tester.output` is given by `t.wires * M * t.wiresᴴ`. -/
def Tester.output (t : Tester P G) (M : Sq P ℂ) : Matrix G G ℂ :=
  t.wires * M * t.wiresᴴ

theorem Tester.output_sub (t : Tester P G) (M N : Sq P ℂ) :
    t.output (M - N) = t.output M - t.output N := by
  rw [output, output, output, Matrix.mul_sub, Matrix.sub_mul]

theorem Tester.column_sq (t : Tester P G) (i : history P) :
    ‖ketColumn t.wires i‖^2 ≤ (outputDim P : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  exact t.column_bound i

theorem Tester.pullback_bound (t : Tester P G) {X : Matrix G G ℂ}
    (h : Contraction X) (i j : history P) :
    ‖(t.wiresᴴ * X * t.wires) i j‖ ≤ (outputDim P : ℝ) := by
  have he : (t.wiresᴴ * X * t.wires) i j =
      ⟪ketColumn t.wires i, act X (ketColumn t.wires j)⟫_ℂ := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← ketColumn_mul,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [he]
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)).trans
  linarith only [t.column_sq i, t.column_sq j,
    sq_nonneg (‖ketColumn t.wires i‖ - ‖ketColumn t.wires j‖)]

/-- `testerFactor` is given by `(Fintype.card (history P) : ℝ)^2 * outputDim P`. -/
def testerFactor (P : List Port) : ℝ :=
  (Fintype.card (history P) : ℝ)^2 * outputDim P

theorem testerFactor_nonneg (P : List Port) : 0 ≤ testerFactor P := by
  unfold testerFactor
  positivity

theorem Tester.trace_bound (t : Tester P G) (M : Sq P ℂ) :
    traceNorm (t.output M) ≤ testerFactor P * ‖M‖ := by
  apply traceNorm_le
  intro X hx
  rw [output, trace_pullback]
  exact trace_product_bound _ _ (t.pullback_bound hx)

theorem bell_trace_bound (ha : inputDim P ≠ 0) :
    ∃ t : Tester P (history P), ∀ M : Sq P ℂ,
      traceNorm M ≤ (inputDim P : ℝ) * traceNorm (t.output M) := by
  obtain ⟨t,ht⟩ := exists_bell_tester P ha
  let c : ℂ := Real.sqrt (inputDim P : ℝ)
  have he : star c = c := Complex.conj_ofReal _
  have hc : c * c = (inputDim P : ℂ) := by
    rw [← sq]
    simp [c, ← Complex.ofReal_pow, Real.sq_sqrt]
  have hu : Isometric (c • t.wires) := by
    rw [Isometric, conjTranspose_smul, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc,
      ← Tester.F, ht, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ha), one_smul]
  refine ⟨t, fun M => ?_⟩
  rw [← traceNorm_congr hu M, conjTranspose_smul, he, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hc]
  simpa only [Tester.output, Complex.norm_natCast] using traceNorm_smul_le (inputDim P : ℂ)
      (t.output M)

end QuantumLearning.CombFactor

end

end Papers.quantum_learning_and_measurement
