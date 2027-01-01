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

public import Papers.quantum_learning_and_measurement.ResetBridgeCombProcessing

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Physical realization of instruments with both classical and quantum outputs
-/

open Matrix Phase Phase.Metrology QuantumLearning.CombFactor
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Kronecker ComplexConjugate

noncomputable section
namespace QuantumLearning.Reset.Ports

variable {P : List Port} {p : Port} {X : Sq P ℂ}

open QuantumLearning.Block.Last

variable {n k Ω : Type} [Fintype n] [DecidableEq n]
  [Fintype k] [DecidableEq k] [Fintype Ω]
  {K W : Ω → k × n → Matrix k n ℂ} {L : Mat n}
  {φ : Ω → Mat n →ₗ[ℂ] Mat k}


variable {G : Register}

/-- `normalizedWires` is given by `(√(outputDim P) : ℂ)⁻¹ • T.wires`. -/
def normalizedWires (T : Tester P G) :=
  (√(outputDim P) : ℂ)⁻¹ • T.wires

theorem normalization (T : Tester P G) :
    (normalizedWires T)ᴴ * normalizedWires T = (outputDim P : ℂ)⁻¹ • T.F := by
  rw [normalizedWires,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast,Tester.F]

theorem output_eq (T : Tester P G) (ho : outputDim P ≠ 0) (c : Circuit P) (z : ℂ) :
    normalizedWires T * c.scaled z * (normalizedWires T)ᴴ = T.run c z * (T.run c z)ᴴ := by
  rw [Tester.run_eq,conjTranspose_mul,normalizedWires,Circuit.scaled,
    conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,smul_smul,
    Complex.star_def,map_inv₀,Complex.conj_ofReal,← mul_inv,← Complex.ofReal_mul,← sq,
    Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr ho),one_smul,
    Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

theorem filters (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0)
    {F : Sq P ℂ} (hf : tester (portSpace P) F) :
    ∃ T : Tester P (history P), (normalizedWires T)ᴴ * normalizedWires T = F := by
  obtain ⟨T,he⟩ := portTester_realized ha ho hf
  exact ⟨T,by rw [normalization,he,inv_smul_smul₀ (Nat.cast_ne_zero.mpr ho)]⟩

omit [DecidableEq k] in
theorem Instrument.realized {φ : Ω → Sq P ℂ →ₗ[ℂ] Mat k}
    (h : Instrument (Causal P) φ) (ha : inputDim P ≠ 0) (ho : outputDim P ≠ 0) :
    ∃ (T : Tester P (history P))
      (W : Ω → k × history P → Matrix k (history P) ℂ), sumEffect W = 1 ∧
      ∀ y c z, instrument (W y) (T.run c z * (T.run c z)ᴴ) = φ y (c.scaled z) := by
  classical
  obtain ⟨hΩ,hk⟩ := h.nonempty ((Causal.iff_affine ha ho).mpr (proc_one _))
  obtain ⟨F,hf,ht,hL⟩ := h.total
  obtain ⟨T,hT⟩ := filters ha ho (F:=F) ⟨hf,fun X hx =>
    by rw [trace_mul_comm,ht X ((Causal.iff_affine ha ho).mpr hx)]⟩
  obtain ⟨W,hw,hW⟩ := hL _ hT hΩ hk
  refine ⟨T,W,hw,fun y c z => ?_⟩
  rw [← output_eq T ho,hW]

end QuantumLearning.Reset.Ports

end

end Papers.quantum_learning_and_measurement
