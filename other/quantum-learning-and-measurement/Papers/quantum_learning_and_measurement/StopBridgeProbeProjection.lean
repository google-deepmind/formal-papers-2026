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

public import Papers.quantum_learning_and_measurement.StopBridgeArcPrice
public import Papers.quantum_learning_and_measurement.ResetBridgeDiamondEcho

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

open QuantumLearning.Block.Lower (traceNorm)
open QuantumLearning.Reset.Testing (Diamond.pure_norm)
namespace Probe
variable {x y : D → ℂ} {δ : ℝ}

/-- `ket` is given by `vecMulVec x (star x)`. -/
def ket (x : D → ℂ) : Mat D := vecMulVec x (star x)
/-- `unit` is given by `star x ⬝ᵥ x = 1`. -/
def unit (x : D → ℂ) := star x ⬝ᵥ x = 1

omit [DecidableEq D] [Fintype D] in
theorem adjoint (x : D → ℂ) : (ket x)ᴴ = ket x := by
  rw [ket,conjTranspose_vecMulVec,star_star]

omit [DecidableEq D] in
theorem unit.trace (hx : unit x) : (ket x).trace = 1 := by
  rw [ket,trace_vecMulVec,dotProduct_comm]
  exact hx

omit [DecidableEq D] in
theorem unit.square (hx : unit x) : ket x * ket x = ket x := by
  rw [ket,vecMulVec_mul_vecMulVec,hx,one_smul]

omit [DecidableEq D] in
theorem triple (x y : D → ℂ) :
    ket x * ket y * ket x = ‖star x ⬝ᵥ y‖^2 • ket x := by
  rw [ket,ket,vecMulVec_mul_vecMulVec,vecMulVec_smul,Matrix.smul_mul,
    vecMulVec_mul_vecMulVec,vecMulVec_smul,smul_smul,star_dotProduct y x,
    Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.coe_smul]

omit [DecidableEq D] in
theorem product_trace (x y : D → ℂ) :
    (ket x * ket y).trace = (‖star x ⬝ᵥ y‖ : ℂ)^2 := by
  rw [ket,ket,vecMulVec_mul_vecMulVec,vecMulVec_smul,trace_smul,
    trace_vecMulVec,dotProduct_comm x,star_dotProduct y x,
    smul_eq_mul,Complex.star_def,Complex.mul_conj']

omit [DecidableEq D] in
theorem distance_cube (hx : unit x) (hy : unit y) :
    ((ket x - ket y) * (ket x - ket y)) * (ket x - ket y) =
      (1 - ‖star x ⬝ᵥ y‖^2) • (ket x - ket y) := by
  have hs : ‖star y ⬝ᵥ x‖ = ‖star x ⬝ᵥ y‖ := by
    rw [star_dotProduct y x,norm_star]
  have h₂ : (ket x - ket y) * (ket x - ket y) =
      ket x - ket x * ket y - (ket y * ket x - ket y) := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hx.square,hy.square]
  rw [h₂]
  simp only [Matrix.sub_mul,Matrix.mul_sub,hx.square,hy.square,triple,hs,Matrix.mul_assoc (ket x)
      (ket y) (ket y),
    Matrix.mul_assoc (ket y) (ket x) (ket x),sub_smul,one_smul,smul_sub]
  abel

omit [DecidableEq D] in
theorem distance_trace (hx : unit x) (hy : unit y) :
    ((ket x - ket y) * (ket x - ket y)).trace = ((2 * (1 - ‖star x ⬝ᵥ y‖^2) : ℝ) : ℂ) := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hx.square,hy.square,trace_sub,trace_sub,
    trace_sub,hx.trace,hy.trace,trace_mul_comm (ket y),product_trace]
  push_cast
  ring

end Probe
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
