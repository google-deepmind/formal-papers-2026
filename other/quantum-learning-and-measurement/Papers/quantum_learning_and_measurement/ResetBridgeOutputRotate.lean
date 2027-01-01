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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputGenerators

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module MeasureTheory Filter
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Output
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory
    _root_.Papers.quantum_learning_and_measurement.Phase.Operations
  _root_.Papers.quantum_learning_and_measurement.Phase.EchoMemory

variable {n a b d h e r ω ι κ : Type} [Fintype n] [DecidableEq n]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h] [Fintype e] [DecidableEq e]
  [Fintype r] [DecidableEq r] [Fintype ω] [Fintype ι] [Fintype κ]
  {m p budget : ℕ} {f : (Fin p → ℝ) → Mat n} {A : Axis p → Mat n}
  {N : Matrix (b × e) a ℂ} {D : Fin p → Operation a b} {Φ : Operation n a}
  {Y : Images p a (b × e)} {K : Matrix (b × h) (Slots m n × a) ℂ}
variable {R : Paths n a b ω m} {Q : Fin m → Mat n}
variable {cap : ℕ → ℕ}
variable {g : (Fin p → ℝ) → Mat a} {B : Axis p → Mat a}
  {H : Fin p → Mat n} {G : Fin p → Mat a} {U : Mat n} {V : Mat a}

/-- `rotate` in the companion construction. -/
def rotate (L : Action n a b ι) (U : Mat n) : Action n a b ι :=
  fun i => {
    toFun V := L i (V * U)
    map_add' X Y := by rw [Matrix.add_mul,map_add]
    map_smul' c X := by rw [Matrix.smul_mul,map_smul]; rfl }

omit [DecidableEq b] in
omit [Fintype a] in
theorem rotate_stage [Finite a] {L : Action n a b ι} (hl : Stage L) (hu : Uᴴ * U = 1) :
    Stage (rotate L U) := by
  let _ := Fintype.ofFinite a
  intro ξ _ Z c hz
  apply hl (fun i => Z i * U) c
  simp only [conjTranspose_mul,Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (Z _)ᴴ]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,hz,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,hu]

/-- `shifted` is given by `fun Q => R (fun j => Q j * U)`. -/
def shifted (R : Paths n a b ω m) (U : Mat n) : Paths n a b ω m :=
  fun Q => R (fun j => Q j * U)

omit [DecidableEq b] in
theorem Layout.shifted (hr : Layout n b cap R) (hu : Uᴴ * U = 1) :
    Layout n b cap (shifted R U) := by
  induction hr with
  | finish hL => exact .finish (rotate_stage hL hu)
  | step hd hL _ ih => exact .step hd (rotate_stage hL hu) ih

omit [Fintype b] [DecidableEq b] [Fintype a] [DecidableEq a] [Fintype ω] in
theorem center_right (hf : Sensor f A) (R : Paths n a b ω m) (θ : Fin p → ℝ) :
    shifted R (f 0) (fun _ => center f θ) = R (fun _ => f θ) := by
  simp only [shifted,center,Matrix.mul_assoc,hf.unitary,Matrix.mul_one]

omit [Fintype b] [DecidableEq b] [Fintype a] [DecidableEq a] [Fintype ω] [DecidableEq n] in
theorem center_left (R : Paths n a b ω m) (θ : Fin p → ℝ) :
    shifted R (f 0)ᴴ (fun _ => f θ) = R (fun _ => center f θ) := rfl

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
