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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputMatch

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

theorem recenter (hf : Sensor f A) (hg : Sensor g B) :
    Gate cap m f g ↔ Gate cap m (center f) (center g) := by
  constructor
  · intro h
    refine h.translate (hf.unitary 0) (V := (g 0)ᴴ) ?_ ?_ (fun _ => rfl)
    · rw [conjTranspose_conjTranspose,reverse_unit (hg.unitary 0)]
    intro θ
    rw [center,Matrix.mul_assoc,hf.unitary,Matrix.mul_one]
  intro h
  refine h.translate (U := (f 0)ᴴ) ?_ (hg.unitary 0) (fun _ => rfl) ?_
  · rw [conjTranspose_conjTranspose,reverse_unit (hf.unitary 0)]
  intro θ
  rw [center,Matrix.mul_assoc,hg.unitary,Matrix.mul_one]

/-- `gateOp` is given by `Radius.Slot.applyK (fun _ : Unit => V)`. -/
def gateOp (V : Mat a) : Operation a a := Radius.Slot.applyK (fun _ : Unit => V)

/-- `gateDelta` in the companion construction. -/
def gateDelta (B : Axis p → Mat a) (i : Fin p) : Operation a a where
  toFun X := B (some i) * X * (B none)ᴴ + B none * X * (B (some i))ᴴ
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' c X := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]

omit [DecidableEq a] in
theorem gate_eval (V X : Mat a) : gateOp V X = V * X * Vᴴ := by
  rw [gateOp,Radius.Slot.applyK_eval,Fintype.sum_unique]

theorem gate_diff (hg : Sensor g B) (i : Fin p) (X : Mat a) :
    deriv (fun t : ℝ => g (Pi.single i t) * X * (g (Pi.single i t))ᴴ) 0 =
      gateDelta B i X := by
  have hd := matrix_product (matrix_product (hg.diff i) (hasDerivAt_const (0:ℝ) X))
    (dagger_diff (hg.diff i))
  rw [Pi.single_zero,hg.nominal,Matrix.mul_zero,add_zero] at hd
  exact hd.deriv

theorem gate_cptp {V : Mat a} (hv : Vᴴ * V = 1) : CPTP (gateOp V) := by
  refine ⟨(Radius.Slot.applyK_complete (fun _ : Unit => V)).positive,fun X => ?_⟩
  rw [gate_eval,trace_mul_cycle,hv,Matrix.one_mul]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
