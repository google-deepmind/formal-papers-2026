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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputSample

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
variable {W : Type} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
  {L : Action n a b ι} {P : W → Action n a b ι}

/-- `terminal` is given by `output (fun i => L i V)`. -/
def terminal (L : Action n a b ι) (V : Mat n) := output (fun i => L i V)

/-- `link` is given by `picture ((decode T).comp (Radius.Slot.applyK (fun i => L i V)))`. -/
def link (L : Action n a d ι) (V : Mat n) (T : Mat (b × d)) :=
  picture ((decode T).comp (Radius.Slot.applyK (fun i => L i V)))

omit [DecidableEq b] [Fintype b] [Fintype n] [DecidableEq n] in
omit [DecidableEq d] in
theorem link_paths (L : Action n a d ι) (V : Mat n) (B : ω → Matrix b d ℂ) :
    link L V (output B) = output (fun i : ι × ω => B i.2 * L i.1 V) := by
  classical
  rw [link,← picture_apply,decode_picture,← picture_apply]
  exact congrArg picture (LinearMap.ext fun X =>
    (Radius.map_compose B (fun i => L i V) X).symm)

omit [DecidableEq b] [Fintype b] [DecidableEq a] [Fintype a] in
theorem output_scale {w : ℝ} (hw : 0 ≤ w) (B : ι → Matrix b a ℂ) :
    output (fun i => (Real.sqrt w : ℂ) • B i) = w • output B := by
  ext i j
  rw [output,output,Finset.smul_sum,Matrix.sum_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [outer_apply,Matrix.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal]
  rw [← Complex.coe_smul,smul_eq_mul]
  calc
    _ = ((Real.sqrt w:ℂ) * Real.sqrt w) *
        (B x i.1 i.2 * starRingEnd ℂ (B x j.1 j.2)) := by ring
    _ = _ := by rw [← Complex.ofReal_mul,Real.mul_self_sqrt hw]

omit [DecidableEq b] [Fintype b] [DecidableEq a] [Fintype a] [DecidableEq n] [Fintype n]
  [MeasurableSpace W] in
theorem terminal_sample (P : W → Action n a b ι) (x : κ → W) {w : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (V : Mat n) :
    terminal (sample P x w) V = ∑ i, w i • terminal (P (x i)) V := by
  rw [terminal,output,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => output_scale (hw i) (fun j => P (x i) j V)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
