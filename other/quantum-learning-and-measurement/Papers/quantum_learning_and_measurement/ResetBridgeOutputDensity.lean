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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputWire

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

/-- `Normal` is given by `∀ {κ : Type} [Fintype κ] (Z : κ → Mat n) (c : ℂ), ∑ i, (Z i)ᴴ * Z i = c
• (1 : Mat n) → ∑ i, read (Z i) G = c • (1 : Mat a)`. -/
def Normal (G : Mat (Entry n a)) : Prop :=
  ∀ {κ : Type} [Fintype κ] (Z : κ → Mat n) (c : ℂ),
    ∑ i, (Z i)ᴴ * Z i = c • (1 : Mat n) →
    ∑ i, read (Z i) G = c • (1 : Mat a)

/-- Fields of `Density` for the companion construction: `mass`, `normal`. -/
structure Density (μ : Measure W) (P : W → Action n a b ι) : Prop where
  /-- `Density.mass` has type `Integrable (fun y => key (P y)) μ`. -/
  mass : Integrable (fun y => key (P y)) μ
  /-- `Density.normal` has type `Normal (∫ y, key (P y) ∂μ)`. -/
  normal : Normal (∫ y, key (P y) ∂μ)

omit [DecidableEq b] in
theorem stage_iff (L : Action n a b ι) : Stage L ↔ Normal (key L) := by
  simp only [Stage,Normal,read_key]

/-- `scale` is given by `fun i => (Real.sqrt w : ℂ) • L i`. -/
def scale (w : ℝ) (L : Action n a b ι) : Action n a b ι :=
  fun i => (Real.sqrt w : ℂ) • L i

/-- `sample` is given by `fun i => scale (w i.1) (P (x i.1)) i.2`. -/
def sample (P : W → Action n a b ι) (x : κ → W) (w : κ → ℝ) :
    Action n a b (κ × ι) :=
  fun i => scale (w i.1) (P (x i.1)) i.2

omit [Fintype b] [DecidableEq b] [Fintype ι] [Fintype a] [DecidableEq a] [Fintype n] in
theorem wire_scale (w : ℝ) (L : Action n a b ι) (i : ι) :
    wire (scale w L) i = (Real.sqrt w : ℂ) • wire L i := rfl

omit [DecidableEq b] [Fintype a] [DecidableEq a] [Fintype n] in
theorem key_scale {w : ℝ} (hw : 0 ≤ w) (L : Action n a b ι) :
    key (scale w L) = w • key L := by
  rw [key,key,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wire_scale,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,Real.mul_self_sqrt hw,Complex.coe_smul]

omit [DecidableEq b] [Fintype a] [DecidableEq a] [Fintype n] [MeasurableSpace W] in
theorem key_sample (P : W → Action n a b ι) (x : κ → W) {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    key (sample P x w) = ∑ i, w i • key (P (x i)) := by
  rw [key,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => key_scale (hw i) _

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
