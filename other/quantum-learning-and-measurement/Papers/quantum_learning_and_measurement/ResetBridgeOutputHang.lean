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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputLink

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

/-- Abbreviation for `(Fin m → Mat n) → Mat (b × a)`. -/
abbrev Schedule (n a b : Type) (m : ℕ) := (Fin m → Mat n) → Mat (b × a)

/-- `result` is given by `fun Q => output (R Q)`. -/
def result (R : Paths n a b ω m) : Schedule n a b m := fun Q => output (R Q)

/-- `follow` is given by `link (P y) (Q 0) (F y (Fin.tail Q))`. -/
def follow (P : W → Action n a d ι) (F : W → Schedule n d b m)
    (Q : Fin (m + 1) → Mat n) (y : W) :=
  link (P y) (Q 0) (F y (Fin.tail Q))

/-- `hang` is given by `prepend (sample P x w) (fun i : κ × ι => R (x i.1))`. -/
def hang {η : W → Type} (P : W → Action n a d ι)
    (R : ∀ y, Paths n d b (η y) m) (x : κ → W) (w : κ → ℝ) :
    Paths n a b (Σ i : κ × ι, η (x i.1)) (m+1) :=
  prepend (sample P x w) (fun i : κ × ι => R (x i.1))

omit [Fintype n] [DecidableEq n] [DecidableEq b] [Fintype b] [MeasurableSpace W] in
omit [DecidableEq d] in
theorem result_sample {η : W → Type} [∀ y, Fintype (η y)]
    (P : W → Action n a d ι) (R : ∀ y, Paths n d b (η y) m)
    (x : κ → W) {w : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (Q : Fin (m + 1) → Mat n) :
    result (hang P R x w) Q = ∑ i, w i • follow P (fun y => result (R y)) Q (x i) := by
  classical
  simp only [result,output,Fintype.sum_sigma,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [follow,result,link_paths,← output_scale (hw i),output,Fintype.sum_prod_type]
  simp only [hang,prepend,sample,scale,LinearMap.smul_apply,Matrix.mul_smul]
  rfl

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
