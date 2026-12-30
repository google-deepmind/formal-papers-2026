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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputDominate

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
open Reuse.Records

theorem integrate_bound {μ : Measure W} {G : W → Mat (Entry n a)} (hg : Integrable G μ)
    {T : W → Mat (b × a)} (ht : AEStronglyMeasurable T μ) {c : ℝ} {V : Mat n}
    (hb : ∀ y, ‖T y‖ ≤ c * (read V (G y)).trace.re) : Integrable T μ := by
  have hi := (cost V).toContinuousLinearMap.integrable_comp hg
  refine (hi.const_mul c).mono' ht (Filter.Eventually.of_forall ?_)
  exact hb

variable {J : W → Action n a d ι} {F : W → Schedule n d b m}

omit [IsProbabilityMeasure μ] in
theorem Density.branch (hj : Density μ J) (hf : ∀ y, Broad n b (next cap) (F y))
    (Q : Fin (m + 1) → Mat n) (ht : AEStronglyMeasurable (follow J F Q) μ) :
    Integrable (follow J F Q) μ :=
  integrate_bound hj.mass ht fun y => link_bound (J y) (Q 0) (hf y) (Fin.tail Q)

theorem measured_step (hd : Fintype.card d ≤ cap 0) (hp : Density μ J)
    (hf : ∀ y, Broad n b (next cap) (F y))
    (hm : ∀ Q, AEStronglyMeasurable (follow J F Q) μ) :
    Broad n b cap (fun Q => ∫ y, follow J F Q y ∂μ) :=
  .step hd hp hf (fun Q => hp.branch hf Q (hm Q)) (fun _ => rfl)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
