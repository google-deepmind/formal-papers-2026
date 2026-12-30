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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputNormalMass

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
variable {ξ δ : W → Type} [∀ y, Fintype (ξ y)] [∀ y, Fintype (δ y)]
  [∀ y, DecidableEq (δ y)] [∀ y, Nonempty (δ y)]

/-- `continueAt` is given by `link (P y) (Q 0) (F y (Fin.tail Q))`. -/
def continueAt (P : ∀ y, Action n a (δ y) (ξ y))
    (F : ∀ y, Schedule n (δ y) b m) (Q : Fin (m + 1) → Mat n) (y : W) :=
  link (P y) (Q 0) (F y (Fin.tail Q))

theorem varying_finish [Nonempty a] [Nonempty n] {P : ∀ y, Action n a b (ξ y)}
    (hp : Normal (∫ y, key (P y) ∂μ))
    (hi : ∀ V, AEStronglyMeasurable (fun y => terminal (P y) V) μ) :
    Broad n b cap (m := 1) (a := a) (fun Q => ∫ y, terminal (P y) (Q 0) ∂μ) := by
  let K y := conform (P y)
  have hk : Density μ K := by
    constructor
    · simp only [K,conform_key]
      exact Normal.integrable hp
    simp only [K,conform_key]
    exact @hp
  refine .finish hk (fun V => hk.end_mass V ?_) ?_
  · simpa only [K,conform_terminal] using hi V
  intro Q
  simp only [K,conform_terminal]

theorem varying_step [Nonempty a] [Nonempty n] {P : ∀ y, Action n a (δ y) (ξ y)}
    {F : ∀ y, Schedule n (δ y) b m}
    (hd : ∀ y, Fintype.card (δ y) ≤ cap 0)
    (hp : Normal (∫ y, key (P y) ∂μ))
    (hf : ∀ y, Broad n b (next cap) (F y))
    (hi : ∀ Q, AEStronglyMeasurable (continueAt P F Q) μ) :
    Broad n b cap (fun Q => ∫ y, continueAt P F Q y ∂μ) := by
  choose K T he ht hl using fun y => widen (P y) (hf y) (hd y)
  have hk : Density μ K := by
    constructor
    · simp only [he]
      exact Normal.integrable hp
    simp only [he]
    exact @hp
  have hu : follow K T = continueAt P F := by
    funext Q y
    exact hl y _ _
  rw [← hu]
  exact measured_step (by rw [Fintype.card_fin]) hk ht (by rw [hu]; exact hi)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
