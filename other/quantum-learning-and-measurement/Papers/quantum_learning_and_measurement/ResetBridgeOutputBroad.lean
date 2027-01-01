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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputHang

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

/-- Broad in the companion construction. -/
inductive Broad (n b : Type) [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] :
    (cap : ℕ → ℕ) → {a : Type} → [Fintype a] → [DecidableEq a] → {m : ℕ} →
      Schedule n a b m → Prop where
  | finish {cap : ℕ → ℕ} {a W ι : Type} [Fintype a] [DecidableEq a] [Fintype ι]
      [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
      {P : W → Action n a b ι} {S : Schedule n a b 1}
      (hp : Density μ P)
      (hi : ∀ V, Integrable (fun y => terminal (P y) V) μ)
      (he : ∀ Q, S Q = ∫ y, terminal (P y) (Q 0) ∂μ) :
      Broad n b cap S
  | step {cap : ℕ → ℕ} {a d W ι : Type} [Fintype a] [DecidableEq a] [Fintype d] [DecidableEq d]
      [Fintype ι] [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ] {m : ℕ}
      {P : W → Action n a d ι} {F : W → Schedule n d b m} {S : Schedule n a b (m+1)}
      (hd : Fintype.card d ≤ cap 0) (hp : Density μ P)
      (hf : ∀ y, Broad n b (next cap) (F y))
      (hi : ∀ Q, Integrable (follow P F Q) μ)
      (he : ∀ Q, S Q = ∫ y, follow P F Q y ∂μ) :
      Broad n b cap S

variable {S : Schedule n a b m}

theorem Broad.positive (hs : Broad n b cap S) : 0 < m := by
  cases hs <;> exact Nat.succ_pos _

omit [Fintype κ] in
theorem Broad.one [Finite κ] {S : Schedule n a b 1} (hp : Density μ P)
    (hi : ∀ V, Integrable (fun y => terminal (P y) V) μ)
    (he : ∀ Q, S Q = ∫ y, terminal (P y) (Q 0) ∂μ)
    (z : κ → Fin 1 → Mat n) (cap : ℕ → ℕ) :
    ∃ (ω : Type) (_ : Fintype ω) (R : Paths n a b ω 1), Layout n b cap R ∧
      ∀ i, result R (z i) = S (z i) := by
  let _ := Fintype.ofFinite κ
  let g := fun y i => terminal (P y) (z i 0)
  obtain ⟨k,x,w,hw,hl,hg⟩ := hp.cubature (g := g) fun i => hi _
  refine ⟨_,_,last _,.finish hl,fun i => ?_⟩
  exact (terminal_sample P x hw (z i 0)).trans ((hg i).trans (he _).symm)

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
