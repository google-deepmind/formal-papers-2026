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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputCommonCircuit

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
open _root_.Papers.quantum_learning_and_measurement.Phase.Radius QuantumLearning.Block.Lower
variable {C T : Mat (b × a)} {U V : Mat n} {k j : ℕ} {δ ε : ℝ}
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

/-- Fields of `StateRun` for the companion construction: `D`, `B`, `U`, `unitary`, `cap`, `R`,
`experiment`. -/
structure StateRun (m : ℕ) where
  /-- `StateRun.D` has type `Type`. -/
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  /-- `StateRun.B` has type `Type`. -/
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  /-- `StateRun.U` has type `Mat D`. -/
  U : Mat D
  /-- `StateRun.unitary` has type `Uᴴ * U = 1`. -/
  unitary : Uᴴ * U = 1
  /-- `StateRun.cap` has type `ℕ → ℕ`. -/
  cap : ℕ → ℕ
  /-- `StateRun.R` has type `Schedule D Unit B m`. -/
  R : Schedule D Unit B m
  /-- `StateRun.experiment` has type `Flexible D B cap R`. -/
  experiment : Flexible D B cap R

/-- Fields of `ChannelRun` for the companion construction: `D`, `A`, `B`, `U`, `unitary`, `cap`,
`R`, `experiment`. -/
structure ChannelRun (m : ℕ) where
  /-- `ChannelRun.D` has type `Type`. -/
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  /-- `ChannelRun.A` has type `Type`. -/
  A : Type
  [a : Fintype A]
  [ea : DecidableEq A]
  [na : Nonempty A]
  /-- `ChannelRun.B` has type `Type`. -/
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  /-- `ChannelRun.U` has type `Mat D`. -/
  U : Mat D
  /-- `ChannelRun.unitary` has type `Uᴴ * U = 1`. -/
  unitary : Uᴴ * U = 1
  /-- `ChannelRun.cap` has type `ℕ → ℕ`. -/
  cap : ℕ → ℕ
  /-- `ChannelRun.R` has type `Schedule D A B m`. -/
  R : Schedule D A B m
  /-- `ChannelRun.experiment` has type `Flexible D B cap R`. -/
  experiment : Flexible D B cap R

attribute [instance] StateRun.d StateRun.ed StateRun.nd StateRun.b StateRun.eb StateRun.nb
  ChannelRun.d ChannelRun.ed ChannelRun.nd ChannelRun.a ChannelRun.ea ChannelRun.na
  ChannelRun.b ChannelRun.eb ChannelRun.nb


/-- `stateRun` has type `ℝ` in the companion construction. -/
def stateRun (m k : ℕ) (δ : ℝ) : ℝ :=
  comparison (P := fun e : StateRun m => Simulator e.D Unit e.B)
    (Z := fun e => {V // Around e.U δ V})
    (fun e S V => traceNorm (copies k (source (S.install m e.U V.val)) -
      copies k (source (sameGate e.R V.val))) / 2)

/-- `channelRun` has type `ℝ` in the companion construction. -/
def channelRun (m k : ℕ) (δ : ℝ) : ℝ :=
  comparison (P := fun e : ChannelRun m => Simulator e.D e.A e.B)
    (Z := fun e => {V // Around e.U δ V})
    (fun e S V => distance (many k (S.install m e.U V.val)) (many k (sameGate e.R V.val)))

theorem Flexible.valid [Nonempty n] [Nonempty a] {cap : ℕ → ℕ} {R : Schedule n a b m}
    (hr : Flexible n b cap R) (hv : Vᴴ * V = 1) : Valid (sameGate R V) := by
  obtain ⟨F,hf,he⟩ := hr.broad.slots
  rw [← he]
  exact original_valid hf hv

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
