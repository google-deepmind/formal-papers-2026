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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputAdaptiveRadius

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

/-- Fields of `StateCase` for the companion construction: `D`, `B`, `U`, `unitary`, `F`,
`experiment`. -/
structure StateCase (m : ℕ) where
  /-- `StateCase.D` has type `Type`. -/
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  /-- `StateCase.B` has type `Type`. -/
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  /-- `StateCase.U` has type `Mat D`. -/
  U : Mat D
  /-- `StateCase.unitary` has type `Uᴴ * U = 1`. -/
  unitary : Uᴴ * U = 1
  /-- `StateCase.F` has type `Operation (Slots m D) B`. -/
  F : Operation (Slots m D) B
  /-- `StateCase.experiment` has type `Slot.StateExperiment F`. -/
  experiment : Slot.StateExperiment F

/-- Fields of `ChannelCase` for the companion construction: `D`, `A`, `B`, `U`, `unitary`, `F`,
`experiment`. -/
structure ChannelCase (m : ℕ) where
  /-- `ChannelCase.D` has type `Type`. -/
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  /-- `ChannelCase.A` has type `Type`. -/
  A : Type
  [a : Fintype A]
  [ea : DecidableEq A]
  [na : Nonempty A]
  /-- `ChannelCase.B` has type `Type`. -/
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  /-- `ChannelCase.U` has type `Mat D`. -/
  U : Mat D
  /-- `ChannelCase.unitary` has type `Uᴴ * U = 1`. -/
  unitary : Uᴴ * U = 1
  /-- `ChannelCase.F` has type `Operation (Slots m D) (B × A)`. -/
  F : Operation (Slots m D) (B × A)
  /-- `ChannelCase.experiment` has type `Slot.Experiment F`. -/
  experiment : Slot.Experiment F

attribute [instance] StateCase.d StateCase.ed StateCase.nd StateCase.b StateCase.eb StateCase.nb
  ChannelCase.d ChannelCase.ed ChannelCase.nd ChannelCase.a ChannelCase.ea ChannelCase.na
  ChannelCase.b ChannelCase.eb ChannelCase.nb

/-- `StateCase.value` is given by `⨅ S : Simulator e.D Unit e.B, ⨆ V : {V // Around e.U δ V},
traceNorm (copies k (source (S.install m e.U V.val)) - copies k (Slot.original e.F V.val)) / 2`.
-/
def StateCase.value (k : ℕ) (δ : ℝ) (e : StateCase m) : ℝ :=
  ⨅ S : Simulator e.D Unit e.B, ⨆ V : {V // Around e.U δ V},
    traceNorm (copies k (source (S.install m e.U V.val)) -
      copies k (Slot.original e.F V.val)) / 2

/-- `ChannelCase.value` is given by `⨅ S : Simulator e.D e.A e.B, ⨆ V : {V // Around e.U δ V},
distance (many k (S.install m e.U V.val)) (many k (Slot.original e.F V.val))`. -/
def ChannelCase.value (k : ℕ) (δ : ℝ) (e : ChannelCase m) : ℝ :=
  ⨅ S : Simulator e.D e.A e.B, ⨆ V : {V // Around e.U δ V},
    distance (many k (S.install m e.U V.val)) (many k (Slot.original e.F V.val))

/-- `stateComparison` is given by `⨆ e : StateCase m, e.value k δ`. -/
def stateComparison (m k : ℕ) (δ : ℝ) := ⨆ e : StateCase m, e.value k δ

/-- `channelComparison` is given by `⨆ e : ChannelCase m, e.value k δ`. -/
def channelComparison (m k : ℕ) (δ : ℝ) := ⨆ e : ChannelCase m, e.value k δ

theorem same_costs {I J : Type 1} {f : I → ℝ} {g : J → ℝ}
    (hf : ∀ i, ∃ j, f i = g j) (hg : ∀ j, ∃ i, g j = f i) :
    (⨆ i, f i) = ⨆ j, g j := by
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hf i
    exact ⟨j,hj.symm⟩
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := hg j
  exact ⟨i,hi.symm⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
