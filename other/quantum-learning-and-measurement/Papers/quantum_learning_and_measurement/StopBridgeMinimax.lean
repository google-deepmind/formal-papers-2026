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

public import Papers.quantum_learning_and_measurement.StopBridgeTwoTasks

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

universe u v w
variable {E : Type u} {P : E → Type v} {Z : E → Type w}

/-- `comparison` is given by `⨆ e, ⨅ p, ⨆ z, cost e p z`. -/
def comparison (cost : ∀ e, P e → Z e → ℝ) : ℝ :=
  ⨆ e, ⨅ p, ⨆ z, cost e p z

theorem minimax {cost : ∀ e, P e → Z e → ℝ} {a b : ℝ}
    (hz : ∀ e, Nonempty (Z e))
    (hc : ∀ e p z, 0 ≤ cost e p z ∧ cost e p z ≤ 1)
    (hi : ∃ e, ∀ p, ∃ z, a ≤ cost e p z)
    (lo : ∀ e, ∃ p, ∀ z, cost e p z ≤ b) :
    a ≤ comparison cost ∧ comparison cost ≤ b := by
  have htop (e : E) (p : P e) : BddAbove (Set.range (cost e p)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (hc e p z).2
  have hbot (e : E) : BddBelow (Set.range (fun p => ⨆ z, cost e p z)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨p,rfl⟩
    obtain ⟨z⟩ := hz e
    exact le_ciSup_of_le (htop e p) z (hc e p z).1
  have hu (e : E) : (⨅ p, ⨆ z, cost e p z) ≤ b := by
    have := hz e
    obtain ⟨p,hp⟩ := lo e
    exact ciInf_le_of_le (hbot e) p (ciSup_le hp)
  obtain ⟨e,he⟩ := hi
  have : Nonempty E := ⟨e⟩
  have : Nonempty (P e) := ⟨(lo e).choose⟩
  refine ⟨le_ciSup_of_le ⟨b,?_⟩ e (le_ciInf ?_),ciSup_le hu⟩
  · rintro _ ⟨x,rfl⟩
    exact hu x
  · intro p
    obtain ⟨z,hz⟩ := he p
    exact le_ciSup_of_le (htop e p) z hz

/-- Fields of `StateTask` for the companion construction: `D`, `B`, `ι`, `U`, `unitary`, `K`,
`experiment`. -/
structure StateTask (m : ℕ) where
  /-- `StateTask.D` has type `Type`. -/
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  /-- `StateTask.B` has type `Type`. -/
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  /-- `StateTask.ι` has type `Type`. -/
  ι : Type
  [i : Fintype ι]
  [ei : DecidableEq ι]
  [ni : Nonempty ι]
  /-- `StateTask.U` has type `Mat D`. -/
  U : Mat D
  /-- `StateTask.unitary` has type `Uᴴ * U = 1`. -/
  unitary : Uᴴ * U = 1
  /-- `StateTask.K` has type `Matrix (B × ι) (Slots m D) ℂ`. -/
  K : Matrix (B × ι) (Slots m D) ℂ
  /-- `StateTask.experiment` has type `JointTester (fun _ : Unit => Kᴴ * K)`. -/
  experiment : JointTester (fun _ : Unit => Kᴴ * K)

/-- Fields of `ChannelTask` for the companion construction: `D`, `A`, `B`, `ι`, `U`, `unitary`,
`K`, `experiment`. -/
structure ChannelTask (m : ℕ) where
  /-- `ChannelTask.D` has type `Type`. -/
  D : Type
  [d : Fintype D]
  [ed : DecidableEq D]
  [nd : Nonempty D]
  /-- `ChannelTask.A` has type `Type`. -/
  A : Type
  [a : Fintype A]
  [ea : DecidableEq A]
  [na : Nonempty A]
  /-- `ChannelTask.B` has type `Type`. -/
  B : Type
  [b : Fintype B]
  [eb : DecidableEq B]
  [nb : Nonempty B]
  /-- `ChannelTask.ι` has type `Type`. -/
  ι : Type
  [i : Fintype ι]
  [ei : DecidableEq ι]
  [ni : Nonempty ι]
  /-- `ChannelTask.U` has type `Mat D`. -/
  U : Mat D
  /-- `ChannelTask.unitary` has type `Uᴴ * U = 1`. -/
  unitary : Uᴴ * U = 1
  /-- `ChannelTask.K` has type `Matrix (B × ι) (Slots m D × A) ℂ`. -/
  K : Matrix (B × ι) (Slots m D × A) ℂ
  /-- `ChannelTask.experiment` has type `ChannelTest K`. -/
  experiment : ChannelTest K

attribute [instance] StateTask.d StateTask.ed StateTask.nd StateTask.b StateTask.eb StateTask.nb
  StateTask.i StateTask.ei StateTask.ni ChannelTask.d ChannelTask.ed ChannelTask.nd
  ChannelTask.a ChannelTask.ea ChannelTask.na ChannelTask.b ChannelTask.eb ChannelTask.nb
  ChannelTask.i ChannelTask.ei ChannelTask.ni

/-- `stateRisk` is given by `comparison (P:=fun e : StateTask m => Simulator e.D Unit e.B) (Z:=fun
e => {V // Around e.U δ V}) (fun e S V => stateLoss n e.U e.K S V.val)`. -/
def stateRisk (m n : ℕ) (δ : ℝ) : ℝ :=
  comparison (P:=fun e : StateTask m => Simulator e.D Unit e.B)
    (Z:=fun e => {V // Around e.U δ V}) (fun e S V => stateLoss n e.U e.K S V.val)

/-- `channelRisk` is given by `comparison (P:=fun e : ChannelTask m => Simulator e.D e.A e.B)
(Z:=fun e => {V // Around e.U δ V}) (fun e S V => channelLoss n e.U e.K S V.val)`. -/
def channelRisk (m n : ℕ) (δ : ℝ) : ℝ :=
  comparison (P:=fun e : ChannelTask m => Simulator e.D e.A e.B)
    (Z:=fun e => {V // Around e.U δ V}) (fun e S V => channelLoss n e.U e.K S V.val)

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
