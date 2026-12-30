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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputRadius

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
variable {cap : ℕ → ℕ}

/-- `sameGate` is given by `R (fun _ => V)`. -/
def sameGate (R : Schedule n a b m) (V : Mat n) := R (fun _ => V)

theorem Broad.slots {R : Schedule n a b m} (hr : Broad n b cap R) :
    ∃ F : Operation (Slots m n) (b × a), Slot.Experiment F ∧ Slot.original F = sameGate R := by
  obtain ⟨F,hf,he⟩ := hr.experiment
  exact ⟨F,hf,funext fun V => he (fun _ => V)⟩

omit [Fintype b] [DecidableEq b] in
theorem source_complete : Slot.Complete (source (B := b)) := by
  intro R _ _ X hx
  exact hx.submatrix (fun i : R × b => (i.1,i.2,()))

theorem Broad.source {R : Schedule n Unit b m} (hr : Broad n b cap R) :
    ∃ F : Operation (Slots m n) b, Slot.StateExperiment F ∧
      Slot.original F = Radius.source ∘ sameGate R := by
  obtain ⟨F,hf,he⟩ := hr.slots
  refine ⟨Radius.source.comp F,⟨source_complete.comp hf.complete,?_⟩,?_⟩
  · exact fun Z hz => (hf.normalized Z hz).state.2
  rw [← he]
  rfl

theorem Flexible.state_radius [Nonempty n] {R : Schedule n Unit b m}
    (hr : Flexible n b cap R) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator n Unit b, Fintype.card S.R ≤ Fintype.card n ∧
      Radius.Matches U (source ∘ S.install m U) (source ∘ sameGate R) ∧
      ∀ (k : ℕ) (δ : ℝ) (V : Mat n), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
        traceNorm (copies k (source (S.install m U V)) - copies k (source (sameGate R V))) / 2 ≤
          3/2 * stateScale m k δ := by
  obtain ⟨F,hf,he⟩ := hr.broad.source
  have h := state_design hf hr.broad.positive hu
  rw [he] at h
  exact h

theorem Flexible.channel_radius [Nonempty n] [Nonempty a] [Nonempty b]
    {R : Schedule n a b m} (hr : Flexible n b cap R) (hu : Uᴴ * U = 1) :
    ∃ S : Simulator n a b, Fintype.card S.R ≤ Fintype.card n * Fintype.card a ∧
      Radius.Matches U (S.install m U) (sameGate R) ∧
      ∀ (k : ℕ) (δ : ℝ) (V : Mat n), Vᴴ * V = 1 → ‖V - U‖ ≤ δ →
        distance (many k (S.install m U V)) (many k (sameGate R V)) ≤
          3/2 * channelScale m k δ ∧
        ∀ (d h : Type) [Fintype d] [DecidableEq d] [Fintype h] [DecidableEq h]
          (X : Mat d) (P Q : Mat h), Adaptive (S.install m U V) (sameGate R V) k X X P Q →
          traceNorm (P-Q) / 2 ≤ (3/2 * channelScale m k δ) * traceNorm X := by
  obtain ⟨F,hf,he⟩ := hr.broad.slots
  rw [← he]
  exact channel_design hf hr.broad.positive hu

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
