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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputChannelComparison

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

omit [DecidableEq b] in
theorem single_call (F : Operation (n × n) (b × a)) :
    (Slot.Complete F ∧ ∀ Z : Mat (n × n), Channel Z → Valid (F Z)) ↔
    ∃ S : Simulator n a b, Fintype.card S.R ≤ Fintype.card n * Fintype.card a ∧
      S.transform = F ∧ ∀ (m : ℕ) (U V : Mat n), S.install m U V = F (choiOp (pureGate m U V)) := by
  classical
  constructor
  · rintro ⟨hc,hp⟩
    have hn : Slot.Preserves F := fun Z hz => ((Slot.valid_iff _).mp (hp Z hz)).2
    obtain ⟨S,hr,_,he⟩ := Slot.machine hc hn
    exact ⟨S,hr,he,fun m U V => by rw [← he,S.linear]; rfl⟩
  rintro ⟨S,_,rfl,_⟩
  exact ⟨Slot.machine_complete S,fun _ => S.physical⟩

omit [DecidableEq b] in
theorem thin_simulator (S : Simulator n a b) :
    ∃ T : Simulator n a b, Fintype.card T.R ≤ Fintype.card n * Fintype.card a ∧
      T.transform = S.transform ∧ ∀ m U, T.install m U = S.install m U := by
  classical
  obtain ⟨T,hr,he,hi⟩ := (single_call _).mp ⟨Slot.machine_complete S,fun _ => S.physical⟩
  exact ⟨T,hr,he,fun m U => funext fun V => (hi m U V).trans (S.linear _)⟩

omit [DecidableEq b] in
theorem thin_state (S : Simulator n Unit b) :
    ∃ T : Simulator n Unit b, Fintype.card T.R ≤ Fintype.card n ∧
      ∀ m U, source ∘ T.install m U = source ∘ S.install m U := by
  classical
  obtain ⟨T,hr,_,hi⟩ := thin_simulator S
  rw [Fintype.card_unit,mul_one] at hr
  exact ⟨T,hr,fun m U => by rw [hi]⟩

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
