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

public import Papers.quantum_learning_and_measurement.ResetBridgeOutputFlexible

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

variable {S : Schedule n a b m}

theorem Broad.flexible [Nonempty n] [ha : Nonempty a] (hs : Broad n b cap S) :
    Flexible n b cap S := by
  revert ha
  induction hs with
  | @finish cap a W ι _ _ _ _ μ _ P S hp hi he =>
    intro
    exact .finish (ξ := fun _ : W => ι) (P := P) hp.normal
      (fun V => (hi V).aestronglyMeasurable) he
  | @step cap a d W ι _ _ _ _ _ _ μ _ m P F S hd hp hf hi he ih =>
    intro ha
    have := hp.live
    exact .step (ξ := fun _ : W => ι) (δ := fun _ : W => d) (P := P) (F := F)
      (fun _ => hd) hp.normal (fun y => ih y) (fun Q => (hi Q).aestronglyMeasurable) he

theorem flexible_iff [Nonempty n] [Nonempty a] : Flexible n b cap S ↔ Broad n b cap S :=
  ⟨Flexible.broad,Broad.flexible⟩

theorem record_iff [Nonempty a] [Nonempty n] {T : Operation a b} :
    (∃ S : Schedule n a b m,
      Flexible n b cap S ∧ Local f T D (fun V => S (fun _ => V))) ↔
        Physical cap m f T D := by
  simp only [Physical,flexible_iff]

end QuantumLearning.Reset.Output

end

end Papers.quantum_learning_and_measurement
