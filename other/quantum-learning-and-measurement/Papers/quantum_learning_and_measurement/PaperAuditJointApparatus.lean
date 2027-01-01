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

public import Papers.quantum_learning_and_measurement.PaperAuditJointVector
public import Papers.quantum_learning_and_measurement.PaperAuditQDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One apparatus for the entire parameter space
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {ι Ω E : Type} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ι → List Port} {slots : Ω → Finset ι}
    {f : E → ∀ i, Sq (P i) ℂ} {D : ∀ i, E →L[ℝ] Sq (P i) ℂ}
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hp : ∀ x i, proc (portSpace (P i)) (f x i))

/-- Apparatus in one apparatus for the entire parameter space. -/
inductive Apparatus (slots : Ω → Finset ι) (P : ι → List Port)
    (f : E → ∀ i, Sq (P i) ℂ) :
    (Y : Type) → [Fintype Y] → (Y → E → ℝ) → Prop
  | record (w : Ω) (T : ∀ i : slots w, Tester (P i) (history (P i)))
      (A : ∀ i : slots w, history (P i) → Sq (P i) ℂ)
      (he : ∀ i y, (A i y).PosSemidef) (hn : ∀ i, ∑ y, A i y = 1)
      (Q : (∀ i : slots w, history (P i)) → E → ℝ)
      (hl : ∀ x c z, WordBinary.realizes (fun i : slots w => P i) (onWord (slots w) (f x)) c z →
        localLaw T A c z = (fun y => Q y x)) :
      Apparatus slots P f _ Q
  | qubit (w : Ω) (a b : ∀ i : slots w, Arm (P i)) (Q : Bool → E → ℝ)
      (hl : ∀ m (e : Fin m ≃ ↥(slots w)) x c z,
        WordBinary.realizes (fun i : slots w => P i) (onWord (slots w) (f x)) c z →
          toss (sequential e a b c z (-Complex.I)) = (fun y => Q y x)) :
      Apparatus slots P f _ Q

include ha ho hp
theorem apparatus {Y : Type} [Fintype Y] {Q : Y → E → ℝ}
    (h : Prepared slots (spaces P) f D Y Q) :
    Apparatus slots P f Y Q := by
  cases h with
  | separate v w d =>
    choose T A hE using fun i : slots w =>
      (tester_iff (F := d.G i) (ha i) (ho i)).mp ⟨d.local_pos i,d.local_total i⟩
    refine Apparatus.record w T A (fun i => (hE i).1) (fun i => (hE i).2.1) _ ?_
    intro x c z hc
    exact (local_law (fun i : slots w => ho i) (fun i => hp x i)
      d.local_pos (fun i => (hE i).2.2) hc).symm
  | coherent v w d =>
    choose a b he using fun i : slots w => arms_realized (ha i) (ho i) (d.parity.blocks i)
    refine Apparatus.qubit w a b _ ?_
    intro m e x c z hc
    have hx : ∀ i : slots w, proc (portSpace (P i)) (onWord (slots w) (f x) i) := fun i => hp x i
    change _ = WordDistance.sample (onWord (slots w) (f x)) (Stream.bitEffects d.P d.Q)
    rw [ordered_bit e he _ _ _ hc.1,funext hc.2,bit_law hx d.parity.test,d.parity.law _ hx]

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
