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

public import Papers.quantum_learning_and_measurement.PaperAuditJointCompetitor
public import Papers.quantum_learning_and_measurement.WordFamilyDesign

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every possible choice describes a parameter-independent apparatus
-/

noncomputable section
namespace QuantumLearning.Several

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision
variable {ι E : Type} {n : ι → Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {S : Stream.Spaces n} {f : E → ∀ i, Mat (n i)} {D : ∀ i, E →L[ℝ] Mat (n i)}
variable {Ω : Type} {A : Ω → Type} [∀ w, Fintype (A w)]
    [DecidableEq ι] {slots : Ω → Finset ι} {H : ∀ w, A w → Mat (Row n (slots w))}

/-- One apparatus chosen at zero. The search direction v belongs to the
design, never to the varying parameter x at the input to the apparatus. -/
inductive Prepared (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (f : E → ∀ i, Mat (n i)) (D : ∀ i, E →L[ℝ] Mat (n i)) :
    (Y : Type) → [Fintype Y] → (Y → E → ℝ) → Prop
  | separate (v : E) (w : Ω)
      (d : Design (slots w) S (fun t : ℝ => f (t • v)) (fun i => D i v) 0) :
      Prepared slots S f D _
        (fixedLaw (Stream.independent d.G) (fun x => onWord (slots w) (f x)))
  | coherent (v : E) (w : Ω)
      (d : Design (slots w) S (fun t : ℝ => f (t • v)) (fun i => D i v) 0) :
      Prepared slots S f D _
        (fixedLaw (Stream.bitEffects d.P d.Q) (fun x => onWord (slots w) (f x)))

variable [FiniteDimensional ℝ E]
theorem earned_response (hp : ∀ x i, proc (S i) (f x i))
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0) (v : E) (w : Ω)
    (d : Design (slots w) S (fun t : ℝ => f (t • v)) (fun i => D i v) 0) :
    ∃ z ∈ attainable (Prepared slots S f D), √d.earned ≤ z v := by
  unfold Design.earned
  split
  · exact supports_law (S := onWord (slots w) S) (D := onWord (slots w) D)
      (f := fun x => onWord (slots w) (f x)) (fun x i => hp x i) (fun v i => hf v i)
      d.product_pos d.product_total (Prepared.separate v w d) v
  · exact supports_law (S := onWord (slots w) S) (D := onWord (slots w) D)
      (f := fun x => onWord (slots w) (f x)) (fun x i => hp x i) (fun v i => hf v i)
      d.parity.test.bit_test.1 d.parity.test.bit_test.2 (Prepared.coherent v w d) v

end QuantumLearning.Several
end

end Papers.quantum_learning_and_measurement
