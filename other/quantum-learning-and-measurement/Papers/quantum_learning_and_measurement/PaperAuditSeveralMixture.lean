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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralAll

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The final experiment has a genuine linear derivative on the full parameter space
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports


variable {p r : ℕ} {A : Type}

/-- `LinearResponse` is given by `∀ i, ∃ d : Params p →L[ℝ] ℝ, ∀ v, HasDerivAt (StopBridge.line v
(Q i)) (d v) 0`. -/
def LinearResponse (Q : A → Params p → ℝ) :=
  ∀ i, ∃ d : Params p →L[ℝ] ℝ, ∀ v, HasDerivAt (StopBridge.line v (Q i)) (d v) 0

lemma lottery {J : Type} {Y : J → Type} {Q : ∀ i, Y i → Params p → ℝ} {w : J → ℝ}
    (h : ∀ i, LinearResponse (Q i)) : LinearResponse (mixed w Q) := by
  rintro ⟨i,x⟩
  obtain ⟨d,hd⟩ := h i x
  exact ⟨w i • d, fun v => (hd v).const_mul _⟩

variable {ι Ω : Type} {n : ι → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [DecidableEq ι]
    {S : Stream.Spaces n} {f : Params p → ∀ i, Mat (n i)} {D : ∀ i, Params p →L[ℝ] Mat (n i)}
    {slots : Ω → Finset ι}
    (hf : ∀ v i, HasDerivAt (fun t : ℝ => f (t • v) i) (D i v) 0)

include hf
omit [∀ i, DecidableEq (n i)] in
lemma slopes (w : Ω) {Y : Type} (H : Y → Mat (Row n (slots w))) :
    LinearResponse (fixedLaw H (fun x => onWord (slots w) (f x))) := by
  classical
  exact fun j => ⟨response (onWord (slots w) (f 0)) (onWord (slots w) D) (H j),
    differentiated (f := fun x => onWord (slots w) (f x)) (D := onWord (slots w) D)
      (fun v i => hf v i) H j⟩

variable [Fintype A] {Q : A → Params p → ℝ}
lemma design (hq : Prepared slots S f D A Q) : LinearResponse Q := by
  cases hq with
  | separate v w d => exact slopes (slots := slots) hf w _
  | coherent v w d => exact slopes (slots := slots) hf w _

lemma draw (hq : Draw (Prepared slots S f D) A Q) : LinearResponse Q := by
  cases hq with
  | mix _ _ _ h => exact lottery fun i => design hf (h i)

lemma whole (hq : Randomized (Prepared slots S f D) r A Q) : LinearResponse Q := by
  cases hq with
  | choose _ h => exact lottery fun i => draw hf (h i)

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
