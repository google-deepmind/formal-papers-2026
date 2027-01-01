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

public import Papers.quantum_learning_and_measurement.PaperAuditWordOutput

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact agreement of measured output and test laws
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.PaperAudit.Output
open QuantumLearning.WordFamily
open QuantumLearning.WordSpectral (operators squareRoot effect_entry)


variable {ι Ω : Type} {n : ι → Type} {o d A : Ω → Type}
  {slots : Ω → Finset ι} {S : Stream.Spaces n}
  [Fintype Ω] [∀ i, Fintype (n i)] [DecidableEq ι] [∀ i, DecidableEq (n i)]
  [∀ w, Fintype (A w)] [∀ w, Fintype (o w)] [∀ w, Fintype (d w)]

omit [Fintype Ω] [∀ w, Fintype (A w)] [∀ i, DecidableEq (n i)] in
/-- Every slot assignment, with no restriction on how it depends on t. -/
theorem induced_law (K : Branches n slots o d) (M : ∀ w, A w → Mat (o w))
    (f : ℝ → ∀ i, Mat (n i)) (w : Ω) (y : A w) :
    law slots (induced K M) f w y = fun t =>
      (M w y * operators (K w) (Stream.tensor (onWord (slots w) (f t)))).trace.re := by
  funext t
  exact congrArg Complex.re (move _ _ _)

variable {H : ∀ w, A w → Mat (Row n (slots w))}

/-- Conversely, a test can be read in a fixed basis with precisely this record law. -/
theorem lift (h : Test slots S H) :
    ∃ K : Branches n slots A (fun w => Row n (slots w)), Normalized slots S K ∧
      ∀ w (X : Mat (Row n (slots w))) y,
        operators (K w) X y y = (H w y * X).trace := by
  refine ⟨fun w => squareRoot (H w), ?_, fun w X y => effect_entry (h.positive w) X y⟩
  intro Y hY
  simp only [Matrix.trace, diag_apply, effect_entry (h.positive _)]
  exact h.normalized Y hY

end QuantumLearning.PaperAudit.Output

end

end Papers.quantum_learning_and_measurement
