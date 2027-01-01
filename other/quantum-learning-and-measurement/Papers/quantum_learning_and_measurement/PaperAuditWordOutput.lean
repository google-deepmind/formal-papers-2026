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

public import Papers.quantum_learning_and_measurement.PaperAuditWordDual

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Completely positive outputs for a family of experiments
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

/-- Abbreviation for `∀ w, d w → Matrix (o w) (Row n (slots w)) ℂ`. -/
abbrev Branches (n : ι → Type) (slots : Ω → Finset ι) (o d : Ω → Type) :=
  ∀ w, d w → Matrix (o w) (Row n (slots w)) ℂ

/-- Trace is normalized only after summing over words. -/
def Normalized (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (K : Branches n slots o d) : Prop :=
  ∀ Y : ∀ i, Mat (n i), (∀ i, proc (S i) (Y i)) →
    ∑ w, (operators (K w) (Stream.tensor (onWord (slots w) Y))).trace = 1

/-- `induced` is given by `effect (K w) (M w y)`. -/
def induced (K : Branches n slots o d) (M : ∀ w, A w → Mat (o w))
    (w : Ω) (y : A w) : Mat (Row n (slots w)) :=
  effect (K w) (M w y)

variable {K : Branches n slots o d} {M : ∀ w, A w → Mat (o w)}

theorem read [∀ w, DecidableEq (o w)] (h : Normalized slots S K)
    (hp : ∀ w y, (M w y).PosSemidef) (ht : ∀ w, ∑ y, M w y = 1) :
    Test slots S (induced K M) := by
  refine ⟨fun w y => positive _ (hp w y), ?_⟩
  intro Y hY
  refine Eq.trans ?_ (h Y hY)
  exact Finset.sum_congr rfl fun w _ =>
    total (K w) (ht w) (Stream.tensor (onWord (slots w) Y))

end QuantumLearning.PaperAudit.Output

end

end Papers.quantum_learning_and_measurement
