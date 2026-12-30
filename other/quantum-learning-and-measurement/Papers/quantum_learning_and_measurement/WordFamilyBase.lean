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

public import Papers.quantum_learning_and_measurement.StreamLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Experiments with a choice of words

Words have distinct slots. Their labels are arbitrary, so different
orderings can share the same slot set while keeping distinct effects.
Outcomes, dimensions and the number of factors may all vary with the
word. The slot universe itself need not be finite.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordFamily

/-- Abbreviation for `∀ i : I, n i`. -/
abbrev Row {ι : Type} (n : ι → Type) (I : Finset ι) := ∀ i : I, n i

/-- Abbreviation for `X i`. -/
abbrev onWord {ι : Type} {β : ι → Type} (I : Finset ι) (X : ∀ i, β i) (i : I) := X i

variable {ι Ω : Type} {n : ι → Type} {A : Ω → Type}
    {slots : Ω → Finset ι} {S : Stream.Spaces n} {X D V U : ∀ i, Mat (n i)}
    {H : ∀ w, A w → Mat (Row n (slots w))}
    {B T : ∀ w, Mat (Row n (slots w))}

variable [Fintype Ω] [∀ w, Fintype (A w)] [∀ i, Fintype (n i)]
    [DecidableEq ι] [∀ i, DecidableEq (n i)]

/-- Only the complete sum is normalized. Every occurrence of slot i
uses the same deterministic input Y i. -/
structure Test (slots : Ω → Finset ι) (S : Stream.Spaces n)
    (H : ∀ w, A w → Mat (Row n (slots w))) : Prop where
  /-- `Test.positive` has type `∀ w y, (H w y).PosSemidef`. -/
  positive : ∀ w y, (H w y).PosSemidef
  /-- `Test.normalized` in experiments with a choice of words. -/
  normalized : ∀ Y : ∀ i, Mat (n i), (∀ i, proc (S i) (Y i)) →
    ∑ w, ∑ y, (H w y * Stream.tensor (onWord (slots w) Y)).trace = 1

/-- Fisher information computed with the insertion formula. -/
def fisher (slots : Ω → Finset ι) (H : ∀ w, A w → Mat (Row n (slots w)))
    (X D : ∀ i, Mat (n i)) : ℝ :=
  ∑ w, Stream.fisher (H w) (onWord (slots w) X) (onWord (slots w) D)

/-- Real law of the complete record (word, outcome), with the experiment
fixed while the common parameter varies. -/
def law (slots : Ω → Finset ι) (H : ∀ w, A w → Mat (Row n (slots w)))
    (f : ℝ → ∀ i, Mat (n i)) (w : Ω) (y : A w) (t : ℝ) : ℝ :=
  rp (H w y) (Stream.tensor (onWord (slots w) (f t)))

/-- Ordinary classical information, omitting the null records. -/
def information (slots : Ω → Finset ι) (H : ∀ w, A w → Mat (Row n (slots w)))
    (f : ℝ → ∀ i, Mat (n i)) (t : ℝ) : ℝ :=
  ∑ w, ∑ y, if 0 < law slots H f w y t then
    deriv (law slots H f w y) t ^ 2 / law slots H f w y t else 0

theorem Test.total_psd (h : Test slots S H) (w : Ω) :
    (∑ y, H w y).PosSemidef :=
  posSemidef_sum _ (fun y _ => h.positive w y)

/-- Word probabilities of an arbitrary deterministic assignment. -/
theorem Test.mass (h : Test slots S H) (hx : ∀ i, proc (S i) (X i)) :
    ∑ w, rp (∑ y, H w y) (Stream.tensor (onWord (slots w) X)) = 1 := by
  have ht := congrArg Complex.re (h.normalized X hx)
  simpa only [rp, Matrix.sum_mul, trace_sum, Complex.re_sum, Complex.one_re] using ht

variable {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}

theorem Test.law_nonneg (h : Test slots S H) (hx : ∀ i, proc (S i) (f t i))
    (w : Ω) (y : A w) : 0 ≤ law slots H f w y t :=
  rp_nonneg (h.positive w y) (Stream.tensor_psd fun i => (hx i).1)

theorem Test.law_total (h : Test slots S H) (hx : ∀ i, proc (S i) (f t i)) :
    ∑ w, ∑ y, law slots H f w y t = 1 := by
  simpa only [law, rp, Complex.re_sum, Complex.one_re] using
    congrArg Complex.re (h.normalized (f t) hx)

theorem Test.null_deriv (h : Test slots S H) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t)
    (w : Ω) (y : A w) (hz : law slots H f w y t = 0) :
    deriv (law slots H f w y) t = 0 :=
  Stream.null_law_derivative (V := onWord (slots w) S)
    (f := fun x => onWord (slots w) (f x)) (D := onWord (slots w) D)
    ht (fun x h i => hp x h i) (fun i => hf i) (h.positive w) hz

theorem Test.information_eq (h : Test slots S H) (hx : ∀ i, proc (S i) (f t i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) :
    information slots H f t = fisher slots H (f t) D :=
  Finset.sum_congr rfl fun w _ => Stream.lawInformation_eq
    (f := fun x => onWord (slots w) (f x)) (D := onWord (slots w) D)
    (fun i => (hx i).1) (fun i => hf i) (h.positive w)

end QuantumLearning.WordFamily

end

end Papers.quantum_learning_and_measurement
