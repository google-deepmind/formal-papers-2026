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

public import Papers.quantum_learning_and_measurement.PaperAuditNineTest
public import Papers.quantum_learning_and_measurement.WordFamilyTen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One fixed experiment retains at least one ninth of optimal scalar information
-/

noncomputable section
namespace QuantumLearning.Nine

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordArms WordContour
    WordFamily
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate


variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [DecidableEq ι]
    [∀ i, DecidableEq (n i)] {I : Finset ι} {slots : Ω → Finset ι}
    {S : Stream.Spaces n} {D : ∀ i, Mat (n i)}
    {f : ℝ → ∀ i, Mat (n i)} {t l u : ℝ}
variable [Fintype Ω] [Nonempty Ω] [∀ i, Nonempty (n i)]

theorem nine_values (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    9 * benchmark slots S (f t) D ∈ upperBounds (values slots S f t) := by
  rintro _ ⟨_,_,H,h,rfl⟩
  exact information_le_nine h hv ht hp hf

/-- No exchange between optimization and differentiation is needed.
Every test is held fixed as its outcome law is differentiated. -/
theorem upper_nine (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    optimum slots S f t ≤ 9 * benchmark slots S (f t) D :=
  Real.sSup_le (fun _ h => nine_values hv ht hp hf slots h)
    (mul_nonneg (by norm_num) (benchmark_nonneg slots S (f t) D))

/-- The full two-sided information inequality. The hypotheses impose
differentiability only at the interior point t. -/
theorem nine (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    benchmark slots S (f t) D ≤ optimum slots S f t ∧
    optimum slots S f t ≤ 9 * benchmark slots S (f t) D :=
  ⟨lower hv ht hp hf slots,upper_nine hv ht hp hf slots⟩

/-- Any maximizing word and any admissible pair of attaining designs
give a single fixed experiment that retains at least one ninth. -/
theorem guarantee_nine (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) {w : Ω}
    (he : benchmark slots S (f t) D = score S (f t) D (slots w))
    (d : Design (slots w) S f D t) :
    d.earned ∈ values slots S f t ∧ benchmark slots S (f t) D ≤ d.earned ∧
    d.earned ≤ optimum slots S f t ∧ optimum slots S f t / 9 ≤ d.earned := by
  have hh := he.trans_le d.score_le
  have hm := d.mem slots w
  refine ⟨hm,hh,le_optimum hv ht hp hf hm,?_⟩
  linarith only [upper_nine hv ht hp hf slots, hh]

theorem fixed_choice_nine (hv : ∀ i, traceless (S i)) (ht : t ∈ Set.Ioo l u)
    (hp : ∀ x ∈ Set.Ioo l u, ∀ i, proc (S i) (f x i))
    (hf : ∀ i, HasDerivAt (fun x => f x i) (D i) t) (slots : Ω → Finset ι) :
    ∃ (w : Ω) (d : Design (slots w) S f D t),
      benchmark slots S (f t) D = score S (f t) D (slots w) ∧
      d.earned ∈ values slots S f t ∧ benchmark slots S (f t) D ≤ d.earned ∧
      d.earned ≤ optimum slots S f t ∧ optimum slots S f t / 9 ≤ d.earned := by
  obtain ⟨w,he⟩ := winning_word slots S (f t) D
  obtain ⟨d⟩ := design hv ht hp hf (slots w)
  exact ⟨w,d,he,guarantee_nine hv ht hp hf he d⟩

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
