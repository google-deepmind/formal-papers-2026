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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthRotate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Simultaneous adjustment preserves the price
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


variable {ι : Type} [Fintype ι] {n : ι → Type} [∀ i, Fintype (n i)]
  {X Y W : ∀ i, Mat (n i)} {e : ℂ} {p T : ℝ}

theorem contrast_eq (X Y Z : ∀ i, Mat (n i)) :
    ‖Stream.binaryContrast X Y Z‖ = 2 * ‖∑ i, halves X Y Z i‖ := by
  have he : (∑ i, halves X Y Z i) = Stream.binaryContrast X Y Z / 2 := by
    simp only [halves, half, Stream.binaryContrast, div_eq_mul_inv, Finset.sum_mul]
  rw [he, norm_div, Complex.norm_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem projected (p : ℝ) (e : ℂ) (X Y W : ∀ i, Mat (n i)) :
    (∑ i, ((weight p e (X i) (Y i) (W i)).re - p)) - p * (7/16) =
      (e * Stream.binaryContrast X Y W).re - p * allowance X Y W := by
  rw [Stream.binaryContrast, Finset.mul_sum, Complex.re_sum, allowance, mul_add,
    add_comm (p * _), ← sub_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [weight,half, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, center, rp]
  ring

variable [∀ i, DecidableEq (n i)] {V : Stream.Spaces n}

theorem improve [∀ i, Nonempty (n i)] (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hw : ∀ i, cross (V i) (W i)) (hp : 0 < p) (he : ‖e‖ = 1)
    (hs : p * allowance X Y W ≤ (e * Stream.binaryContrast X Y W).re) :
    ∃ Z, (∀ i, cross (V i) (Z i)) ∧
      (∀ i, Adjusted p (centers X Y Z i) (halves X Y Z i)) ∧
      p * (7/16 + loss (centers X Y Z)) ≤ 2 * ‖∑ i, halves X Y Z i‖ := by
  choose Z hz had hle using fun i =>
    adjust (hx i) (hy i) (uniform_tester (hv i)) (hw i) hp he
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sub_le_sub (hle i) (le_refl p))
  have ha := sub_le_sub hm (le_refl (p * (7/16)))
  rw [projected, projected] at ha
  refine ⟨Z,hz,had,?_⟩
  have h := Complex.re_le_norm (e * Stream.binaryContrast X Y Z)
  rw [norm_mul, he, one_mul, contrast_eq] at h
  change p * allowance X Y Z ≤ _
  linarith only [hs,h,ha]

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
