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

public import Papers.quantum_learning_and_measurement.ListTime

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # From a directed score to an explicit one-qubit experiment -/

noncomputable section
namespace QuantumLearning.FifthSearch

open Set Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary WordFamily
    WordSelection Fifth
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator


variable {ι : Type} [Fintype ι] {α T : ℝ}

theorem scaled_gap {c d : ι → ℂ} (ht : 0 < T) (ht' : T ≤ 1) (hα : 0 < α) (h₁ : α ≤ 1)
    (h : ∀ i, Pair (c i) (d i)) (ha : ∀ i, Adjusted (price T) (c i) (d i))
    (hs : price T * (α * (7 / 16) + loss c) ≤ 2 * ‖∑ i, d i‖) :
    α*T/5 ≤ gap (useTime α T c d) c d := by
  obtain ⟨hu,hw,he⟩ := time_ok ht ht' hα h hs
  have hl : loss c ≤ loss c / α := by
    rw [le_div_iff₀ hα]
    exact mul_le_of_le_one_right (loss_nonneg h) h₁
  obtain ⟨hv,hv'⟩ := range_portion ((loss_nonneg h).trans hl)
  have hb := reduced_visibility ht ht' hv hv'.le hα h₁
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at hb
  have hn := sinh_lower ((useTime α T c d : ℂ) * ∑ i, d i)
  rw [he] at hn
  rw [gap_eq h, le_div_iff₀ (totalN_pos h _)]
  exact (mul_le_mul_of_nonneg_left (loss_price ht ht' h ha hl hu hw)
    (by positivity : 0 ≤ α*T/5)).trans (hb.trans hn)

variable {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Nonempty (n i)] {X Y W : ∀ i, Mat (n i)} {e : ℂ} {p : ℝ}
  {V : Stream.Spaces n}

theorem adjust_price (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hw : ∀ i, cross (V i) (W i)) (hp : 0 < p) (he : ‖e‖ = 1)
    (hs : p * fee α X Y W ≤ (e * Stream.binaryContrast X Y W).re) :
    ∃ Z, (∀ i, cross (V i) (Z i)) ∧
      (∀ i, Adjusted p (centers X Y Z i) (halves X Y Z i)) ∧
      p * (α*(7/16) + loss (centers X Y Z)) ≤ 2 * ‖∑ i, halves X Y Z i‖ := by
  choose Z hz had hle using fun i =>
    adjust (hx i) (hy i) (uniform_tester (hv i)) (hw i) hp he
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => sub_le_sub (hle i) (le_refl p))
  have ha := sub_le_sub hm (le_refl (p * (7/16)))
  rw [projected, projected] at ha
  refine ⟨Z,hz,had,?_⟩
  have h := Complex.re_le_norm (e * Stream.binaryContrast X Y Z)
  rw [norm_mul, he, one_mul, contrast_eq] at h
  change p * fee α X Y Z ≤ _
  unfold fee at hs ⊢
  unfold allowance at ha
  linarith only [hs,h,ha]

variable [DecidableEq ι]
theorem measured (hv : ∀ i, traceless (V i))
    (hx : ∀ i, proc (V i) (X i)) (hy : ∀ i, proc (V i) (Y i))
    (hw : ∀ i, cross (V i) (W i)) (ht : 0 < T) (ht' : T ≤ 1)
    (hα : 0 < α) (h₁ : α ≤ 1) (he : ‖e‖ = 1)
    (hs : price T * fee α X Y W ≤ (e * Stream.binaryContrast X Y W).re) :
    realizesGap V X Y (α*T/5) := by
  obtain ⟨Z,hz,ha,hl⟩ := adjust_price hv hx hy hw (price_pos ht ht') he hs
  choose F hf using fun i => (show ∃ f, tester (V i) f from ⟨_, uniform_tester (hv i)⟩)
  have hp (i : ι) : Pair (centers X Y Z i) (halves X Y Z i) :=
    pair_of_cross (hx i) (hy i) (hz i)
  let u := useTime α T (centers X Y Z) (halves X Y Z)
  apply realize_gap (W := fun i => fit u (centers X Y Z i) (halves X Y Z i) (F i) (Z i))
  · exact fun i => fit_cross (hp i) (hf i) (hz i) _
  · have h := scaled_gap ht ht' hα h₁ hp ha hl
    change α*T/5 ≤ gap u _ _ at h
    simpa only [gap,centers,halves,pair_plus,pair_minus,fit_trace (hx _) (hf _),
      fit_trace (hy _) (hf _)] using h

end QuantumLearning.FifthSearch

end

end Papers.quantum_learning_and_measurement
