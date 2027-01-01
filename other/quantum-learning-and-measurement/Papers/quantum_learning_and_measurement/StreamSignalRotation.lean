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

public import Papers.quantum_learning_and_measurement.StreamBase

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Moving each midpoint to the nonnegative real axis

The loss saved by a rotation is the midpoint norm times half the squared
chord length. When the sum of the new losses is small, every midpoint
has a common positive lower bound. Completing the square trades the
possible change of phase against the original grid score.
-/

open scoped ComplexConjugate

noncomputable section
namespace Phase.Stream

variable {ι : Type} {u c : ℂ} {y Y s k v : ℝ}

lemma rotation_norm (hu : u * conj u = 1) : ‖u‖ = 1 := by
  have h := congrArg norm hu
  rw [norm_mul, Complex.norm_conj, norm_one] at h
  nlinarith [norm_nonneg u]

lemma rotation_identity (hu : u * conj u = 1) (hc : u * c = (‖c‖ : ℂ)) :
    ‖u - 1‖ ^ 2 * ‖c‖ = 2 * ((1 - c.re) - (1 - ‖c‖)) := by
  have h : c = conj u * (‖c‖ : ℂ) := by
    rw [← hc, ← mul_assoc, mul_comm (conj u), hu, one_mul]
  have he := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.conj_re] at he
  have hs : ‖u - 1‖ ^ 2 = 2 * (1 - u.re) := by
    have hn : ‖u‖ ^ 2 = 1 := by rw [rotation_norm hu, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero] at hn ⊢
    linarith only [hn]
  rw [hs]
  linarith only [he]

/-- `rotationCost` is given by `Real.sqrt (2 * (Y-y) / (1-y))`. -/
def rotationCost (Y y : ℝ) := Real.sqrt (2 * (Y-y) / (1-y))

theorem rotation_error [Fintype ι] {c w u x : ι → ℂ} {d : ι → ℝ}
    (hu : ∀ i, u i * conj (u i) = 1) (hc : ∀ i, u i * c i = (‖c i‖ : ℂ))
    (hx : ∀ i, x i = u i * w i) (hd : ∀ i, d i = 1 - ‖c i‖)
    (hd₀ : ∀ i, 0 ≤ d i) (hd₁ : ∑ i, d i < 1) :
    ‖(∑ i, x i) - ∑ i, w i‖ ≤
      (∑ i, ‖x i‖) * rotationCost (∑ i, (1 - (c i).re)) (∑ i, d i) := by
  have hδ (i : ι) : 0 ≤ (1 - (c i).re) - d i := by
    rw [hd]
    linarith only [Complex.re_le_norm (c i)]
  have hchord (i : ι) : ‖u i - 1‖ ≤ rotationCost (∑ j, (1 - (c j).re)) (∑ j, d j) := by
    have h₁ := Finset.single_le_sum (fun j _ => hd₀ j) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (fun j _ => hδ j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib] at h₂
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (sub_pos.mpr hd₁)]
    calc
      _ ≤ ‖u i - 1‖ ^ 2 * ‖c i‖ :=
        mul_le_mul_of_nonneg_left (by linarith only [hd i,h₁]) (sq_nonneg _)
      _ = 2 * ((1 - (c i).re) - d i) := by
        rw [hd]
        exact rotation_identity (hu i) (hc i)
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by norm_num)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [hx i, ← sub_one_mul, norm_mul, norm_mul, rotation_norm (hu i), one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hchord i) (norm_nonneg _)

lemma rotation_margin (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) (hY : y ≤ Y) :
    (1/2 + y/3) * rotationCost Y y + (7/32 + y/2) ≤ 11/32 + Y := by
  have hp : 0 < 1-y := by linarith only [hy']
  have hs : rotationCost Y y ^ 2 * (1-y) = 2 * (Y-y) := by
    rw [rotationCost, Real.sq_sqrt (div_nonneg
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hY)) hp.le), div_mul_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ hp
  linarith only [sq_nonneg ((1-y)*rotationCost Y y - (1/2+y/3)),
    congrArg (fun z => (1-y)*z) hs,
    mul_nonneg hy (show 0 ≤ 5/12-10*y/9 by linarith only [hy'])]

theorem coherent_margin (hk : 0 ≤ k) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4) (hY : y ≤ Y)
    (hs : s ≤ k * (1 / 2 + y / 3)) (hg : k * (11 / 32 + Y) ≤ v + s * rotationCost Y y) :
    k * (7/32 + y/2) ≤ v := by
  have hq : 0 ≤ rotationCost Y y := Real.sqrt_nonneg _
  linarith only [hg, mul_le_mul_of_nonneg_right hs hq,
    mul_le_mul_of_nonneg_left (rotation_margin hy hy' hY) hk]


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
