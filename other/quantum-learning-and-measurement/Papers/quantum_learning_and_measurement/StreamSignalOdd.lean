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
# Odd parts of products with unrelated increments

Inserting one more factor exchanges the even and odd parts. Simultaneous
fourth and fifth degree bounds control the remainders in terms of the sum
of the norms. The cubic estimate then has the geometric factor 1/(1-r²/20).
-/

noncomputable section
namespace Phase.Stream

variable {ι : Type} {a t q r : ℝ}

/-- `oddProduct` is given by `((∏ i ∈ I, (1 + z i)) - ∏ i ∈ I, (1 - z i)) / 2`. -/
def oddProduct (I : Finset ι) (z : ι → ℂ) :=
  ((∏ i ∈ I, (1 + z i)) - ∏ i ∈ I, (1 - z i)) / 2

private def evenProduct (I : Finset ι) (z : ι → ℂ) :=
  ((∏ i ∈ I, (1 + z i)) + ∏ i ∈ I, (1 - z i)) / 2

private def evenError (t q : ℝ) := t ^ 2 / 2 + q * t ^ 4 / 4
private def oddError (t q : ℝ) := t ^ 3 / 6 + q * t ^ 5 / 20

private lemma odd_compress (ht : 0 ≤ t) (hq : 0 ≤ q)
    (he : 1 / 6 + q * r ^ 2 / 20 = q) (hr : t ≤ r) :
    oddError t q ≤ q * t ^ 3 := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hr 2) hq
  have hb : 1/6 + q * t ^ 2 / 20 ≤ q := by linarith only [he, h]
  unfold oddError
  linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg ht 3)]

private lemma even_increment (ht : 0 ≤ t) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (he : 1 / 6 + q * r ^ 2 / 20 = q) (hr : t ≤ r) :
    evenError t q + a * (oddError t q + t) ≤ evenError (a + t) q := by
  have h := mul_le_mul_of_nonneg_left (odd_compress ht hq he hr) ha
  unfold evenError
  linarith only [h, show 0 ≤ a ^ 2 / 2 + q / 4 * (6*t^2*a^2 + 4*t*a^3 + a^4) by positivity]

private lemma odd_increment (ht : 0 ≤ t) (ha : 0 ≤ a) (hq : 0 ≤ q) :
    oddError t q + a * evenError t q ≤ oddError (a + t) q := by
  unfold oddError evenError
  linarith only [show 0 ≤ (3*t*a^2 + a^3)/6 +
    q/20 * (10*t^3*a^2 + 10*t^2*a^3 + 5*t*a^4 + a^5) by positivity]

private theorem parity_estimates (I : Finset ι) (z : ι → ℂ) (hq : 0 ≤ q)
    (he : 1 / 6 + q * r ^ 2 / 20 = q) (hr : ∑ i ∈ I, ‖z i‖ ≤ r) :
    ‖evenProduct I z - 1‖ ≤ evenError (∑ i ∈ I, ‖z i‖) q ∧
    ‖oddProduct I z - ∑ i ∈ I, z i‖ ≤ oddError (∑ i ∈ I, ‖z i‖) q := by
  classical
  induction I using Finset.induction_on with
  | empty => norm_num [evenProduct, oddProduct, evenError, oddError]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi] at hr
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have ht : 0 ≤ ∑ j ∈ I, ‖z j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hr' := (le_add_of_nonneg_left (norm_nonneg (z i))).trans hr
    obtain ⟨h₀,h₁⟩ := ih hr'
    have heven : evenProduct (insert i I) z - 1 =
        (evenProduct I z - 1) + z i * oddProduct I z := by
      simp only [evenProduct, oddProduct, Finset.prod_insert hi]
      ring
    have hodd : oddProduct (insert i I) z - (z i + ∑ j ∈ I, z j) =
        (oddProduct I z - ∑ j ∈ I, z j) + z i * (evenProduct I z - 1) := by
      simp only [evenProduct, oddProduct, Finset.prod_insert hi]
      ring
    rw [heven, hodd]
    constructor
    · refine (norm_add_le _ _).trans (le_trans ?_ (even_increment ht (norm_nonneg _) hq he hr'))
      rw [norm_mul]
      refine add_le_add h₀ (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact le_trans (norm_le_norm_sub_add _ _) (add_le_add h₁ (norm_sum_le _ _))
    · refine (norm_add_le _ _).trans (le_trans ?_ (odd_increment ht (norm_nonneg _) hq))
      rw [norm_mul]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))

/-- Bound the odd remainder for an arbitrary subset of different factors. -/
theorem odd_product_lower (I : Finset ι) (z : ι → ℂ)
    (hr : ∑ i ∈ I, ‖z i‖ ≤ r) (hr' : r ≤ 1) :
    ‖∑ i ∈ I, z i‖ - (∑ i ∈ I, ‖z i‖) * (r ^ 2 / (6 * (1 - r ^ 2 / 20))) ≤
      ‖oddProduct I z‖ := by
  let q := 1 / (6 * (1 - r ^ 2 / 20))
  have ht : 0 ≤ ∑ i ∈ I, ‖z i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hr₀ := ht.trans hr
  have hp : 0 < 6 * (1 - r ^ 2 / 20) := by nlinarith
  have hq : 0 ≤ q := div_nonneg zero_le_one hp.le
  have he : 1/6 + q * r ^ 2 / 20 = q := by
    have h : q * (6 * (1 - r ^ 2 / 20)) = 1 := div_mul_cancel₀ _ hp.ne'
    linarith only [h]
  have h := (parity_estimates I z hq he hr).2.trans (odd_compress ht hq he hr)
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hr 2) (mul_nonneg hq ht)
  have hd := norm_sub_norm_le (∑ i ∈ I, z i) (oddProduct I z)
  rw [norm_sub_rev] at hd
  rw [show r ^ 2 / (6 * (1 - r ^ 2 / 20)) = q * r ^ 2 by unfold q; ring]
  linarith only [h, hm, hd]


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
