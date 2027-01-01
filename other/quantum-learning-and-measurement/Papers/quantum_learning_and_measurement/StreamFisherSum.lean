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

public import Papers.quantum_learning_and_measurement.StreamFisherBall

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Summing local phase estimates without a loss depending on the number of sites
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Stream.ListFI

open Phase.Metrology

variable {ι : Type} [Fintype ι]
variable {q b s v w : ι → ℝ} {Q y R J : ℝ}

lemma ratio_sq (hQ : Q ∈ Set.Icc (0 : ℝ) 1) : (Q / cq Q)^2 ≤ 1 := by
  have hx := ratio_unit hQ
  exact le_trans (pow_le_pow_left₀ hx.1 hx.2 2) (by norm_num)

lemma sum_loss (hq : q ∈ ball ι)
    (hw : ∀ i, w i ≤ (9 / 20) * (q i / cq (lengthQ q)) ^ 2) :
    (∑ i, w i) ≤ (9/20)*(lengthQ q / cq (lengthQ q))^2 ∧ (∑ i, w i) ≤ 1/2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hw i
  simp only [div_pow,← Finset.mul_sum,← Finset.sum_div,← length_sq] at hs
  rw [←div_pow] at hs
  exact ⟨hs,by linarith only [hs,ratio_sq (length_unit hq)]⟩

lemma slope_discount {t : ℝ} (hQ : Q ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ≤ (9 / 20) * (Q / cq Q) ^ 2) (hR : 0 ≤ R) (ht : (1 - y / 3) ^ 3 * t ≤ R) :
    t ≤ R / (1-3*(Q / cq Q)^2/20)^3 := by
  have h₁ : 0 < 1-3*(Q / cq Q)^2/20 := by linarith only [ratio_sq hQ]
  rw [le_div_iff₀ (pow_pos h₁ 3),mul_comm]
  rcases le_total 0 t with hp|hp
  · exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h₁.le (by linarith only [hy] : 1-3*(Q / cq Q)^2/20 ≤ 1-y/3)
        3) hp).trans ht
  exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h₁.le _) hp).trans hR

lemma sum_threshold
    (hb : Real.sqrt J ≤ 2 * cq (lengthQ q) * (∑ i, b i))
    (hs : ∀ i, b i ≤ (1 + Real.sqrt (5 / 2)) * (q i / cq (lengthQ q)) * s i + (5 / 6) * v i) :
    Real.sqrt J ≤ (1+Real.sqrt (5/2))*lengthQ q * Real.sqrt (∑ i, 4*s i ^ 2) +
      (5/3)*cq (lengthQ q)*(∑ i, v i) := by
  have hc : 0 < cq (lengthQ q) := lt_of_lt_of_le zero_lt_one (cq_ge _)
  have h (i : ι) : 2*cq (lengthQ q)*b i ≤
      (1+Real.sqrt (5/2))*(q i*(2*s i)) + (5/3)*cq (lengthQ q)*v i := by
    refine (mul_le_mul_of_nonneg_left (hs i) (by positivity : 0 ≤ 2*cq (lengthQ q))).trans ?_
    exact le_of_eq (by field_simp; ring)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at ht
  apply (hb.trans ht).trans
  have hq' := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ q (fun i => 2*s i)
  simp only [mul_pow,show (2:ℝ)^2 = 4 by norm_num] at hq'
  rw [mul_assoc _ (lengthQ q)]
  exact add_le_add (mul_le_mul_of_nonneg_left hq' (by positivity)) le_rfl

/-- The scalar coefficient estimate is the same one used for identical copies. -/
theorem assemble (hq : q ∈ ball ι) (hj : 0 ≤ J)
    (hb : Real.sqrt J ≤ 2 * cq (lengthQ q) * (∑ i, b i))
    (hs : ∀ i, b i ≤ (1 + Real.sqrt (5 / 2)) * (q i / cq (lengthQ q)) * s i + (5 / 6) * v i)
    (hy : y ≤ (9 / 20) * (lengthQ q / cq (lengthQ q)) ^ 2)
    (hR : 0 ≤ R) (hr : (1 - y / 3) ^ 3 * (∑ i, v i) ≤ R) :
    J ≤ (547/100)^2 * max (∑ i, 4*s i ^ 2) (R^2) := by
  have ht := sum_threshold hb hs
  let Q := lengthQ q
  let A := ∑ i, 4*s i ^ 2
  let B := max (Real.sqrt A) R
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hQ : Q ∈ Set.Icc (0:ℝ) 1 := length_unit hq
  have hQ' := hQ.1
  have hc : 0 < cq Q := lt_of_lt_of_le zero_lt_one (cq_ge _)
  have h₁ : 0 < 1-3*(Q/cq Q)^2/20 := by linarith only [ratio_sq hQ]
  have hup : Real.sqrt J ≤ (547/100)*B := by
    refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (coefficient_sum hQ) hB))
    rw [add_mul _ _ B]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_left (le_max_left (Real.sqrt A) R)
        (by positivity : 0 ≤ (1+Real.sqrt (5/2))*Q)
    rw [div_mul_eq_mul_div _ _ B,mul_div_assoc _ B _]
    exact mul_le_mul_of_nonneg_left
      ((slope_discount hQ hy hR hr).trans
        (div_le_div_of_nonneg_right (le_max_right (Real.sqrt A) R) (by positivity)))
      (by positivity : 0 ≤ (5/3)*cq Q)
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hup 2
  rw [Real.sq_sqrt hj,mul_pow] at h2
  apply h2.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold B
  rcases le_total (Real.sqrt A) R with h|h
  · rw [max_eq_right h]
    exact le_max_right _ _
  rw [max_eq_left h,Real.sq_sqrt hA]
  exact le_max_left _ _


end Phase.Stream.ListFI
end

end Papers.quantum_learning_and_measurement
