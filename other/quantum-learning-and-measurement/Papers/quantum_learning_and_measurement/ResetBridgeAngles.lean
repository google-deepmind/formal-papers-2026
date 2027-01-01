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

public import Papers.quantum_learning_and_measurement.ResetBridgeSigns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The accumulated angle from independently weighted signs
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

namespace Records

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

lemma arctan_diff {x y : ℝ} (hx : |x| ≤ 12 / 25) (hy : |y| ≤ 12 / 25) (he : x ≤ y) :
    (y-x) / (1+(12/25)^2) ≤ Real.arctan y - Real.arctan x ∧
      Real.arctan y - Real.arctan x ≤ y-x := by
  rcases he.eq_or_lt with he|he
  · simp [he]
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun s => 1 / (1+s^2)) he
    Real.continuous_arctan.continuousOn (fun t _ => Real.hasDerivAt_arctan t)
  have hp := sub_pos.mpr he
  have ha : |z| ≤ 12/25 := abs_le.mpr
    ⟨(abs_le.mp hx).1.trans hz.1.le,hz.2.le.trans (abs_le.mp hy).2⟩
  have hh := pow_le_pow_left₀ (abs_nonneg z) ha 2
  rw [sq_abs] at hh
  rw [← (eq_div_iff hp.ne').mp h,one_div,inv_mul_eq_div]
  exact ⟨div_le_div_of_nonneg_left hp.le (by positivity) (by linarith),
    div_le_self hp.le (by nlinarith [sq_nonneg z])⟩

theorem angular_sum {x y w : ι → ℝ} {S : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 12 / 25)
    (h : ∀ i, y i - x i = 2 * S * w i) (hs : 0 ≤ S) (hn : ∑ i, (w i) ^ 2 = 1) :
    let u := ((∑ i, Real.arctan (w i*y i)) - ∑ i, Real.arctan (w i*x i))/2
    S/(1+(12/25)^2) ≤ u ∧ u ≤ S := by
  have h₁ (i : ι) : |w i*x i| ≤ 12/25 := by
    rw [abs_mul,abs_of_nonneg (hw i)]
    exact (mul_le_of_le_one_right (hw i) (hx i)).trans (hw' i)
  have h₂ (i : ι) : |w i*y i| ≤ 12/25 := by
    rw [abs_mul,abs_of_nonneg (hw i)]
    exact (mul_le_of_le_one_right (hw i) (hy i)).trans (hw' i)
  have h₃ (i : ι) : w i*y i-w i*x i = 2*S*(w i)^2 := by
    rw [← mul_sub,h]
    ring
  have h₄ (i : ι) := arctan_diff (h₁ i) (h₂ i) (sub_nonneg.mp
    (show 0 ≤ w i*y i-w i*x i by rw [h₃];positivity))
  have h₅ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h₄ i).1
  have h₆ := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h₄ i).2
  have h₇ : (∑ i, (w i*y i-w i*x i)) = 2*S := by simp only [h₃,← Finset.mul_sum,hn,mul_one]
  rw [← Finset.sum_div,h₇,Finset.sum_sub_distrib] at h₅
  rw [h₇,Finset.sum_sub_distrib] at h₆
  rw [mul_div_assoc] at h₅
  dsimp only
  constructor <;> linarith only [h₅,h₆]

theorem product_separation {x y w : ι → ℝ} {S : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 12 / 25)
    (h : ∀ i, y i - x i = 2 * S * w i) (hs : 0 ≤ S) (hc : S ≤ 1 / 4)
    (hn : ∑ i, (w i) ^ 2 = 1) :
    12/25*S ≤ ‖(∏ i, factor (w i) (y i)) - ∏ i, factor (w i) (x i)‖/2 := by
  obtain ⟨ha,hb⟩ := angular_sum hx hy hw hw' h hs hn
  let u := ((∑ i, Real.arctan (w i*y i)) - ∑ i, Real.arctan (w i*x i))/2
  have hu : 0 ≤ u := (by positivity : 0 ≤ S/(1+(12/25)^2)).trans ha
  have hp : 0 ≤ Real.sin u := by
    have hu' : u ≤ 1/4 := hb.trans hc
    have hu2 : u^2 ≤ 6 := by nlinarith
    linarith only [Real.sin_ge_sub_cube hu,mul_le_mul_of_nonneg_left hu2 hu]
  rw [product_formula,product_formula]
  exact (retained_signs hs hc ha hb).trans
    ((mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hu) (by norm_num : (0:ℝ) ≤ 3/5)).trans
      (polar_separation (product_radius hn x) (product_radius hn y) hp))

end Records
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
