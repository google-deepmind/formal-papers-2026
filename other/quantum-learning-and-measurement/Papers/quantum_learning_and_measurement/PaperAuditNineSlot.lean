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

public import Papers.quantum_learning_and_measurement.PaperAuditNineColumn

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The joint loss estimate survives normalization of a slot
-/

noncomputable section
namespace QuantumLearning.Nine

open Finset WordContour


variable {ι : Type*} [Fintype ι] {p X u b : ι → ℝ} {r s t d K L o n l : ℝ}

/-- The normalized nominal overlap is o, the normalized measured phase is L.
The factor n accounts for both tester masses. -/
theorem one_slot (hl : 0 < l) (hl' : l < 1) (hr : 0 ≤ r)
    (ht : 0 ≤ t) (hs : t ≤ s) (hn : 0 < n) (hn' : n ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hx : ∀ i, (X i) ^ 2 ≤ 1) (hx' : ∑ i, p i * (X i) ^ 2 ≤ d ^ 2)
    (hu' : ∑ i, (u i) ^ 2 ≤ t ^ 2)
    (hb : ∀ i, |b i| ≤ u i * Real.sqrt (p i * (1 - (X i) ^ 2)))
    (hc : K = r ^ 2 * t ^ 2 + 2 * r * (∑ i, b i) - d ^ 2)
    (ho : o ≤ 1) (ho' : n * o = ∑ i, p i * overlap l (X i))
    (hL : n * L = 2 * (∑ i, l / overlap l (X i) * b i)) :
    0 ≤ 1-o ∧ 1-o ≤ loss l * d^2 ∧
      rate r s l d (1-o) K |L| := by
  refine ⟨sub_nonneg.mpr ho, ?_, ?_⟩
  · have h := total_chord hl hl' hx hp hm hx'
    rw [← ho'] at h
    have hn0 : 0 ≤ n*o := by
      rw [ho']
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (lt_of_lt_of_le (bounds hl hl' (hx i)).1
          (bounds hl hl' (hx i)).2.1).le
    have ho0 := nonneg_of_mul_nonneg_right hn0 hn
    linarith only [h, mul_le_of_le_one_left ho0 hn']
  · intro β T κ hβ hT hκ hco
    have hh (i : ι) := bounds hl hl' (hx i)
    have hc' (i : ι) := column ((hh i).1.trans_le (hh i).2.1) (hh i).2.2.1
      (hp i) (hx i) hr hT (hb i) (hco _ (hx i))
    have hn₀ : 0 ≤ o := by
      apply nonneg_of_mul_nonneg_right _ hn
      rw [ho']
      exact sum_nonneg fun i _ => mul_nonneg (hp i) ((hh i).1.le.trans (hh i).2.1)
    have hy : 1-o ≤ ∑ i, p i*(1-overlap l (X i)) := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hm, ← ho']
      exact sub_le_sub_left (mul_le_of_le_one_left hn₀ hn') _
    have hy' := mul_le_mul_of_nonneg_left hy hβ
    have he : n*L = 2*l*(∑ i, (overlap l (X i))⁻¹*b i) := by
      rw [hL,mul_assoc]
      congr 1
      rw [mul_sum]
      simp only [div_eq_mul_inv,mul_assoc]
    have hlb : 2*r*(∑ i, (overlap l (X i))⁻¹*b i) ≤ r/l*|L| := by
      have hh : n*L ≤ |L| := (mul_le_mul_of_nonneg_left (le_abs_self L) hn.le).trans
        (mul_le_of_le_one_left (abs_nonneg _) hn')
      rw [he] at hh
      rw [div_mul_eq_mul_div,le_div_iff₀ hl]
      linarith only [mul_le_mul_of_nonneg_left hh hr]
    have hsum := sum_le_sum (s:=univ) fun i _ => hc' i
    simp only [mul_assoc β, mul_assoc κ, sum_add_distrib, ← mul_sum, sum_sub_distrib] at hsum
    have hU := hu'.trans (pow_le_pow_left₀ ht hs 2)
    have hA := mul_le_mul_of_nonneg_left hU (show 0 ≤ r^2/T by positivity)
    have hB := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hs 2) (sq_nonneg r)
    have hC := mul_le_mul_of_nonneg_left hx' hκ
    rw [hc]
    simp only [div_eq_mul_inv] at hsum hA hlb ⊢
    linarith only [hsum,hA,hB,hC,hy',hlb]

end QuantumLearning.Nine
end

end Papers.quantum_learning_and_measurement
