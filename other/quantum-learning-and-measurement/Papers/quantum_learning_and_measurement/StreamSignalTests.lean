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

public import Papers.quantum_learning_and_measurement.StreamSignalRotation
public import Papers.quantum_learning_and_measurement.StreamSignalSides

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Three tests suffice

The first two tests fold the imaginary signs inside the two real sign
groups. If both groups fall short, the third test keeps the original
contrasts after the midpoint rotations and uses every site at unit scale.
-/

open scoped ComplexConjugate

noncomputable section
namespace Phase.Stream

variable {s y k v : ℝ}

lemma third_gain (hk : 0 ≤ k) (hy : 0 ≤ y) (hy' : y ≤ 1 / 4)
    (hs : s ≤ k * (1 / 2 + y / 3)) (hv : k * (7 / 32 + y / 2) ≤ v) :
    33/400 * k ≤ Real.exp (-y) / 2 * (v - s * signalLoss (9/10)) := by
  have hs' : s ≤ k * (7/12) := hs.trans (mul_le_mul_of_nonneg_left (by linarith) hk)
  have herr : s * signalLoss (9/10) ≤ k/48 := by
    have h := mul_le_mul_of_nonneg_right hs' (show 0 ≤ signalLoss (9/10) by norm_num [signalLoss])
    norm_num [signalLoss] at h ⊢
    linarith only [h,hk]
  have hq : 33/400 ≤ (1-y)/2 * (7/32+y/2-1/48) := by
    linarith only [mul_nonneg hy (sub_nonneg.mpr hy'),hy]
  have he : 1-y ≤ Real.exp (-y) := by linarith only [Real.add_one_le_exp (-y)]
  calc
    _ ≤ (1-y)/2 * (7/32+y/2-1/48) * k := mul_le_mul_of_nonneg_right hq hk
    _ = (1-y)/2 * (k * (7/32+y/2-1/48)) := by ring
    _ ≤ _ := mul_le_mul (by linarith only [he]) (by linarith only [hv,herr])
      (mul_nonneg hk (by linarith only [hy])) (by positivity)

variable {ι : Type} [Fintype ι] {c w u x : ι → ℂ} {d : ι → ℝ}

theorem third_test (hd : ∀ i, 0 ≤ d i) (hk : 0 ≤ k)
    (hy : ∑ i, d i ≤ 1 / 4) (hs : ∑ i, ‖x i‖ ≤ k * (1 / 2 + (∑ i, d i) / 3))
    (hs' : ∑ i, ‖x i‖ ≤ 9 / 10) (hv : k * (7 / 32 + (∑ i, d i) / 2) ≤ ‖∑ i, x i‖) :
    33/400 * k ≤ signalGap Finset.univ x d 1 := by
  have h := signal_odd Finset.univ x hd zero_le_one
    ((one_mul _).trans_le hs') (by norm_num)
  simp only [one_mul] at h
  exact (third_gain hk (Finset.sum_nonneg fun i _ => hd i) hy hs hv).trans h

/-- The three alternatives use only the midpoint phases and the given grid
witness. The result also covers k = 0 and the empty list. -/
theorem three_signals [DecidableEq ι] (hk : 0 ≤ k) (hk' : k ≤ 50 / 33)
    (hu : ∀ i, u i * conj (u i) = 1) (hc : ∀ i, u i * c i = (‖c i‖ : ℂ))
    (hx : ∀ i, x i = u i * w i) (hd : ∀ i, d i = 1 - ‖c i‖) (hd₀ : ∀ i, 0 ≤ d i)
    (hgrid : k * (11 / 32 + ∑ i, (1 - (c i).re)) ≤ ‖∑ i, w i‖) :
    33/400 * k ≤ groupGap (positiveSide x) x d ∨
    33/400 * k ≤ groupGap (positiveSide x)ᶜ x d ∨
    33/400 * k ≤ signalGap Finset.univ x d 1 := by
  rcases hk.eq_or_lt with h|hk
  · left
    rw [← h, mul_zero]
    unfold groupGap signalGap
    positivity
  rcases le_or_gt (33/400 * k) (groupGap (positiveSide x) x d) with h|h₁
  · exact Or.inl h
  right
  rcases le_or_gt (33/400 * k) (groupGap (positiveSide x)ᶜ x d) with h|h₂
  · exact Or.inl h
  right
  have hy : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd₀ i
  have hY : (∑ i, d i) ≤ ∑ i, (1 - (c i).re) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hd]
    exact sub_le_sub_left (Complex.re_le_norm _) _
  have hw : (∑ i, ‖w i‖) = ∑ i, ‖x i‖ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx i, norm_mul, rotation_norm (hu i), one_mul]
  have hsmall := two_shortfalls hd₀ hk.le hk' h₁ h₂
  obtain ⟨hy',hs,hs'⟩ := small_contrast hk hk' hy hY
    (hgrid.trans ((norm_sum_le _ _).trans_eq hw)) hsmall
  apply third_test hd₀ hk.le hy'.le hs.le hs'.le
  apply coherent_margin hk.le hy hy'.le hY hs.le
  have herr := rotation_error hu hc hx hd hd₀ (by linarith only [hy'])
  have hnorm := norm_sub_norm_le (∑ i, w i) (∑ i, x i)
  rw [norm_sub_rev] at hnorm
  linarith only [herr,hnorm,hgrid]


end Phase.Stream
end

end Papers.quantum_learning_and_measurement
