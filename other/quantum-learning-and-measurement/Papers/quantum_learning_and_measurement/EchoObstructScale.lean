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

public import Papers.quantum_learning_and_measurement.EchoObstructAmplify

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The channel radius and an explicit powered observable witness
-/

open scoped Matrix.Norms.L2Operator

noncomputable section
namespace Phase.UnitaryMemory

theorem echoChannel_cutoff {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ) :
    let t := min δ (1 / (2*(m : ℝ)*Real.sqrt n))
    0 ≤ t ∧ t ≤ δ ∧ (n : ℝ)*((m : ℝ)*t)^2 ≤ 1/4 ∧
      min 1 ((n : ℝ)*((m : ℝ)*δ)^2) ≤ 4*(n : ℝ)*((m : ℝ)*t)^2 := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let b := 1 / (2*(m : ℝ)*Real.sqrt n)
  have hb : 0 < b := by unfold b; positivity
  have hc : (n : ℝ)*((m : ℝ)*b)^2 = 1/4 := by
    unfold b
    field_simp
    rw [Real.sq_sqrt hnp.le]
    ring
  dsimp only
  refine ⟨le_min hd hb.le, min_le_left _ _, ?_, ?_⟩
  · refine le_trans ?_ hc.le
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hmp.le) 2) hnp.le
  rcases le_total δ b with h|h
  · rw [min_eq_left h]
    exact (min_le_right _ _).trans (by nlinarith [show 0 ≤ (n : ℝ)*((m : ℝ)*δ)^2 by positivity])
  rw [min_eq_right h, mul_assoc, hc]
  exact (min_le_left _ _).trans_eq (by norm_num)

theorem echoChannelScaledThree {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n) {t : ℝ}
    (ht : (n : ℝ) * ((m : ℝ) * t) ^ 2 ≤ 1 / 4) (f : Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ)
    (hstar : ‖f (echoChoi echoPauliZ)‖ ≤ 1) :
    ∃ s : ℝ, (s = 0 ∨ s = t ∨ s = -t) ∧ ∃ j : ℕ, (1 ≤ j ∧ j ≤ n) ∧
      (n : ℝ) * (echoRatio m ^ 4 * ((m : ℝ)*t)^2) / 6 ≤
        ‖f (echoChoi (echoZ s ^ m)) ^ j -
          echoChannelObs (echoComm (((m / 4 : ℕ) : ℝ) * s)) ^ j‖ / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : |(m : ℝ)*t| ≤ 1/2 := by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    nlinarith only [ht, mul_le_mul_of_nonneg_right hn1 (sq_nonneg ((m : ℝ)*t))]
  obtain ⟨s,hs,hh⟩ := echoThreePoint false hm ht' f hstar
  obtain ⟨hl,hr⟩ := echoRatio_bounds hm
  have hs2 : (n : ℝ)*((m : ℝ)*s)^2 ≤ 1/4 := by
    rcases hs with rfl|rfl|rfl
    · norm_num
    · exact ht
    simpa only [mul_neg, neg_sq] using ht
  have hu : (n : ℝ)*(((m / 4 : ℕ) : ℝ) * s)^2 ≤ 1/64 := by
    rw [← echoRatio_mul hm, mul_pow]
    have hrr : echoRatio m^2 ≤ 1/16 := by nlinarith
    nlinarith only [mul_le_mul hrr hs2 (by positivity) (by norm_num)]
  obtain ⟨hw,hpow⟩ := echoChannel_modulus hu
  refine ⟨s,hs,echoPowerWitness hn hw hpow hh ?_⟩
  have h4 : echoRatio m ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  nlinarith only [ht, mul_le_mul_of_nonneg_right h4
    (show 0 ≤ (n : ℝ) * ((m : ℝ)*t)^2 by positivity)]

theorem echoChannelPowerLower {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n)
    {δ : ℝ} (hd : 0 ≤ δ) (f : Mat (Fin 2 × Fin 2) →ₗ[ℂ] ℂ)
    (hstar : ‖f (echoChoi echoPauliZ)‖ ≤ 1) :
    ∃ s : ℝ, ‖echoZ s - 1‖ ≤ δ ∧ ∃ j : ℕ, (1 ≤ j ∧ j ≤ n) ∧
      min 1 ((n : ℝ)*((m : ℝ)*δ)^2) / 57624 ≤
        ‖f (echoChoi (echoZ s ^ m)) ^ j -
          echoChannelObs (echoComm (((m / 4 : ℕ) : ℝ) * s)) ^ j‖ / 2 := by
  let t := min δ (1 / (2*(m : ℝ)*Real.sqrt n))
  obtain ⟨ht,hδ,hx,hscale⟩ := echoChannel_cutoff hm hn hd
  obtain ⟨s,hs,j,hj,he⟩ := echoChannelScaledThree hm hn hx f hstar
  refine ⟨s,(echoZ_ball s).trans ?_,j,hj,le_trans ?_ he⟩
  · rcases hs with rfl|rfl|rfl
    · simpa using hd
    · rwa [abs_of_nonneg ht]
    rwa [abs_neg, abs_of_nonneg ht]
  have hh := pow_le_pow_left₀ (by norm_num) (echoRatio_bounds hm).1 4
  linarith only [hscale, mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (n : ℝ) * ((m : ℝ)*t)^2 by positivity)]

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
