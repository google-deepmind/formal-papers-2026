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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseCompact

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Maximizing the scalar loss profile by the Bernoulli inequality
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}


lemma falling {x y : ℝ} (k : ℕ) (hx : 0 ≤ x) (h : x ≤ y)
    (h₁ : y ≤ 1) (hk : 1 ≤ ((k : ℝ) + 1) * x) :
    y*(1-y)^k ≤ x*(1-x)^k := by
  rcases h₁.eq_or_lt with rfl | hy
  · obtain _ | k := k
    · simpa using hk
    · rw [sub_self,zero_pow (Nat.succ_ne_zero _),mul_zero]
      exact mul_nonneg hx (pow_nonneg (sub_nonneg.mpr h) _)
  have hp : 0 < 1-y := sub_pos.mpr hy
  have ha := div_nonneg (sub_nonneg.mpr h) hp.le
  have hs := one_add_mul_le_pow (by linarith only [ha] : -2 ≤ (y-x)/(1-y)) k
  have he : 1+(y-x)/(1-y) = (1-x)/(1-y) := by
    field_simp
    ring
  rw [he,div_pow] at hs
  have hr : y ≤ x * (1+k*((y-x)/(1-y))) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (k:ℝ)*x-(1-y) by linarith only [hk,h])]
  have ht := hr.trans (mul_le_mul_of_nonneg_left hs hx)
  rw [← mul_div_assoc] at ht
  exact (le_div_iff₀ (pow_pos hp _)).mp ht

theorem profile_falls {x y : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (h : x ≤ y)
    (h₁ : y ≤ 1) (hc : 1 ≤ (m : ℝ) * x) : profile m y ≤ profile m x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.cast_succ] at hc
  rw [profile,profile,mul_assoc,mul_assoc,Nat.succ_sub_one]
  exact mul_le_mul_of_nonneg_left (falling k hx h h₁ hc) (by positivity)

theorem profile_maximum (hv : Valid v) (hm : 0 < m) {x : ℝ} (hx : x ≤ loss v) :
    profile m x ≤ profile m (useLoss m v) := by
  rcases le_total x (1/(m:ℝ)) with h|h
  · exact profile_rises hm (use_pos hv hm).le (le_min hx h)
      ((mul_comm _ _).trans_le (used_mul hm v))
  rw [useLoss,min_eq_right (h.trans hx)]
  exact profile_falls hm (by positivity) h (hx.trans (loss_lt hv).le)
    (by rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)])

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
