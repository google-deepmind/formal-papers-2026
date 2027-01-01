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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseAttainment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparing successive lengths at the attenuation threshold
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

variable {L n k : ℕ}


/-- `profile` is given by `(n:ℝ)*q*(1-q)^(n-1)`. -/
def profile (n : ℕ) (q : ℝ) := (n:ℝ)*q*(1-q)^(n-1)

lemma rising {x y : ℝ} (k : ℕ) (hy : 0 ≤ y) (h : x ≤ y)
    (h₁ : y ≤ 1) (hk : ((k : ℝ) + 1) * y ≤ 1) :
    x*(1-x)^k ≤ y*(1-y)^k := by
  rcases h.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hx : 0 < 1-x := sub_pos.mpr (hxy.trans_le h₁)
  have ha : -1 ≤ (x-y)/(1-x) := (le_div_iff₀ hx).mpr (by linarith only [h₁])
  have hs := one_add_mul_le_pow (by linarith only [ha] : -2 ≤ (x-y)/(1-x)) k
  have he : 1+(x-y)/(1-x) = (1-y)/(1-x) := by
    field_simp
    ring
  rw [he,div_pow] at hs
  have hr : x ≤ y * (1+k*((x-y)/(1-x))) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1-x-k*y by linarith only [hk,h])]
  have ht := hr.trans (mul_le_mul_of_nonneg_left hs hy)
  rw [← mul_div_assoc] at ht
  exact (le_div_iff₀ (pow_pos hx _)).mp ht

theorem profile_rises {x y : ℝ} (hm : 0 < m) (hy : 0 ≤ y) (h : x ≤ y)
    (hc : (m : ℝ) * y ≤ 1) : profile m x ≤ profile m y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.cast_succ] at hc
  have h₁ : y ≤ 1 := by nlinarith only [hc,hy,show 0 ≤ (k:ℝ) by positivity]
  rw [profile,profile,mul_assoc,mul_assoc,Nat.succ_sub_one]
  exact mul_le_mul_of_nonneg_left (rising k hy h h₁ hc) (by positivity)

/-- `attenuation` is given by `(1-1/(n:ℝ))^(n-1)`. -/
def attenuation (n : ℕ) := (1-1/(n:ℝ))^(n-1)

theorem profile_left (hm : 0 < m) : profile m (1/(m:ℝ)) = attenuation m := by
  rw [profile,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0),one_mul,attenuation]

theorem profile_right (hm : 0 < m) :
    profile m (1/((m:ℝ)+1)) = attenuation (m+1) := by
  have h : (m:ℝ)*(1/((m:ℝ)+1)) = 1-1/((m:ℝ)+1) := by
    field_simp
    ring
  rw [profile,h,← pow_succ',Nat.sub_add_cancel hm,attenuation,Nat.succ_sub_one,Nat.cast_succ]

theorem attenuation_decreases (hm : 0 < m) : attenuation (m+1) ≤ attenuation m := by
  rw [← profile_left hm,← profile_right hm]
  exact profile_rises hm (by positivity) (one_div_le_one_div_of_le (by positivity)
    (le_add_of_nonneg_right zero_le_one))
    (by rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)])

end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
