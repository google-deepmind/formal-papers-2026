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

public import Papers.quantum_learning_and_measurement.ResetBridgeLimitMaximum

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Equality conditions pin down the limiting continuation probability
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Three

variable {γ : Angle} {p s t : ℝ} {S T : Gram}


lemma probability_bounds : probability ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨by linarith only [probability_range.1],by linarith only [probability_range.2]⟩

lemma probability_mul : probability * optimum = 1 := div_mul_cancel₀ _ optimum_pos.ne'

lemma early_zero (hp : p ≤ 1) : earlyPart p 0 = 2*(1-p) := by
  have hh : 4*(1-p)^2 + (1-p)*0 = (2*(1-p))^2 := by ring
  rw [earlyPart,hh,Real.sqrt_sq (by linarith)]

lemma late_equal (hp : 0 ≤ p) (he : p * optimum = 1) :
    latePart p 0 = 2*p+gradient := by
  have hh : root*Real.sqrt p = 1 := by
    have hs : (root*Real.sqrt p)^2 = 1^2 := by
      rw [mul_pow,Real.sq_sqrt hp,← optimum,mul_comm,he,one_pow]
    exact (sq_eq_sq₀ (mul_nonneg root_pos.le (Real.sqrt_nonneg _)) zero_le_one).mp hs
  have h := difference hp (show (0:ℝ) ≤ 1 by norm_num)
  rw [sub_zero,he,sub_self,hh,Real.sqrt_one,sub_self] at h
  have ht : p^2+p*(Real.sqrt p+Real.sqrt 1)^2 = (2*p+gradient)^2 := by
    rw [Real.sqrt_one]
    linarith only [h]
  rw [latePart,sub_zero,ht,Real.sqrt_sq (by linarith [gradient_big])]

theorem limiting_attained : limiting probability 0 = coefficient := by
  rw [limiting,early_zero probability_bounds.2.le,
    late_equal probability_bounds.1.le probability_mul,coefficient]
  ring

lemma late_unique (hp : 0 ≤ p) (he : 2 * p + gradient ≤ latePart p 0) :
    p = probability := by
  have hg : 0 < gradient := by linarith only [gradient_big]
  have hr := root_pos
  have h := difference hp (show (0:ℝ) ≤ 1 by norm_num)
  rw [sub_zero,mul_one] at h
  have h₁ := pow_le_pow_left₀ (by positivity) he 2
  rw [latePart,sub_zero,Real.sq_sqrt (by positivity)] at h₁
  have h₂ : gradient^2*(1-p*optimum)^2 ≤ 0 :=
    (le_add_of_nonneg_right (by positivity)).trans (h.symm.trans_le (sub_nonpos.mpr h₁))
  have he' := nonpos_of_mul_nonpos_right h₂ (pow_pos hg 2)
  exact (eq_div_iff optimum_pos.ne').mpr (by nlinarith only [he'])

theorem limiting_unique (hp : p ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : coefficient ≤ limiting p t) : p = probability ∧ t = 0 := by
  have ht' : t = 0 := by
    have h := he.trans (limiting_bound hp ht)
    exact (nonpos_of_mul_nonpos_right (by linarith only [h])
      (sub_pos.mpr gradient_big)).antisymm ht.1
  subst t
  rw [limiting,early_zero hp.2,coefficient] at he
  exact ⟨late_unique hp.1 (by linarith only [he]),rfl⟩

theorem limiting_maximum :
    IsGreatest {x | ∃ p t : ℝ, p ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 ∧
      limiting p t = x} coefficient := by
  refine ⟨⟨probability,0,Set.Ioo_subset_Icc_self probability_bounds,
    ⟨le_rfl,zero_le_one⟩,limiting_attained⟩,?_⟩
  rintro _ ⟨p,t,hp,ht,rfl⟩
  exact limiting_le hp ht

end Three
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
