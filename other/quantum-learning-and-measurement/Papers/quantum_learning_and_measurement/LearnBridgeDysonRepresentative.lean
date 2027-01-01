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

public import Papers.quantum_learning_and_measurement.LearnBridgeSignedWeight

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Sharp microscopic stability with the factor one half for binary output distance
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

open Spin
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {M : Bath E a} {N : Bath F a}

theorem Setting.sharp_truncation (S : Setting H G) (ha : 0 < a) (hT : 0 ≤ T)
    (M : Bath E a) (N : Bath F a) :
    Truncation T M N (2 * |S.born T M - S.born T N|) := by
  have h := S.signed.truncation ha hT M N
  rw [S.signed_response ha hT,S.signed_response ha hT,sub_sub_sub_cancel_right,
    ← mul_sub,← Complex.ofReal_sub,norm_mul,RCLike.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h

theorem dyson_sharp (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) :
    Truncation T M N (2 * dyson T M N) := by
  intro n
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact dyson_le (div_nonneg (add_nonneg (partialGap_nonneg _ _ _ _)
    (tailError_nonneg ha.le hT _)) zero_le_two) fun S =>
      (le_div_iff₀ zero_lt_two).mpr ((mul_comm _ _).le.trans
        (S.setting.sharp_truncation ha hT M N n))

theorem dyson_triangle (ha : 0 < a) (hT : 0 ≤ T) (M : Bath E a) (N : Bath F a) (P : Bath H a) :
    dyson T M P ≤ dyson T M N + dyson T N P := by
  refine dyson_le (add_nonneg (dyson_nonneg ha hT _ _) (dyson_nonneg ha hT _ _)) ?_
  intro S
  exact (abs_sub_le _ _ _).trans (add_le_add (read_le_dyson ha hT M N S)
    (read_le_dyson ha hT N P S))

theorem dyson_symm (T : ℝ) (M : Bath E a) (N : Bath F a) :
    dyson T M N = dyson T N M := by
  unfold dyson outcomes
  simp_rw [abs_sub_comm _ (Trial.read _ T N)]

variable [CompleteSpace E] [CompleteSpace F]

theorem dyson_representative (ha : 0 < a) (hT : 0 < T) (hm : 0 < m)
    (hd : oneBit T M N = 0) :
    dyson T (M.averaged hT m) (N.averaged hT m) ≤
      (6*a*T)^2 * Real.exp (6*a*T) / (2*m) :=
  representative_rate ha hT hm hd (dyson_sharp ha hT.le _ _)

theorem error_stability (ha : 0 < a) (hT : 0 < T) (hm : 0 < m)
    (hd : oneBit T M N = 0) :
    |dyson T M (M.averaged hT m) - dyson T N (N.averaged hT m)| ≤
      (6*a*T)^2 * Real.exp (6*a*T) / (2*m) := by
  have hz := finite_zero ha hT hd
  let U := M.averaged hT m
  let V := N.averaged hT m
  have h₁ := dyson_triangle ha hT.le M N U
  have h₂ := dyson_triangle ha hT.le N V U
  have h₃ := dyson_triangle ha hT.le N M V
  have h₄ := dyson_triangle ha hT.le M U V
  rw [dyson_symm T V U] at h₂
  rw [dyson_symm T N M] at h₃
  have hh := dyson_representative ha hT hm hd
  rw [abs_le]
  constructor <;> linarith


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
