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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseBalanced

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two basis vectors are optimal exactly in the short regime
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Encoder
variable {b c s : ℝ}


theorem ordinary (hv : Valid v) (hm : 0 < m) (h : (m : ℝ) * loss v ≤ 1) :
    design m v = basis := by
  have hb := strength_one hv hm (min_eq_left ((use_iff hm).mp h))
  have hs : runSin m v = 1 := by rw [runSin,(full_design hv hm h).2,div_self hv.1.ne']
  have hg : ground 1 = 1 := by norm_num [ground]
  have he : excited 1 = 0 := by norm_num [excited]
  rw [design,hb,hs,block,hg,he,mul_zero,zero_mul,zero_div,basis,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]

theorem long (hv : Valid v) (hm : 0 < m) (h : 1 < (m : ℝ) * loss v) :
    strength m v < 1 ∧ v < kept m v := by
  have hu : 1/(m:ℝ) < loss v := (div_lt_iff₀ (by positivity : 0 < (m:ℝ))).mpr
    (h.trans_eq (mul_comm _ _))
  have he := kept_sq hv hm
  rw [useLoss,min_eq_right hu.le] at he
  have hq : v < kept m v := by
    unfold loss at hu
    nlinarith only [kept_pos hv m,hu,he]
  refine ⟨lt_of_le_of_ne (range hv hm).2 ?_,hq⟩
  intro heq
  have : kept m v = v := by rw [kept,heq,retained_one hv]
  exact hq.ne this.symm

theorem long_strength (hv : Valid v) (hm : 0 < m) (h : 1 < (m : ℝ) * loss v) :
    strength m v ^ 2 = (v^2 / loss v) / ((m:ℝ) - 1) := by
  have hc := (Visibility.balanced hv hm).2 (long hv hm h).1
  have ht : 1 < (m:ℝ) := h.trans_le ((mul_le_mul_of_nonneg_left
    (loss_lt hv).le (by positivity : 0 ≤ (m:ℝ))).trans_eq (mul_one _))
  have hp := sub_pos.mpr ht
  have hh : noise v * (v^2/loss v) = 1 := by
    rw [← mul_div_assoc,noise_loss hv,div_self (loss_pos hv).ne']
  apply mul_left_cancel₀ (mul_pos hp (noise_pos hv)).ne'
  rw [hc]
  field_simp
  rwa [mul_div_assoc,eq_comm]

theorem attenuated (hv : Valid v) (hm : 0 < m) (h : 1 < (m : ℝ) * loss v) :
    strength (m+1) v < strength m v := by
  have hp : 1 < ((m+1:ℕ):ℝ)*loss v := by
    rw [Nat.cast_succ]
    linarith only [h,loss_pos hv]
  have ht : 1 < (m:ℝ) := h.trans_le ((mul_le_mul_of_nonneg_left
    (loss_lt hv).le (by positivity : 0 ≤ (m:ℝ))).trans_eq (mul_one _))
  apply lt_of_pow_lt_pow_left₀ 2 (range hv hm).1
  rw [long_strength hv (Nat.succ_pos _) hp,long_strength hv hm h,Nat.cast_succ]
  exact div_lt_div_of_pos_left (div_pos (sq_pos_of_pos hv.1) (loss_pos hv))
    (sub_pos.mpr ht) (by linarith)

end Encoder
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
