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

public import Papers.quantum_learning_and_measurement.PaperAuditQSpinLayers

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! # A finite estimate on the symmetric spin experiment -/

open Finset Phase QuantumLearning.GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace QuantumLearning.PaperAuditQ.Spin

/-- `center` is given by `band m (m/2-l) (m/2+l)`. -/
def center (m l : ℕ) := band m (m/2-l) (m/2+l)
/-- `width` is given by `2*l+1`. -/
def width (l : ℕ) : ℝ := 2*l+1

variable {m l : ℕ}

theorem center_normalized (hl : 2 * l + 1 ≤ m) : ∑ x, (center m l x)^2 = 1 :=
  band_normalized (by omega) (by omega)

theorem center_spread (hl : 2 * l + 1 ≤ m) : longitudinal (center m l) ≤ (width l)^2 := by
  refine band_spread (by omega) (by omega) ?_
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  rw [width,abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast (show 2*k ≤ m+(2*l+1) by omega)
  · rw [sub_le_iff_le_add]
    exact_mod_cast (show m ≤ (2*l+1)+2*k by omega)

theorem center_response (hl : 2 * l + 1 ≤ m) :
    ((m:ℝ)-width l) * (1 - 1 / width l) ≤ transverse (center m l) := by
  have hW : 0 < width l := by unfold width; positivity
  have hm : width l ≤ m := by unfold width; exact_mod_cast hl
  rw [center,band_response (by omega : m/2+l ≤ m)]
  let L := ((m:ℝ)-width l)/2
  have hL : 0 ≤ L := div_nonneg (sub_nonneg.mpr hm) (by norm_num)
  calc
    _ = 2 * ∑ _ ∈ Ico (m/2-l) (m/2+l), L / width l := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show m/2+l-(m/2-l) = 2*l by omega,
        Nat.cast_mul,Nat.cast_ofNat]
      unfold L
      field_simp
      unfold width
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) (by norm_num)
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
      have he : ((m/2+l+1-(m/2-l):ℕ):ℝ) = width l := by
        rw [show m/2+l+1-(m/2-l) = 2*l+1 by omega,width]
        norm_cast
      rw [he]
      refine div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) hW.le
      have ha : L ≤ ((m-k:ℕ):ℝ) := by
        rw [show L = _ from rfl,div_le_iff₀ (by norm_num : (0:ℝ) < 2),sub_le_iff_le_add,width]
        exact_mod_cast (show m ≤ (m-k)*2+(2*l+1) by omega)
      have hb : L ≤ (k:ℝ)+1 := by
        rw [show L = _ from rfl,div_le_iff₀ (by norm_num : (0:ℝ) < 2),sub_le_iff_le_add,width]
        exact_mod_cast (show m ≤ (k+1)*2+(2*l+1) by omega)
      rw [sq]
      exact mul_le_mul ha hb hL (by positivity)

/-- `rawBound` is given by `(v * ((1 - width l / m) * (1 - 1 / width l)))^2 / (v^2 * ((width l)^2
/ m) + (1-v^2))`. -/
def rawBound (v : ℝ) (m l : ℕ) :=
  (v * ((1 - width l / m) * (1 - 1 / width l)))^2 /
    (v^2 * ((width l)^2 / m) + (1-v^2))

/-- `signalRate` is given by `(v * transverse (center m l))^2 / (v^2 * longitudinal (center m l) +
m * (1-v^2)) / m`. -/
def signalRate (v : ℝ) (m l : ℕ) :=
  (v * transverse (center m l))^2 /
    (v^2 * longitudinal (center m l) + m * (1-v^2)) / m

theorem finite_bound {v : ℝ} (hv : Valid v) (hl : 2 * l + 1 ≤ m) :
    rawBound v m l ≤ signalRate v m l ∧ signalRate v m l ≤ uniformJ m v / m := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq : 0 < 1-v^2 := by nlinarith only [hv.1,hv.2]
  have hY : 0 ≤ longitudinal (center m l) :=
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd : 0 < v^2 * longitudinal (center m l) + (m:ℝ) * (1-v^2) := by positivity
  have hw : 0 < width l := by unfold width; positivity
  have hw' : width l ≤ m := by unfold width; exact_mod_cast hl
  have hb : 0 ≤ 1 - 1 / width l := sub_nonneg.mpr ((div_le_one hw).mpr
    (by unfold width; simp))
  constructor
  · have h : rawBound v m l =
        (v * (((m:ℝ) - width l) * (1 - 1 / width l)))^2 /
          (v^2 * (width l)^2 + (m:ℝ) * (1-v^2)) / m := by
      unfold rawBound
      have hp : 0 < v^2 * ((width l)^2 / m) + (1-v^2) := by positivity
      have hp' : 0 < v^2 * (width l)^2 + (m:ℝ) * (1-v^2) := by positivity
      field_simp
    rw [h,signalRate]
    refine div_le_div_of_nonneg_right (div_le_div₀ (sq_nonneg _) ?_ hd ?_) hm.le
    · exact pow_le_pow_left₀ (mul_nonneg hv.1.le (mul_nonneg (sub_nonneg.mpr hw') hb))
        (mul_le_mul_of_nonneg_left (center_response hl) hv.1.le) _
    · exact add_le_add_left (mul_le_mul_of_nonneg_left (center_spread hl) (sq_nonneg _)) _
  · have h := joint_lower hv (center_normalized hl)
    rw [Fintype.card_fin] at h
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hd).mpr (h.trans_eq (mul_comm _ _))) hm.le


end QuantumLearning.PaperAuditQ.Spin
end

end Papers.quantum_learning_and_measurement
