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

public import Papers.quantum_learning_and_measurement.PhaseInterpolation
public import Papers.quantum_learning_and_measurement.PhaseSandwich

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Comparing the absolute phase score and the cubic program

The positive and negative quadratures turn half the real contrast into
imaginary contrast. A common scaling then controls both parts of the trace.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

private lemma phased_psd {n : Type*} [Finite n] {H : Mat n}
    (hh : H.PosSemidef) :
    (fromBlocks H (Complex.I • H) (Complex.I • H)ᴴ H).PosSemidef := by
  classical
  let _ := Fintype.ofFinite n
  have hu : Complex.I * conj Complex.I = 1 := by simp
  have hp := (repeated_block_psd hh).mul_mul_conjTranspose_same
    (fromBlocks (Complex.I • (1 : Mat n)) (0 : Mat n) (0 : Mat n) (1 : Mat n))
  simpa only [fromBlocks_multiply, fromBlocks_conjTranspose, conjTranspose_smul,
    Complex.star_def, conjTranspose_zero, conjTranspose_one, zero_mul, mul_zero, zero_add,
    add_zero, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
    mul_comm (conj Complex.I), hu, one_smul] using hp

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
variable {X₀ X₁ Z : Mat n} {L M : ℕ}

/-- Real contrast becomes imaginary contrast, at half the loss. -/
theorem cross.real_turn (hz : cross V Z) :
    ∃ W, cross V W ∧ ∀ X, proc V X →
      1 - rp X W = (1 - rp X Z) / 2 ∧ (X * W).trace.im = (1 - rp X Z) / 2 := by
  obtain ⟨F,G,hf,hg,hp⟩ := hz
  let H := quadrature F Z G 1
  let K := quadrature F Z G (-1)
  have hh : H.PosSemidef := quadrature_psd hp (by simp)
  have hk : K.PosSemidef := quadrature_psd hp (by simp)
  have hs : tester V (H+K) := by
    unfold H K
    rw [quadrature_sum,smul_add]
    exact hf.mix hg (by norm_num) (by norm_num) (by norm_num)
  refine ⟨H + Complex.I • K, ⟨_,_,hs,hs,?_⟩, ?_⟩
  · simpa only [fromBlocks_add, conjTranspose_add] using (repeated_block_psd hh).add (phased_psd hk)
  intro X hx
  have ha : rp X H = (1 + rp X Z) / 2 := by
    unfold H
    rw [rp_comm, quadrature_rp (hf.rp_eq hx) (hg.rp_eq hx) hx.1.isHermitian, one_mul]
    rfl
  have hb : rp X K = (1 - rp X Z) / 2 := by
    unfold K
    rw [rp_comm, quadrature_rp (hf.rp_eq hx) (hg.rp_eq hx) hx.1.isHermitian,
      neg_one_mul, Complex.neg_re, ← sub_eq_add_neg]
    rfl
  unfold rp at ha hb ⊢
  rw [mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, Complex.add_re,
      Complex.I_mul_re,
    Complex.add_im, Complex.I_mul_im, trace_im_zero hx.1.isHermitian hh.isHermitian,
    trace_im_zero hx.1.isHermitian hk.isHermitian]
  exact ⟨by linarith, by linarith⟩

omit [Fintype n] [DecidableEq n] in
lemma cubic_charge_scaling {y : ℝ} (hy : 0 ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t^2 * y ≤ 1/2 ∧
      11/32 ≤ (11/32 + y) * t * (1 - t^2 * y / 3)^3 := by
  rcases le_total y (1/2) with h|h
  · refine ⟨1,zero_le_one,le_rfl,by simpa using h,?_⟩
    rw [mul_one, one_pow, one_mul]
    have hw : 1 - y ≤ (1 - y/3)^3 := by
      linarith only [mul_nonneg (sq_nonneg y) (show 0 ≤ 9-y by linarith)]
    exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_left hw (show 0 ≤ 11/32 + y by positivity))
  · have hp : 0 < 2*y := by linarith
    have ht := Real.one_le_sqrt.mpr (show 1 ≤ 2*y by linarith)
    have he : (1 / Real.sqrt (2*y))^2 * y = 1/2 := by
      rw [div_pow, Real.sq_sqrt hp.le]
      have hy' : 0 < y := by linarith
      field_simp
    refine ⟨1 / Real.sqrt (2*y),by positivity,(div_le_one (by positivity)).mpr ht,he.le,?_⟩
    have hbase : 11/32 + 1/2 ≤ (11/32 + y) * (1 / Real.sqrt (2*y)) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hp.le]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y-2*(11/32)^2 by linarith)]
    rw [he]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right hbase (by norm_num :
      (0:ℝ) ≤ (1 - 1/2/3)^3))

omit [Fintype n] [DecidableEq n] in
private lemma combine_parts {a r : ℝ} {x : ℂ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hre : a * |x.re| ≤ 2 * r) (him : a * |x.im| ≤ r) :
    a * ‖x‖ ≤ Real.sqrt 5 * r := by
  have hu := pow_le_pow_left₀ (by positivity) hre 2
  have hv := pow_le_pow_left₀ (by positivity) him 2
  rw [mul_pow,sq_abs] at hu hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [hu,hv]

variable [Nonempty n]

/-- Every individual feasible block obeys the comparison. -/
theorem score_le_R (L : ℕ) (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hz : cross V Z) :
    score L X₀ X₁ Z ≤ Real.sqrt 5 / (11/32) * R V L (mid X₀ X₁) (X₁-X₀) := by
  let C := mid X₀ X₁
  let D := X₁ - X₀
  let y := scaledLoss L C Z
  have hc : proc V C := h₀.mid h₁
  have hd : D.IsHermitian := h₁.1.isHermitian.sub h₀.1.isHermitian
  have hy : 0 ≤ y := hz.scaledLoss_nonneg L hc
  obtain ⟨t,ht,ht',hs,hw⟩ := cubic_charge_scaling hy
  let w := (1 - t^2 * y / 3)^3
  have hw0 : 0 ≤ w := weight_nonneg hs
  have him := weakened_im_le_R hv hc hd hz ht ht' (le_refl (t^2*y)) hs
  obtain ⟨W,hW,htrace⟩ := hz.real_turn
  have hscaled : scaledLoss L C W = y / 2 := by
    rw [scaledLoss,(htrace C hc).1,← mul_div_assoc]
    rfl
  have hloss : t^2 * scaledLoss L C W ≤ t^2 * y := by
    rw [hscaled]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
  have hre := weakened_im_le_R hv hc hd hW ht ht' hloss hs
  have he : (D * W).trace.im = -(D * Z).trace.re / 2 := by
    unfold D
    rw [sub_mul, sub_mul, trace_sub, trace_sub, Complex.sub_im, Complex.sub_re,
      (htrace X₀ h₀).2, (htrace X₁ h₁).2]
    unfold rp
    ring
  rw [he, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hre
  have hb : L * t * w * ‖(D * Z).trace‖ ≤ Real.sqrt 5 * R V L C D := by
    apply combine_parts (by positivity) (R_nonneg L hv hc hd)
    · unfold w
      linarith only [hre]
    · unfold w
      linarith only [him]
  have hcharge : charge L X₀ X₁ Z = 11/32 + y := by
    rw [charge, ← mid_trace]
    rfl
  rw [score, hcharge, ← trace_sub, ← sub_mul, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  change (L:ℝ) * ‖(D * Z).trace‖ * (11/32) ≤ Real.sqrt 5 * R V L C D * (11/32 + y)
  calc
    _ ≤ (L:ℝ) * ‖(D * Z).trace‖ * ((11/32 + y) * t * w) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = ((L:ℝ) * t * w * ‖(D * Z).trace‖) * (11/32 + y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

theorem kappa_le_R (L : ℕ) (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁) :
    kappa V L X₀ X₁ ≤ Real.sqrt 5 / (11/32) * R V L (mid X₀ X₁) (X₁-X₀) := by
  obtain ⟨Z,hz,he⟩ := kappa_attained L hv h₀ h₁
  exact he.symm.trans_le (score_le_R L hv h₀ h₁ hz)

theorem kappa_linear_scale (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hL : 1 ≤ L) (hM : L ≤ M) :
    kappa V M X₀ X₁ ≤ ((M:ℝ)/L) * kappa V L X₀ X₁ := by
  obtain ⟨Z,hz,he⟩ := kappa_attained M hv h₀ h₁
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hle : charge L X₀ X₁ Z ≤ charge M X₀ X₁ Z := by
    rw [charge, charge, ← mid_trace]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM)
      (hz.loss_nonneg (h₀.mid h₁))) _
  rw [← he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (score_le_kappa L hv h₀ h₁ hz)
    (div_nonneg (Nat.cast_nonneg M) hL'.le))
  rw [score, score, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hL'.ne']
  exact div_le_div_of_nonneg_left (by positivity) (charge_pos L h₀ h₁ hz) hle

theorem tAll_short_R (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hL : 1 ≤ L) (hM : L ≤ M) (hn : M / L ≤ 2) :
    tAll V M X₀ X₁ ≤ (63 * Real.sqrt 5 / (32 * (11/32))) * R V L (mid X₀ X₁) (X₁-X₀) := by
  have hm : M < 3 * L := (Nat.div_lt_iff_lt_mul hL).mp (show M / L < 3 from Nat.lt_succ_of_le hn)
  have hr : (M:ℝ) / L ≤ 3 := (div_le_iff₀ (Nat.cast_pos.mpr hL)).mpr
    (by exact_mod_cast hm.le)
  have hk := (kappa_linear_scale hv h₀ h₁ hL hM).trans
    (mul_le_mul hr (kappa_le_R L hv h₀ h₁) (kappa_nonneg L hv h₀ h₁) (by norm_num))
  linarith only [(le_min_iff.mp (tAll_upper hv (hL.trans hM) h₀ h₁)).2, hk]


end Phase
end

end Papers.quantum_learning_and_measurement
