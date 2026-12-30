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

public import Papers.quantum_learning_and_measurement.PhaseWeaken

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Interpolation of the cubic program

Quadratic scaling gives exact inequalities across lengths. The same
construction works when the process or the direction changes.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase

lemma weight_nonneg {y : ℝ} (hy : y ≤ 1 / 2) : 0 ≤ (1-y/3)^3 :=
  pow_nonneg (by linarith) _

lemma weight_antitone {x y : ℝ} (h : x ≤ y) (hy : y ≤ 1 / 2) :
    (1-y/3)^3 ≤ (1-x/3)^3 :=
  pow_le_pow_left₀ (by linarith) (by linarith) _

lemma weight_le_one {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) : (1-y/3)^3 ≤ 1 :=
  pow_le_one₀ (by linarith) (by linarith)

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
variable {X Y X₀ X₁ D E Q Z : Mat n} {j L : ℕ} {t τ η y : ℝ}

omit [DecidableEq n] in
lemma blend_loss (X₀ X₁ Z : Mat n) (t : ℝ) :
    1 - rp (blend X₀ X₁ t) Z =
      (1-t) * (1 - rp X₀ Z) + t * (1 - rp X₁ Z) := by
  rw [rp_comm, blend, rp_add, rp_smul, rp_smul, rp_comm Z X₀, rp_comm Z X₁]
  ring

omit [DecidableEq n] in
lemma mid_loss (X₀ X₁ Z : Mat n) :
    1 - rp (mid X₀ X₁) Z = ((1 - rp X₀ Z) + (1 - rp X₁ Z)) / 2 := by
  rw [rp_comm, mid, rp_smul, rp_add, rp_comm Z X₀, rp_comm Z X₁]
  ring

lemma cross.segment_loss (hz : cross V Z) (h₀ : proc V X₀) (h₁ : proc V X₁) (t : ℝ) :
    2 * min t (1-t) * (1 - rp (mid X₀ X₁) Z) ≤ 1 - rp (blend X₀ X₁ t) Z := by
  rw [blend_loss, mid_loss]
  linarith only [mul_le_mul_of_nonneg_right (min_le_right t (1-t)) (hz.loss_nonneg h₀),
    mul_le_mul_of_nonneg_right (min_le_left t (1-t)) (hz.loss_nonneg h₁)]

variable [Nonempty n]

lemma weakened_im_le_R (hv : traceless V) (hx : proc V X) (hd : D.IsHermitian)
    (hz : cross V Z) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : t ^ 2 * scaledLoss L X Z ≤ y) (hy : y ≤ 1 / 2) :
    L * (1-y/3)^3 * (t * |(D * Z).trace.im|) ≤ R V L X D := by
  obtain ⟨W,hw,hloss,him⟩ := hz.weaken ht ht'
  have hh : scaledLoss L X W ≤ y := by
    rw [scaledLoss, hloss X hx, mul_left_comm]
    exact h
  have hb := abs_im_le_R hv hx hd hw (hh.trans hy)
  rw [him D hd, abs_mul, abs_of_nonneg ht] at hb
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_antitone hh hy) (Nat.cast_nonneg _))
    (by positivity)) hb

/-- A relative lower bound on loss transfers the score to a longer block. -/
theorem R_transfer (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hd : D.IsHermitian) (hj : 1 ≤ j) (hL : j ≤ L) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hloss : ∀ Z, cross V Z → τ * (1 - rp Y Z) ≤ 1 - rp X Z) :
    R V j X D ≤ Real.sqrt (j/(τ * L)) * R V L Y D := by
  obtain ⟨Z,hz,hs,he⟩ := R_attained j hv hx D
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hL' : (j:ℝ) ≤ L := Nat.cast_le.mpr hL
  have hLpos := lt_of_lt_of_le hj' hL'
  let u := Real.sqrt (τ * j / L)
  let v := Real.sqrt (j / (τ * L))
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu' : u ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hLpos).mpr
    ((mul_le_of_le_one_left hj'.le hτ').trans hL'))
  have hv' : 0 ≤ v := Real.sqrt_nonneg _
  have hprod : v * u * L = j := by
    unfold u v
    rw [← Real.sqrt_mul (by positivity),
      show (j:ℝ) / (τ * L) * (τ * j / L) = ((j:ℝ)/L)^2 by field_simp,
      Real.sqrt_sq (by positivity), div_mul_cancel₀ _ hLpos.ne']
  have hh : u^2 * scaledLoss L Y Z ≤ scaledLoss j X Z := by
    unfold u scaledLoss
    rw [Real.sq_sqrt (by positivity), ← mul_assoc, div_mul_cancel₀ _ hLpos.ne',
      mul_comm τ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hloss Z hz) hj'.le
  have hb := weakened_im_le_R hv hy hd hz hu hu' hh hs
  rw [← he, rScore]
  refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hj'.le
    (weight_nonneg hs))) (le_trans ?_ (mul_le_mul_of_nonneg_left hb hv'))
  apply le_of_eq
  calc
    _ = (v * u * L) * (1 - scaledLoss j X Z / 3)^3 * |(D * Z).trace.im| := by rw [hprod]
    _ = v * _ := by ring

/-- An arbitrary change of direction costs at most j times its support norm. -/
theorem R_change_direction (j : ℕ) (hv : traceless V) (hx : proc V X)
    (hsplit : D = E + Q) :
    R V j X Q ≤ R V j X D + j * support V E := by
  obtain ⟨Z,hz,hs,he⟩ := R_attained j hv hx Q
  have him : (Q * Z).trace.im ≤ (D * Z).trace.im + support V E := by
    rw [hsplit, add_mul, trace_add, Complex.add_im]
    linarith only [(neg_le_abs (E * Z).trace.im).trans
      ((Complex.abs_im_le_norm _).trans (hz.norm_le_support hv E))]
  have hw := weight_nonneg hs
  have hw' := weight_le_one (hz.scaledLoss_nonneg j hx) hs
  have hle := mul_le_mul_of_nonneg_left him (mul_nonneg (Nat.cast_nonneg j) hw)
  rw [mul_add] at hle
  rw [← he]
  exact hle.trans (add_le_add (rScore_le_R hv hx D hz hs)
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hw')
      (support_nonneg hv E)))

/-- Transfer along the segment between the two candidates, including the residual E. -/
theorem R_scaled_transfer (hv : traceless V) (h₀ : proc V X₀) (h₁ : proc V X₁)
    (hsplit : X₁ - X₀ = E + Q) (hj : 1 ≤ j) (hL : j ≤ L) (ht : 0 < t) (ht' : t < 1) :
    R V j (blend X₀ X₁ t) Q ≤
      Real.sqrt (j / (2 * min t (1-t) * L)) * R V L (mid X₀ X₁) (X₁ - X₀) + j * support V E := by
  have hx := h₀.blend h₁ ht.le ht'.le
  have ht0 : 0 < 2 * min t (1-t) := mul_pos (by norm_num) (lt_min ht (sub_pos.mpr ht'))
  have ht1 : 2 * min t (1-t) ≤ 1 := by
    linarith only [min_le_left t (1-t), min_le_right t (1-t)]
  exact (R_change_direction j hv hx hsplit).trans (add_le_add_left
    (R_transfer hv hx (h₀.mid h₁) (h₁.1.isHermitian.sub h₀.1.isHermitian) hj hL ht0 ht1
      (fun _ hz => hz.segment_loss h₀ h₁ t)) _)

/-- The exact square-root lower and linear upper bounds at a common process. -/
theorem R_interpolation (hv : traceless V) (hx : proc V X) (hd : D.IsHermitian)
    (hj : 1 ≤ j) (hL : j ≤ L) :
    Real.sqrt ((L:ℝ)/j) * R V j X D ≤ R V L X D ∧
    R V L X D ≤ ((L:ℝ)/j) * R V j X D := by
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hL' : (j:ℝ) ≤ L := Nat.cast_le.mpr hL
  have hLpos := lt_of_lt_of_le hj' hL'
  constructor
  · have h := R_transfer hv hx hx hd hj hL (τ := 1) zero_lt_one le_rfl (by simp)
    rw [one_mul] at h
    apply (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg ((L:ℝ)/j))).trans_eq
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hj'.ne',
      div_self hLpos.ne', Real.sqrt_one, one_mul]
  · obtain ⟨Z,hz,hs,he⟩ := R_attained L hv hx D
    have hh : scaledLoss j X Z ≤ scaledLoss L X Z :=
      mul_le_mul_of_nonneg_right hL' (hz.loss_nonneg hx)
    have hb := weakened_im_le_R hv hx hd hz (t := 1) zero_le_one le_rfl
      (by simpa only [one_pow, one_mul] using hh : (1:ℝ)^2 * scaledLoss j X Z ≤ scaledLoss L X Z) hs
    rw [one_mul] at hb
    rw [← he,rScore]
    refine le_trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg hLpos.le (weight_nonneg hs))) (le_trans ?_
        (mul_le_mul_of_nonneg_left hb (div_nonneg hLpos.le hj'.le)))
    apply le_of_eq
    field_simp

theorem R_div_sqrt_mono (hv : traceless V) (hx : proc V X) (hd : D.IsHermitian)
    (hj : 1 ≤ j) (hL : j ≤ L) :
    R V j X D / Real.sqrt j ≤ R V L X D / Real.sqrt L := by
  have h := (R_interpolation hv hx hd hj hL).1
  rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_eq_mul_div, div_le_iff₀
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj)),mul_comm] at h
  exact (div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hj.trans hL)))).mpr h

theorem R_div_length_anti (hv : traceless V) (hx : proc V X) (hd : D.IsHermitian)
    (hj : 1 ≤ j) (hL : j ≤ L) :
    R V L X D / L ≤ R V j X D / j := by
  have h := (R_interpolation hv hx hd hj hL).2
  rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hj),mul_comm (L:ℝ)] at h
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr (hj.trans hL)) (Nat.cast_pos.mpr hj)).mpr h

/-- Mixing both candidates with the same deterministic process cannot increase R.
The stronger square-root contraction holds even at zero weight. -/
theorem R_mixture (j : ℕ) (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hd : D.IsHermitian) (hη : 0 ≤ η) (hη' : η ≤ 1) :
    R V j (blend Y X η) (η • D) ≤ Real.sqrt η * R V j X D := by
  obtain ⟨Z,hz,hs,he⟩ := R_attained j hv (hy.blend hx hη hη') (η • D)
  have h : Real.sqrt η ^ 2 * scaledLoss j X Z ≤ scaledLoss j (blend Y X η) Z := by
    rw [Real.sq_sqrt hη, scaledLoss, scaledLoss, blend_loss, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hη') (hz.loss_nonneg hy))) (Nat.cast_nonneg _)
  have hb := weakened_im_le_R hv hx hd hz (Real.sqrt_nonneg η) (Real.sqrt_le_one.mpr hη') h hs
  rw [← he, rScore, Matrix.smul_mul, trace_smul, Complex.smul_im, smul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg η))
  have hm := mul_le_mul_of_nonneg_left (le_abs_self (D * Z).trace.im)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (weight_nonneg hs)) hη)
  apply le_trans (le_of_eq (mul_assoc _ _ _).symm) (hm.trans_eq _)
  linear_combination -((j:ℝ) * (1 - scaledLoss j (blend Y X η) Z / 3)^3 * |(D * Z).trace.im|) *
    (Real.sq_sqrt hη)


end Phase
end

end Papers.quantum_learning_and_measurement
