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

public import Papers.quantum_learning_and_measurement.ResetBridgeLimitUnique
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! F43, D213. The tangent to the positive square root, including the boundary
of the two-variable limiting optimization. -/

open QuantumLearning.GatePair.Three Set
noncomputable section
namespace QuantumLearning.PaperAudit.Middle.Tangent

private lemma differentiable {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ phi x := by
  have h := ((hasDerivAt_id' x).const_add 2).add
    ((Real.hasDerivAt_sqrt hx.ne').const_mul 2)
  exact (h.sqrt (by dsimp; positivity)).differentiableAt

theorem derivative_decreases : StrictAntiOn (deriv phi) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hs := Real.sqrt_lt_sqrt hx.le hxy
  have hlt : phi x ≤ phi y := Real.sqrt_le_sqrt (by linarith)
  have hd : 0 < 2 * phi x := mul_pos two_pos (phi_pos hx.le)
  rw [derivative hx, derivative hy]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) hd
    (mul_le_mul_of_nonneg_left hlt two_pos.le)) ?_
  have hdiv := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hx) hs
  exact div_lt_div_of_pos_right (by linarith only [hdiv]) hd

theorem phi_concave : StrictConcaveOn ℝ (Ici 0) phi := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici _)
  · unfold phi
    fun_prop
  · rw [interior_Ici]
    exact derivative_decreases

theorem intercept_increases :
    StrictMonoOn (fun x => phi x - x * deriv phi x) (Ioi 0) := by
  intro x hx y hy hxy
  have ht := phi_concave.deriv_lt_slope (mem_Ici.mpr (le_of_lt hx)) (mem_Ici.mpr (le_of_lt hy))
    hxy (differentiable hy)
  rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr hxy)] at ht
  have hs := mul_lt_mul_of_pos_left (derivative_decreases hx hy hxy) hx
  dsimp
  linarith only [ht,hs]

theorem intercept_bracket :
    phi 1 - 1 * deriv phi 1 < 2 ∧ 2 < phi 3 - 3 * deriv phi 3 := by
  have hl := intercept_increases (show (1:ℝ) ∈ Ioi 0 by norm_num)
    optimum_pos optimum_range.1
  have hr := intercept_increases optimum_pos (show (3:ℝ) ∈ Ioi 0 by norm_num) optimum_range.2
  exact ⟨hl.trans_eq tangent_condition, tangent_condition.symm.trans_lt hr⟩

theorem slope_three : 1/4 < deriv phi 3 := by
  have hh : Real.sqrt 3 < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hx : phi 3 < 3 := (Real.sqrt_lt (by positivity) (by norm_num)).mpr (by linarith)
  have hc := one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)) hh
  rw [derivative (by norm_num : (0:ℝ) < 3),lt_div_iff₀ (mul_pos two_pos (phi_pos (by norm_num)))]
  linarith only [hx,hc]

theorem strict_tangent {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ optimum) :
    phi x < 2 + deriv phi optimum * x := by
  rcases lt_or_gt_of_ne hne with h|h
  · have ht := phi_concave.deriv_lt_slope hx optimum_pos.le h (differentiable optimum_pos)
    rw [slope_def_field,lt_div_iff₀ (sub_pos.mpr h)] at ht
    linarith only [ht,tangent_condition]
  · have ht := phi_concave.slope_lt_deriv optimum_pos.le hx h (differentiable optimum_pos)
    rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr h)] at ht
    linarith only [ht,tangent_condition]

theorem perspective {p t : ℝ} (hp : 0 ≤ p) (ht : t ≤ 1) :
    latePart p t = p * phi ((1-t)/p) := by
  rcases hp.eq_or_lt with hh|hp
  · subst p
    simp [latePart]
  have ht' := sub_nonneg.mpr ht
  have hr := Real.sqrt_pos.mpr hp
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hp.le (phi_pos (by positivity)).le)).mp
  rw [Real.sq_sqrt (by positivity),mul_pow,phi_squared (by positivity),
    Real.sqrt_div ht',add_sq,Real.sq_sqrt hp.le,Real.sq_sqrt ht']
  field_simp
  linarith only [congrArg (fun x => Real.sqrt (1-t) * x) (Real.sq_sqrt hp.le)]

theorem late_tangent {p t : ℝ} (hp : 0 ≤ p) (ht : t ≤ 1) :
    latePart p t ≤ 2*p + deriv phi optimum * (1-t) ∧
    (latePart p t = 2*p + deriv phi optimum * (1-t) ↔ 1-t = p * optimum) := by
  have hder : 0 < deriv phi optimum := by
    rw [derivative_at]
    linarith only [gradient_big]
  rw [perspective hp ht]
  rcases hp.eq_or_lt with h|hp
  · subst p
    simp only [zero_mul, mul_zero, zero_add]
    exact ⟨mul_nonneg hder.le (sub_nonneg.mpr ht),
      ⟨fun he => (mul_eq_zero.mp he.symm).resolve_left hder.ne',fun he => by rw [he,mul_zero]⟩⟩
  by_cases he : 1-t = p*optimum
  · have hd : (1-t)/p = optimum := by rw [he,mul_div_cancel_left₀ _ hp.ne']
    rw [hd]
    have hh : p * phi optimum = 2*p + deriv phi optimum * (1-t) := by
      rw [he]
      linarith only [congrArg (fun x => p*x) tangent_condition]
    exact ⟨hh.le,iff_of_true hh he⟩
  have hne : (1-t)/p ≠ optimum := by
    intro h
    exact he (((div_eq_iff hp.ne').mp h).trans (mul_comm _ _))
  have hs := mul_lt_mul_of_pos_left
    (strict_tangent (div_nonneg (sub_nonneg.mpr ht) hp.le) hne) hp
  have hh : p * phi ((1-t)/p) < 2*p + deriv phi optimum * (1-t) := by
    convert hs using 1
    field_simp
  exact ⟨hh.le,iff_of_false hh.ne he⟩

theorem optimizer {p t : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    limiting p t ≤ 2 + deriv phi optimum ∧
    (limiting p t = 2 + deriv phi optimum ↔ t = 0 ∧ p = 1 / optimum) := by
  obtain ⟨hl,he⟩ := late_tangent hp.1 ht.2
  have hd := derivative_decreases optimum_pos (show (3:ℝ) ∈ Ioi 0 by norm_num) optimum_range.2
  have hg : 1/4 < deriv phi optimum := slope_three.trans hd
  have hh := early_bound hp.2 ht.1
  have hm := mul_nonneg (sub_nonneg.mpr hg.le) ht.1
  unfold limiting
  refine ⟨by linarith only [hh,hl,hm],?_,?_⟩
  · intro heq
    have ht0 : t = 0 := ht.1.antisymm'
      (nonpos_of_mul_nonpos_right (by linarith only [hh,hl,heq]) (sub_pos.mpr hg))
    have hw := he.mp (by linarith only [hh,hl,heq,ht0,congrArg (fun x => deriv phi optimum*x) ht0])
    rw [ht0,sub_zero] at hw
    exact ⟨ht0,(eq_div_iff optimum_pos.ne').mpr hw.symm⟩
  · rintro ⟨rfl,hp'⟩
    rw [early_zero hp.2,he.mpr (by rw [hp',sub_zero,div_mul_cancel₀ _ optimum_pos.ne'])]
    ring

theorem weighted_square {p t : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    limiting p t ^ 2 ≤ 5 - 2*p + 2*Real.sqrt (p*(1-t)) := by
  let a := 1-p
  let u := 4*a+t
  let v := p+(Real.sqrt p + Real.sqrt (1-t))^2
  have hp0 := hp.1
  have ht0 := ht.1
  have ha : 0 ≤ a := sub_nonneg.mpr hp.2
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have he : earlyPart p t = Real.sqrt a * Real.sqrt u := by
    rw [← Real.sqrt_mul ha,earlyPart]
    congr 1
    unfold u a
    ring
  have hl : latePart p t = Real.sqrt p * Real.sqrt v := by
    rw [← Real.sqrt_mul hp0,latePart]
    congr 1
    unfold v
    ring
  have hid : limiting p t ^ 2 + (Real.sqrt a*Real.sqrt v - Real.sqrt p * Real.sqrt u)^2 =
      (a+p)*(u+v) := by
    rw [limiting,he,hl,add_sq,sub_sq,mul_pow,mul_pow,mul_pow,mul_pow,
      Real.sq_sqrt ha,Real.sq_sqrt hp0,Real.sq_sqrt hu,Real.sq_sqrt hv]
    ring
  have hs : (a+p)*(u+v) = 5 - 2*p + 2*Real.sqrt (p*(1-t)) := by
    unfold u v a
    rw [add_sq (Real.sqrt p),Real.sq_sqrt hp0,Real.sq_sqrt (sub_nonneg.mpr ht.2),
      Real.sqrt_mul hp0]
    ring
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (hid.trans hs)

theorem envelope_equality {p t : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    5 - 2*p + 2*Real.sqrt (p*(1-t)) ≤ 11/2 ∧
    (5 - 2*p + 2*Real.sqrt (p*(1-t)) = 11/2 ↔ p = 1/4 ∧ t = 0) := by
  have h := Real.sq_sqrt (mul_nonneg hp.1 (sub_nonneg.mpr ht.2))
  have hr := sq_nonneg (Real.sqrt (p*(1-t)) - 1/2)
  have ht' := mul_nonneg hp.1 ht.1
  refine ⟨by linarith only [h,hr,ht'],?_,?_⟩
  · intro he
    have hpt : p*t = 0 := by linarith only [h,hr,ht',he]
    have hy : Real.sqrt (p*(1-t)) = 1/2 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [h,hr,hpt,he]))
    have hx : p = 1/4 := by linarith only [he,hy]
    exact ⟨hx,(mul_eq_zero.mp hpt).resolve_left (by linarith only [hx])⟩
  · rintro ⟨rfl,rfl⟩
    norm_num [Real.sqrt_div]

theorem quarter_strict :
    Real.sqrt 5 < limiting (1/4) 0 ∧ limiting (1/4) 0 < Real.sqrt (11/2) := by
  have he : limiting (1/4) 0 = 3/2 + Real.sqrt (5/8) := by
    rw [limiting,early_zero (by norm_num),latePart]
    norm_num [Real.sqrt_div]
  have hs : 79/100 < Real.sqrt (5/8) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have ht : Real.sqrt (5/8) < 4/5 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hu : Real.sqrt 5 < 229/100 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hv : 23/10 < Real.sqrt (11/2) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  constructor <;> linarith only [he,hs,ht,hu,hv]


end QuantumLearning.PaperAudit.Middle.Tangent
end

end Papers.quantum_learning_and_measurement
