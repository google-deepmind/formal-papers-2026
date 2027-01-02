/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SphericalPathSeparation
import Mathlib.Tactic

/-! # The determinant of the limiting signal Schur complement

On the spherical path, the matrix in equation (performance-Schur) has a strictly
negative determinant between the signal and the bulk edge. All limits of empirical
matrices are separate probabilistic inputs.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalPath
open Matrix Set

/-- The two scalar trace parameters in the limiting Schur matrix, in X,Y order. -/
noncomputable def schurScales (t w : ℝ) : ℝ × ℝ :=
  let scale (g l : ℝ) := (w + z g l w) / (1 - z g l w) / spectralValue t w
  (scale (1/5) (penalty t).1, scale (3/5) (penalty t).2)

/-- The deterministic signal Schur complement in Appendix A for the spherical example. -/
noncomputable def limitingSchur (t w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let (u,v) := schurScales t w
  let b := -(4/5)*w/(u*v)
  !![(1/5)/u,b; b,(3/5)/v]

private theorem scalar_positive {g l w : ℝ} (hg : 0 < g) (hl : 0 < l) (hw : 0 < w) :
    0 < w + z g l w ∧ 0 < 1 - z g l w := by
  let a := 1+g+l
  let d := a^2-4*g+4*l*w
  have hd : d < (a+2*w)^2 := by
    dsimp [a,d]
    nlinarith [mul_pos hg hw, sq_nonneg w]
  have hup : Real.sqrt d < a+2*w :=
    (Real.sqrt_lt' (show 0 < a+2*w by dsimp [a]; positivity)).mpr hd
  have hlo : a-2 < Real.sqrt d := Real.lt_sqrt_of_sq_lt (by
    dsimp [a,d]
    nlinarith [mul_pos hl hw])
  change 0 < w+(a-Real.sqrt d)/2 ∧ 0 < 1-(a-Real.sqrt d)/2
  constructor <;> linarith

private theorem scales_identity {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    0 < (schurScales t w).1 ∧ 0 < (schurScales t w).2 ∧
    0 < criticalAt t w ∧ criticalAt t w =
      (3/25) * ((schurScales t w).1 * (schurScales t w).2) / w^2 := by
  let x := z (1/5) (penalty t).1 w
  let y := z (3/5) (penalty t).2 w
  have hx : 0 < w+x ∧ 0 < 1-x := scalar_positive (by norm_num) (by change 0 < t/5; positivity) hw
  have hy : 0 < w+y ∧ 0 < 1-y := scalar_positive (by norm_num) (by change 0 < 3*t/5; positivity) hw
  let s := spectralValue t w
  have hq : 0 < (w+x)*(w+y)/(w*(1+w)) := div_pos (mul_pos hx.1 hy.1) (by positivity)
  have hs : 0 < s := Real.sqrt_pos.mpr hq
  have hs₂ : s^2 = (w+x)*(w+y)/(w*(1+w)) := Real.sq_sqrt hq.le
  let u := (w+x)/(1-x)/s
  let v := (w+y)/(1-y)/s
  have hu : 0 < u := div_pos (div_pos hx.1 hx.2) hs
  have hv : 0 < v := div_pos (div_pos hy.1 hy.2) hs
  change 0 < u ∧ 0 < v ∧ 0 < (3/25)*(1+w)/(w*(1-x)*(1-y)) ∧
    (3/25)*(1+w)/(w*(1-x)*(1-y)) = (3/25)*(u*v)/w^2
  refine ⟨hu,hv,div_pos (by positivity) (mul_pos (mul_pos hw hx.2) hy.2),?_⟩
  have he := (eq_div_iff (show w*(1+w) ≠ 0 by positivity)).mp hs₂
  dsimp only [u,v]
  field_simp [hw.ne', hx.2.ne', hy.2.ne', hs.ne']
  linarith only [he]

/-- Equation (performance-Schur-det), with the paper's scalar critical signal. -/
theorem limitingSchur_det {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    (limitingSchur t w).det = (3/25) / ((schurScales t w).1*(schurScales t w).2) *
      (1-(4/5)^2 / criticalAt t w) := by
  obtain ⟨hu,hv,_,hr⟩ := scales_identity ht hw
  rw [hr]
  simp [limitingSchur, Matrix.det_fin_two]
  field_simp [hu.ne',hv.ne',hw.ne']
  ring

/-- Every spectral threshold strictly between the limiting edge and signal has
a branch parameter at which the specified limiting Schur matrix has negative determinant. -/
theorem PhysicalBranch.exists_negative_schur {edge signal : ℝ → ℝ} (h : PhysicalBranch edge signal)
    {t a : ℝ} (ht : t ∈ Icc (1/10 : ℝ) 3)
    (ha : a ∈ Ioo (spectralValue t (edge t)) (spectralValue t (signal t))) :
    ∃ w ∈ Ioo (signal t) (edge t), spectralValue t w = a ∧ (limitingSchur t w).det < 0 := by
  have he := h.edge_pos t ht
  have hw := witness_regular.2 t ht
  have hwe := witness_lt_edge ht he (h.edge_singular t ht)
  have hcrit := criticalAt_strictAnti ht
  have hcritEdge := (hcrit hw he hwe).trans (path_witness_condition ht).2
  obtain ⟨hs,hsEq⟩ := h.signal_eq t ht hcritEdge
  have hse := (informative_of_edge ht he (h.edge_singular t ht) (h.spectral_order t ht)
    (h.signal_eq t ht)).1.trans hwe
  have hc : ContinuousOn (spectralValue t) (Icc (signal t) (edge t)) := by
    unfold spectralValue z
    apply Real.continuous_sqrt.comp_continuousOn
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro w hmem
    have hw₀ := hs.trans_le hmem.1
    positivity
  obtain ⟨w,hw',hval⟩ := intermediate_value_Icc' hse.le hc ⟨ha.1.le,ha.2.le⟩
  have hsw : signal t < w := lt_of_le_of_ne hw'.1 (fun heq ↦ ha.2.ne (heq ▸ hval.symm))
  have hwet : w < edge t := lt_of_le_of_ne hw'.2 (fun heq ↦ ha.1.ne (heq ▸ hval))
  have hw₀ := hs.trans hsw
  have ht₀ : 0 < t := by linarith [ht.1]
  have hrc := hcrit hs hw₀ hsw
  rw [hsEq] at hrc
  obtain ⟨hu,hv,hr,_⟩ := scales_identity ht₀ hw₀
  refine ⟨w,⟨hsw,hwet⟩,hval,?_⟩
  rw [limitingSchur_det ht₀ hw₀]
  exact mul_neg_of_pos_of_neg (div_pos (by norm_num) (mul_pos hu hv))
    (sub_neg.mpr ((one_lt_div hr).mpr hrc))

end Papers.arxiv_2612_50207.SphericalPath
