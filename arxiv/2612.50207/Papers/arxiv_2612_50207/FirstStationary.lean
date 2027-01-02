/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DysonDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The first loss of stability on the positive scalar branch -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix Filter Set SphericalPath
open scoped Topology

/-- The Dyson stability matrix evaluated at the explicit scalar solution. -/
noncomputable def branchStability (g k x y w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let t := scalarSpectral g k x y w
  dysonStability g k t (scalarXi g x w/t) (scalarXi k y w/t)

private theorem posDef_of_positive_image {A : Matrix (Fin 2) (Fin 2) ℝ} {b : Fin 2 → ℝ}
    (hs : A 1 0 = A 0 1) (hoff : A 0 1 ≤ 0)
    (hb : ∀ i, 0 < b i) (hr : ∀ i, 0 < (A *ᵥ b) i) : A.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · apply IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hs]
  intro z hz
  have r₀ := hr 0
  have r₁ := hr 1
  simp [mulVec,dotProduct,Fin.sum_univ_two,hs] at r₀ r₁ ⊢
  have hn : 0 < b 1*(A 0 0*b 0+A 0 1*b 1)*(z 0)^2 +
      b 0*(A 0 1*b 0+A 1 1*b 1)*(z 1)^2 := by
    by_cases h : z 0 = 0
    · have hz₁ : z 1 ≠ 0 := fun h₁ ↦ hz (by ext i; fin_cases i <;> assumption)
      simpa [h] using mul_pos (mul_pos (hb 0) r₁) (sq_pos_of_ne_zero hz₁)
    · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (hb 1) r₀) (sq_pos_of_ne_zero h))
        (mul_nonneg (mul_pos (hb 0) r₁).le (sq_nonneg _))
  apply pos_of_mul_pos_right (a := b 0*b 1) _ (mul_pos (hb 0) (hb 1)).le
  linarith only [hn, mul_nonneg (neg_nonneg.mpr hoff) (sq_nonneg (b 1*z 0-b 0*z 1))]

/-- On the explicit scalar branch q′(w)<0 implies positive definite Dyson stability. -/
theorem branchStability_posDef_of_deriv_neg {g k x y w : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (hw : 0 < w) (hq : deriv (scalarSpectralSq g k x y) w < 0) :
    (branchStability g k x y w).PosDef := by
  let t := scalarSpectral g k x y
  let u := fun a ↦ scalarXi g x a / t a
  let v := fun a ↦ scalarXi k y a / t a
  let dt := deriv (scalarSpectralSq g k x y) w / (2*t w)
  have ht' : HasDerivAt t dt w := scalarSpectral_hasDerivAt hg hk hx hy hw
  obtain ⟨ht,hu,hv,_,hp⟩ := scalar_dyson_solution hg hk hx hy hw
  change 0 < t w at ht
  have hdt : dt < 0 := div_neg_of_neg_of_pos hq (by positivity)
  have hD : dysonDenom (t w) (u w) (v w) ≠ 0 := by
    intro he
    exact hw.ne' (by rw [← hp]; change u w*v w/dysonDenom (t w) (u w) (v w) = 0; simp [he])
  have trace {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) :
      ∃ d > 0, HasDerivAt (fun a ↦ scalarXi γ l a / t a) d w := by
    refine ⟨_,?_,(scalarXi_hasDerivAt hγ hl hw.le).fun_div ht' ht.ne'⟩
    apply div_pos _ (sq_pos_of_pos ht)
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg (scalarXi_spec hγ hl hw.le).1 hdt).trans
      (mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (scalar_root_spec hγ hl hw.le).1)) ht))
  obtain ⟨du,hdu,dx⟩ := trace hg hx
  obtain ⟨dv,hdv,dy⟩ := trace hk hy
  have he : ∀ᶠ a in 𝓝 w, BulkDysonEquations g k x y (t a) (u a) (v a) := by
    filter_upwards [lt_mem_nhds hw] with a ha
    exact (scalar_dyson_solution hg hk hx hy ha).2.2.2.1
  have hJ := bulkDyson_path_derivative ht' dx dy hu.ne' hv.ne' hD he
  change (dysonStability g k (t w) (u w) (v w)).PosDef
  apply posDef_of_positive_image (b := ![du,dv])
  · simp [dysonStability,dysonTraceMatrix_entries hD]
  · simp [dysonStability,dysonTraceMatrix_entries hD]
    exact mul_self_nonneg _
  · intro i
    fin_cases i <;> assumption
  · intro i
    rw [hJ]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (dysonZeta_pos hx hy _ _ _ i)) hdt

/-- If q is decreasing in derivative up to a positive stationary point, the endpoint is
the least positive parameter where J fails to be positive definite. -/
theorem first_loss_of_deriv_neg_before {g k x y e : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) (he : 0 < e) (hz : deriv (scalarSpectralSq g k x y) e = 0)
    (hbefore : ∀ w ∈ Ioo 0 e, deriv (scalarSpectralSq g k x y) w < 0) :
    IsLeast {w | 0 < w ∧ ¬(branchStability g k x y w).PosDef} e := by
  have hd : (branchStability g k x y e).det = 0 :=
    (scalar_stationary_stability hg hk hx hy he hz).2.2.2.1
  refine ⟨⟨he,fun h ↦ ?_⟩,?_⟩
  · exact (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp h.isUnit)) hd
  · intro w hw
    exact le_of_not_gt fun h ↦ hw.2
      (branchStability_posDef_of_deriv_neg hg hk hx hy hw.1 (hbefore w ⟨hw.1,h⟩))

/-- The positive scalar branch tends to 1 at infinity. Only the leading limit is
needed to establish existence of a first stationary point. -/
theorem scalarSpectralSq_tendsto_one (g k x y : ℝ) :
    Tendsto (scalarSpectralSq g k x y) atTop (𝓝 1) := by
  let Z := fun (γ l s : ℝ) ↦ ((1+γ+l)*s -
    Real.sqrt (((1+γ+l)^2-4*γ)*s^2+4*l*s))/2
  have scaled (γ l w : ℝ) (hw : 0 < w) : Z γ l w⁻¹ = z γ l w/w := by
    dsimp [Z,z]
    rw [show ((1+γ+l)^2-4*γ)*(w⁻¹)^2+4*l*w⁻¹ =
      ((1+γ+l)^2-4*γ+4*l*w)*(w⁻¹)^2 by field_simp,
      Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hw.le)]
    ring
  let f := fun s ↦ (1+Z g x s)*(1+Z k y s)/(1+s)
  have hf : ContinuousAt f 0 := by unfold f Z; fun_prop (disch := norm_num)
  have hlim := hf.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hzero : f 0 = 1 := by simp [f,Z]
  rw [hzero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with w hw
  change (1+Z g x w⁻¹)*(1+Z k y w⁻¹)/(1+w⁻¹) = _
  rw [scaled _ _ _ hw,scaled _ _ _ hw]
  unfold scalarSpectralSq
  have hh : 0 < 1+w⁻¹ := by positivity
  field_simp
  ring

private theorem exists_scalar_below_one {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) :
    ∃ w > 0, scalarSpectralSq g k x y w < 1 := by
  let w := 1+g/x+k/y
  have hw : 0 < w := by dsimp [w]; positivity
  have hb {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) (hle : γ/l < w) :
      0 < w+z γ l w ∧ w+z γ l w < w := by
    have hgt := (div_lt_iff₀ hl).mp hle
    have hz : z γ l w < 0 := by
      unfold z
      have h : (1+γ+l)^2 < (1+γ+l)^2-4*γ+4*l*w := by linarith only [hgt]
      linarith only [Real.lt_sqrt_of_sq_lt h]
    obtain ⟨hp,heq,_⟩ := scalarXi_spec hγ hl hw.le
    have hone := sub_pos.mpr (lt_min_iff.mp (scalar_root_spec hγ hl hw.le).2.1).1
    rw [heq] at hp
    exact ⟨(div_pos_iff_of_pos_right hone).mp hp,by linarith⟩
  have h₁ := hb hg hx (show g/x < w by dsimp [w]; linarith [div_pos hk hy])
  have h₂ := hb hk hy (show k/y < w by dsimp [w]; linarith [div_pos hg hx])
  refine ⟨w,hw,(div_lt_one (by positivity : 0 < w*(1+w))).mpr ?_⟩
  exact (mul_lt_mul_of_pos_right h₁.2 h₂.1).trans
    (mul_lt_mul_of_pos_left (by linarith only [h₂.2]) hw)

/-- A positive first stationary point exists for all positive aspect ratios and penalties.
It is also the least positive parameter at which the Dyson stability matrix is
not positive definite. The derivative is strictly negative at every earlier point. -/
theorem exists_first_stationary_stability {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hx : 0 < x) (hy : 0 < y) :
    ∃ e, IsLeast {w | 0 < w ∧ deriv (scalarSpectralSq g k x y) w = 0} e ∧
      (∀ w ∈ Ioo 0 e, deriv (scalarSpectralSq g k x y) w < 0) ∧
      IsLeast {w | 0 < w ∧ ¬(branchStability g k x y w).PosDef} e := by
  let q := scalarSpectralSq g k x y
  -- m extends w*q(w) smoothly across zero.
  let m := fun w ↦ (w+z g x w)*(w+z k y w)/(1+w)
  let N := fun w ↦ w*deriv m w-m w
  have hm {w : ℝ} (hw : 0 ≤ w) : ContDiffAt ℝ 1 m w := by
    have h₁ := (scalar_root_spec hg hx hw).1
    have h₂ := (scalar_root_spec hk hy hw).1
    unfold m z
    fun_prop (disch := positivity)
  have hN {w : ℝ} (hw : 0 ≤ w) : ContinuousAt N w :=
    (continuousAt_id.mul (((hm hw).derivWithin (m := 0) (by norm_num)).continuousAt)).sub
      (hm hw).continuousAt
  have hq (w : ℝ) (hw : 0 < w) : HasDerivAt q (N w/w^2) w := by
    have hh := ((hm hw.le).differentiableAt (by norm_num)).hasDerivAt.fun_div
      (hasDerivAt_id w) hw.ne'
    apply (hh.congr_of_eventuallyEq ?_).congr_deriv
    · simp [N,mul_comm]
    · filter_upwards with a
      dsimp [q,scalarSpectralSq,m]
      rw [div_div, mul_comm (1+a) a]
  have hzero : N 0 < 0 := by
    have hpos {γ l : ℝ} (hγ : 0 < γ) (hl : 0 < l) : 0 < z γ l 0 := by
      obtain ⟨hh,_,hz⟩ := scalarXi_spec hγ hl (le_refl 0)
      rw [← hz, sub_zero]
      positivity
    simpa [N,m] using mul_pos (hpos hg hx) (hpos hk hy)
  obtain ⟨a,ha,hlo⟩ := exists_scalar_below_one hg hk hx hy
  have hlim := scalarSpectralSq_tendsto_one g k x y
  obtain ⟨b,hab,hup⟩ := ((eventually_gt_atTop a).and (hlim.eventually_const_lt hlo)).exists
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope q hab
    (fun s hs ↦ (hq s (ha.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hq s (ha.trans hs.1)).differentiableAt.differentiableWithinAt)
  have hc₀ := ha.trans hc.1
  have hNc : 0 < N c := by
    have hd : 0 < deriv q c := hc' ▸ div_pos (sub_pos.mpr hup) (sub_pos.mpr hab)
    rw [(hq c hc₀).deriv] at hd
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hc₀)).mp hd
  have cont {v : ℝ} : ContinuousOn N (Icc 0 v) :=
    fun s hs ↦ (hN hs.1).continuousWithinAt
  let S := Icc 0 c ∩ N ⁻¹' {0}
  have compact : IsCompact S := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hc₀.le cont (show 0 ∈ Icc (N 0) (N c) from
    ⟨hzero.le,hNc.le⟩)
  obtain ⟨e,he⟩ := compact.exists_isLeast ⟨u,hu,hu'⟩
  obtain ⟨⟨he₀,hec⟩,(heN : N e = 0)⟩ := he.1
  have hepos : 0 < e := lt_of_le_of_ne he₀ (fun h ↦ hzero.ne (h ▸ heN))
  have hbefore (w) (hw : w ∈ Ioo 0 e) : deriv q w < 0 := by
    rw [(hq w hw.1).deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hw.1)
    by_contra! hnonneg
    obtain ⟨z',hz',hroot⟩ := intermediate_value_Icc hw.1.le cont
      (show 0 ∈ Icc (N 0) (N w) from ⟨hzero.le,hnonneg⟩)
    exact (not_lt_of_ge (he.2 (show z' ∈ S from
      ⟨⟨hz'.1,hz'.2.trans (hw.2.le.trans hec)⟩,hroot⟩))) (hz'.2.trans_lt hw.2)
  have hstat : deriv q e = 0 := by rw [(hq e hepos).deriv,heN,zero_div]
  refine ⟨e,⟨⟨hepos,hstat⟩,?_⟩,hbefore,
    first_loss_of_deriv_neg_before hg hk hx hy hepos hstat hbefore⟩
  exact fun w hw ↦ le_of_not_gt fun h ↦ (hbefore w ⟨hw.1,h⟩).ne hw.2

end Papers.arxiv_2612_50207.SphericalDesign
