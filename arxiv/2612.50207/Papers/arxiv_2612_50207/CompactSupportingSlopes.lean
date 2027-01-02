/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-! # Uniform approximation of supporting slopes by partial derivatives -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set
open scoped Topology ContDiff

local notation "E" => ℝ × ℝ
local notation "U" => Set.prod (Ioi (0 : ℝ)) (Ioi (0 : ℝ))

/-- The first-order remainder along a fixed unit vector is uniform on a compact set. -/
private theorem uniform_directional_remainder {K J : Set E} (hK : IsCompact K)
    (hKJ : K ⊆ interior J) {f : E → ℝ} (hf : ∀ z ∈ K, ContDiffAt ℝ 1 f z)
    (v : E) (hv : ‖v‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ K, z + t • v ∈ J ∧
      |f (z + t • v) - f z - t * fderiv ℝ f z v| ≤ η * |t| := by
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  let D := fderiv ℝ f
  have hshift : Tendsto (fun p : ℝ × E ↦ p.2 + p.1 • v) (𝓝 (0,z)) (𝓝 z) := by
    have h : Continuous (fun p : ℝ × E ↦ p.2 + p.1 • v) := by fun_prop
    simpa using h.continuousAt (x := (0,z)) |>.tendsto
  have hsnd : Tendsto (Prod.snd : ℝ × E → E) (𝓝 (0,z)) (𝓝 z) := continuous_snd.continuousAt
  have hpair := hshift.prodMk_nhds hsnd
  have hs := ((hf z hz).hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.bound (half_pos hη)
  have hD : ContinuousAt (fun y ↦ D y v) z :=
    (((hf z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  have huv := (Metric.tendsto_nhds.mp (hD.tendsto.comp hsnd) (η/2) (half_pos hη))
  have hJ : J ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp (hKJ hz)
  filter_upwards [hshift hJ,hpair hs,huv] with p hp h₁ h₂
  refine ⟨hp,?_⟩
  change ‖f (p.2 + p.1 • v) - f p.2 - D z (p.2 + p.1 • v - p.2)‖ ≤
    η / 2 * ‖p.2 + p.1 • v - p.2‖ at h₁
  rw [add_sub_cancel_left, map_smul, norm_smul, hv, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, smul_eq_mul] at h₁
  change dist (D p.2 v) (D z v) < η/2 at h₂
  rw [Real.dist_eq] at h₂
  have h₃ : |p.1 * (D p.2 v - D z v)| ≤ |p.1| * (η/2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₂.le (abs_nonneg _)
  change |f (p.2 + p.1 • v) - f p.2 - p.1 * D p.2 v| ≤ η * |p.1|
  rw [abs_le] at h₁ h₃ ⊢
  constructor <;> nlinarith only [h₁.1,h₁.2,h₃.1,h₃.2]

private theorem slope_error {f₀ fplus fminus F₀ Fplus Fminus a d h ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε)
    (c₀ : |F₀ - f₀| < ε*h/8) (cplus : |Fplus - fplus| < ε*h/8) (cminus : |Fminus - fminus| < ε*h/8)
    (rplus : |fplus - f₀ - h*d| ≤ ε/2 * |h|)
    (rminus : |fminus - f₀ - (-h)*d| ≤ ε/2 * |(-h)|)
    (splus : F₀ + a*h ≤ Fplus) (sminus : F₀ + a*(-h) ≤ Fminus) : |a-d| < ε := by
  rw [abs_lt] at c₀ cplus cminus ⊢
  rw [abs_le,abs_of_pos hh] at rplus
  rw [abs_le,abs_neg,abs_of_pos hh] at rminus
  have hpos := mul_pos hε hh
  constructor <;> apply lt_of_mul_lt_mul_right (a := h) (by
    nlinarith only [c₀.1,c₀.2,cplus.1,cplus.2,cminus.1,cminus.2,rplus.1,rplus.2,rminus.1,rminus.2,splus,sminus,hpos]) hh.le

/-- Uniform approximation of a continuously differentiable function on a compact neighborhood
forces every affine supporting slope on the original compact set close to its partial derivative. -/
theorem compact_supporting_slopes_estimate {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {f : E → ℝ} (hf : ∀ z ∈ U, ContDiffAt ℝ 1 f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Set E, IsCompact J ∧ J ⊆ U ∧ K ⊆ J ∧ ∃ δ > 0, ∀ F : E → ℝ,
      (∀ z ∈ J, |F z - f z| < δ) → ∀ z ∈ K, ∀ a b : ℝ,
      (∀ y ∈ U, F z + a*(y.1-z.1) + b*(y.2-z.2) ≤ F y) →
      |a - deriv (fun x ↦ f (x,z.2)) z.1| < ε ∧
      |b - deriv (fun y ↦ f (z.1,y)) z.2| < ε := by
  obtain ⟨J,hJ,hKJ,hJU⟩ := exists_compact_between hK (isOpen_Ioi.prod isOpen_Ioi) hKU
  have hsub := hKJ.trans interior_subset
  refine ⟨J,hJ,hJU,hsub,?_⟩
  have hfc := fun z hz ↦ hf z (hKU hz)
  let ex : E := (1,0)
  let ey : E := (0,1)
  have hx := uniform_directional_remainder hK hKJ hfc ex
    (by simp [ex, Prod.norm_def]) (half_pos hε)
  have hy := uniform_directional_remainder hK hKJ hfc ey
    (by simp [ey, Prod.norm_def]) (half_pos hε)
  have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hpositive : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,⟨hxp,hyp⟩,hxm,hym⟩ := (hpositive.and
    (((hx.and hy).and (hn.eventually (hx.and hy))).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε*h/8,by positivity,?_⟩
  intro F hc z hz a b hs
  have dx : deriv (fun x ↦ f (x,z.2)) z.1 = fderiv ℝ f z ex := by
    have h : HasDerivAt (fun x : ℝ ↦ (x,z.2)) (1,0) z.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact ((hf z (hKU hz)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.1 h |>.deriv
  have dy : deriv (fun y ↦ f (z.1,y)) z.2 = fderiv ℝ f z ey := by
    have h : HasDerivAt (fun y : ℝ ↦ (z.1,y)) (0,1) z.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((hf z (hKU hz)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.2 h |>.deriv
  rw [dx,dy]
  have sx (t : ℝ) (ht : z+t • ex ∈ J) : F z + a*t ≤ F (z+t • ex) := by
    simpa [ex] using hs _ (hJU ht)
  have sy (t : ℝ) (ht : z+t • ey ∈ J) : F z + b*t ≤ F (z+t • ey) := by
    simpa [ey] using hs _ (hJU ht)
  obtain ⟨xp,rxp⟩ := hxp z hz
  obtain ⟨xm,rxm⟩ := hxm z hz
  obtain ⟨yp,ryp⟩ := hyp z hz
  obtain ⟨ym,rym⟩ := hym z hz
  exact ⟨slope_error hh hε (hc _ (hsub hz)) (hc _ xp) (hc _ xm) rxp rxm (sx h xp) (sx (-h) xm),
    slope_error hh hε (hc _ (hsub hz)) (hc _ yp) (hc _ ym) ryp rym (sy h yp) (sy (-h) ym)⟩

end Papers.arxiv_2612_50207
