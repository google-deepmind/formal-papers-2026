/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.UniqueStationary
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Analytic dependence of the positive stationary point on the ridge penalties -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Set Filter
open scoped Topology ContDiff

/-- The least positive stationary point of the squared spectral parameter. We use
this definition on the open positive penalty quadrant, where the point is unique. -/
noncomputable def stationaryPoint (g k : ℝ) (p : ℝ × ℝ) : ℝ :=
  sInf {w | 0 < w ∧ deriv (scalarSpectralSq g k p.1 p.2) w = 0}

theorem stationaryPoint_spec {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    0 < stationaryPoint g k p ∧
      deriv (scalarSpectralSq g k p.1 p.2) (stationaryPoint g k p) = 0 := by
  obtain ⟨e, he, _, _⟩ := exists_stationary_deriv_sign hg hk hx hy
  have h : stationaryPoint g k p = e := he.csInf_eq
  rw [h]
  exact he.1

/-- Joint analyticity of q in the penalty pair and the positive scalar coordinate. -/
theorem scalarSpectralSq_joint_analyticAt {g k : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w) :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ ↦ scalarSpectralSq g k z.1.1 z.1.2 z.2) (p, w) := by
  have hdx := (scalar_root_spec hg hx hw.le).1
  have hdy := (scalar_root_spec hk hy hw.le).1
  apply ContDiffAt.analyticAt
  unfold scalarSpectralSq SphericalPath.z
  dsimp only
  fun_prop (disch := first | exact hdx.ne' | exact hdy.ne' | positivity)

/-- Differentiating q in the scalar coordinate preserves joint analyticity. -/
theorem scalarSpectralSq_deriv_joint_analyticAt {g k : ℝ} {p : ℝ × ℝ} {w : ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hw : 0 < w) :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ ↦ deriv (scalarSpectralSq g k z.1.1 z.1.2) z.2)
      (p, w) := by
  let f (z : (ℝ × ℝ) × ℝ) := scalarSpectralSq g k z.1.1 z.1.2
  let Q (z : (ℝ × ℝ) × ℝ) := scalarSpectralSq g k z.1.1 z.1.2 z.2
  let π (z : ((ℝ × ℝ) × ℝ) × ℝ) := (z.1.1, z.2)
  have hQ : ContDiffAt ℝ ω Q (p, w) :=
    (scalarSpectralSq_joint_analyticAt hg hk hx hy hw).contDiffAt
  have hπ : ContDiffAt ℝ ω π ((p, w), w) := by dsimp [π]; fun_prop
  have h : ContDiffAt ℝ ω (Function.uncurry f) ((p, w), w) :=
    ContDiffAt.comp (f := π) (g := Q) ((p, w), w) hQ hπ
  have hd : ContDiffAt ℝ ω (fun z : (ℝ × ℝ) × ℝ ↦ fderiv ℝ (f z) z.2) (p, w) :=
    h.fderiv contDiffAt_snd (by simp)
  exact (hd.clm_apply (show ContDiffAt ℝ ω (fun _ : (ℝ × ℝ) × ℝ ↦ (1 : ℝ)) (p, w)
    from contDiffAt_const)).analyticAt

/-- At fixed positive aspect ratios the unique positive stationary point wₑ is
jointly real analytic in the two positive ridge penalties. -/
theorem stationaryPoint_analyticOnNhd {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    AnalyticOnNhd ℝ (stationaryPoint g k) (Ioi 0 ×ˢ Ioi 0) := by
  intro p hp
  obtain ⟨hx, hy⟩ := hp
  let e := stationaryPoint g k p
  let H (z : (ℝ × ℝ) × ℝ) := deriv (scalarSpectralSq g k z.1.1 z.1.2) z.2
  obtain ⟨he, hstat⟩ := stationaryPoint_spec hg hk hx hy
  have hf : ContDiffAt ℝ ω H (p, e) :=
    (scalarSpectralSq_deriv_joint_analyticAt hg hk hx hy he).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let d := deriv (deriv (scalarSpectralSq g k p.1 p.2)) e
  have hc : 0 < d := scalarSpectralSq_curvature_pos hg hk hx hy he hstat
  have hslice : HasFDerivAt (fun a ↦ H (p, a))
      (fderiv ℝ H (p, e) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) e :=
    (hf.differentiableAt hn).hasFDerivAt.comp e (hasFDerivAt_prodMk_right (𝕜 := ℝ) p e)
  have hd : HasDerivAt (fun a ↦ H (p, a)) d e :=
    (differentiableAt_of_deriv_ne_zero hc.ne').hasDerivAt
  have hinv : (fderiv ℝ H (p, e) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨_, (hslice.unique (hd.hasFDerivAt_equiv hc.ne')).symm⟩
  let ψ := hf.implicitFunction hn hinv
  have hψ : AnalyticAt ℝ ψ p := (hf.contDiffAt_implicitFunction hn hinv).analyticAt
  have hψe : ψ p = e := hf.implicitFunction_apply_self hn hinv
  have hψpos : ∀ᶠ l in 𝓝 p, 0 < ψ l :=
    hψ.continuousAt.eventually (lt_mem_nhds (hψe.symm ▸ he : 0 < ψ p))
  have hpos : Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) ∈ 𝓝 p := (isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hx, hy⟩
  apply hψ.congr
  filter_upwards [hpos, hψpos, hf.eventually_apply_implicitFunction hn hinv] with l hl hψl hlroot
  exact (existsUnique_positive_stationary hg hk hl.1 hl.2).unique
    ⟨hψl, hlroot.trans hstat⟩ (stationaryPoint_spec hg hk hl.1 hl.2)

end Papers.arxiv_2612_50207.SphericalDesign
