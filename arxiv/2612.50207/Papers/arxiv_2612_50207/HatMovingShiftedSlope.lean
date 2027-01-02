/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.HatMovingCriticalPoint
public import Papers.arxiv_2612_50207.HatMovingKernels
public import Papers.arxiv_2612_50207.HatLimitCrossing
import Mathlib.Tactic

/-! # The slope of the finite shifted edge at varying levels -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Set MeasureTheory
open scoped Topology

/-- The limiting slope evaluated at the spectral level and the selected critical point. -/
noncomputable def hatShiftedSlope (μ : Measure ℝ) (x t u : ℝ) : ℝ :=
  x + ∫ s, (1+s/t^2)/(1+u*(t-s/t))^2 ∂μ

/-- The smallest denominator on the support and its largest numerator give a finite
upper bound. A positive ridge penalty gives a positive lower bound for the slope. -/
theorem hatShiftedSlope_bounds (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) {H t u : ℝ}
    (hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H) (ht : 0 < t) (hH : t^2 < H)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) :
    x ≤ hatShiftedSlope μ x t u ∧
      hatShiftedSlope μ x t u ≤ x + μ.real univ * ((1+H/t^2)/(1+u*(t-H/t))^2) := by
  let F (s : ℝ) := (1+s/t^2)/(1+u*(t-s/t))^2
  have hd := hatDen_pos ht hH hu (le_refl H)
  have hden {s : ℝ} (h : s ≤ H) : 1+u*(t-H/t) ≤ 1+u*(t-s/t) :=
    add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (div_le_div_of_nonneg_right h ht.le) t) hu.1.le) 1
  have hi : Integrable F μ := by
    have hc : ContinuousOn F (Icc 0 H) := by
      intro s h
      apply ContinuousAt.continuousWithinAt
      unfold F
      fun_prop (disch := first | exact ht.ne' | exact pow_ne_zero 2 ht.ne' | exact pow_ne_zero 2 (hd.trans_le (hden h.2)).ne')
    simpa only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] using
      hc.integrableOn_compact (μ := μ) isCompact_Icc
  have hlow : 0 ≤ᵐ[μ] F := hs.mono fun s h ↦ div_nonneg
    (add_nonneg zero_le_one (div_nonneg h.1 (sq_nonneg t))) (sq_nonneg _)
  have hhigh : ∀ᵐ s ∂μ, F s ≤ F H := hs.mono fun s h ↦ by
    exact div_le_div₀ (add_nonneg zero_le_one (div_nonneg ((sq_nonneg t).trans hH.le) (sq_nonneg t)))
      (add_le_add_right (div_le_div_of_nonneg_right h.2 (sq_nonneg t)) 1)
      (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le (hden h.2) 2)
  have hI := integral_mono_ae hi (integrable_const (F H)) hhigh
  rw [integral_const, smul_eq_mul] at hI
  exact ⟨le_add_of_nonneg_right (integral_nonneg_of_ae hlow), add_le_add_right hI x⟩

/-- At any convergent sequence of interior levels, the derivative along the finite
critical branch converges to the explicit population slope. All limits are taken along
one filter, so the level and the empirical spectrum may depend on one another. -/
theorem hatSpectral_moving_shiftedSlope_tendsto {α : Type*} (l : Filter α) (N p : α → ℕ)
    (h : ∀ a, Fin (N a) → ℝ) (T x : α → ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {γ H t u x₀ : ℝ} (ht : 0 < t) (hH : t^2 < H) (hγ₀ : 0 < γ)
    (hu : u ∈ Ioo 0 (t/(H-t^2))) (hT : Tendsto T l (𝓝 t))
    (hmax : Tendsto (fun a ↦ ⨆ j, h a j) l (𝓝 H))
    (hdim : ∀ᶠ a in l, 0 < N a ∧ 0 < p a)
    (hγ : Tendsto (fun a ↦ (p a : ℝ)/N a) l (𝓝 γ)) (hx : Tendsto x l (𝓝 x₀))
    (hnn : ∀ᶠ a in l, ∀ j, 0 ≤ h a j) (hs : ∀ᵐ s ∂μ, s ∈ Icc 0 H)
    (hw : HasWeakHatLimit l N h μ) (hroot : hatLimitEquation μ t u = γ) :
    Tendsto (fun a ↦ deriv (finiteShiftedEdge (p a) (x a) (h a)) (T a))
      l (𝓝 (hatShiftedSlope μ x₀ t u)) := by
  let U (a : α) := finiteSchurCriticalPoint (p a) (h a) (T a)
  let F (z : (ℝ × ℝ) × ℝ) := (1+z.2/z.1.1^2)/(1+z.1.2*(z.1.1-z.2/z.1.1))^2
  have hU : Tendsto U l (𝓝 u) :=
    finiteSchurCriticalPoint_tendsto_moving l N p h T μ ht hH hγ₀ hu hT hmax hdim hγ hnn hs hw hroot
  have hF := hatSpectral_test_before_pole hT hU ht hH hu hmax hnn hs hw F (fun s hden ↦ by
    unfold F
    fun_prop (disch := first | exact ht.ne' | exact pow_ne_zero 2 ht.ne' | exact pow_ne_zero 2 hden.ne'))
  apply (hx.add hF).congr'
  filter_upwards [hdim, hT.eventually_const_lt ht, (hT.pow 2).eventually_lt hmax hH]
    with a ha hta hma
  exact (finiteShiftedEdge_hasDerivAt ha.1 ha.2 (x a) (h a) hta ((Real.lt_sqrt hta.le).mpr hma)).deriv.symm

end Papers.arxiv_2612_50207
