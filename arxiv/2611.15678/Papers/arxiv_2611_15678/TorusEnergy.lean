/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15678.LocalQuadratic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Periodic Torus Calculus and Parabolic Energy Norms (Section 7 Setup)

This file develops the torus measure on `[0, 2π]^n`, `2π`-periodic smooth functions,
parabolic energy norms `‖z‖_{E(Q_T)}` (Eq. `(7.4)`, `GGKTZ_revised.tex:2629-2637`), the triangle
inequality for `slabL2Norm`, periodic integration by parts (`periodic_ibp_laplacian`),
and time-differentiation under the torus integral (`hasDerivAt_torusL2Sq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Set Metric MeasureTheory Filter
open scoped NNReal Real InnerProductSpace BigOperators Topology

section Helpers

private lemma continuous_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]
    refine ⟨ha_int.add ih'.1, ?_⟩
    rw [integral_add ha_int ih'.1, ih'.2]

end Helpers

section TorusAndPeriodic

/-- Periodic fundamental cube `[0, 2π]^n ⊆ (Fin n → ℝ)`. -/
def torusBox (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi)

/-- One-dimensional Lebesgue measure restricted to `[0, 2π]`. -/
def torus1D : Measure ℝ :=
  Measure.restrict volume (Set.Icc (0 : ℝ) (2 * Real.pi))

instance instIsFiniteMeasureTorus1D : IsFiniteMeasure torus1D := by
  refine ⟨?_⟩
  rw [torus1D, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- Product Lebesgue measure on the periodic cube `[0, 2π]^n ⊆ (Fin n → ℝ)`. -/
def torusMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ torus1D

instance instIsFiniteMeasureTorus (n : ℕ) : IsFiniteMeasure (torusMeasure n) := by
  refine ⟨?_⟩
  rw [torusMeasure, Measure.pi_univ]
  exact ENNReal.prod_lt_top fun _ _ ↦ measure_lt_top torus1D Set.univ

lemma torusMeasure_eq_restrict (n : ℕ) :
    torusMeasure n = Measure.restrict volume (torusBox n) := by
  rw [torusMeasure]
  refine Measure.pi_eq fun s hs ↦ ?_
  have hinter : Set.univ.pi s ∩ torusBox n =
      Set.univ.pi fun i ↦ s i ∩ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext x
    simp [torusBox, Pi.le_def, forall_and]
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, MeasureTheory.volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [torus1D, Measure.restrict_apply (hs i)]

lemma ae_mem_torusBox (n : ℕ) : ∀ᵐ x ∂(torusMeasure n), x ∈ torusBox n := by
  rw [torusMeasure_eq_restrict]
  exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

lemma isCompact_torusBox (n : ℕ) : IsCompact (torusBox n) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

lemma integrable_torusMeasure_of_continuous {n : ℕ} {E : Type} [NormedAddCommGroup E]
    {f : (Fin n → ℝ) → E} (hf : Continuous f) :
    Integrable f (torusMeasure n) := by
  rw [torusMeasure_eq_restrict]
  exact hf.continuousOn.integrableOn_compact (isCompact_torusBox n)

lemma continuous_torusIntegral_of_continuous {n : ℕ} {F : (Fin n → ℝ) × ℝ → ℝ}
    (hF : Continuous F) :
    Continuous (fun t ↦ ∫ x, F (x, t) ∂(torusMeasure n)) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have hK : IsCompact (torusBox n ×ˢ Metric.closedBall t₀ 1) :=
    (isCompact_torusBox n).prod (isCompact_closedBall t₀ 1)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ max C 0) ?_ ?_
    (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    exact (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    filter_upwards [ae_mem_torusBox n] with x hx
    have hmem : (x, t) ∈ torusBox n ×ˢ Metric.closedBall t₀ 1 :=
      ⟨hx, Metric.ball_subset_closedBall ht⟩
    exact (hC (x, t) hmem).trans (le_max_left _ _)
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact (hF.comp (continuous_const.prodMk continuous_id)).continuousAt

/-- Coercion from coordinate tuples `Fin n → ℝ` into `Euc n = EuclideanSpace ℝ (Fin n)`. -/
def toEuc {n : ℕ} (x : Fin n → ℝ) : Euc n := WithLp.toLp 2 x

@[simp]
lemma toEuc_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : toEuc x i = x i := by
  rw [toEuc]

lemma continuous_toEuc (n : ℕ) : Continuous (toEuc (n := n)) :=
  PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)

/-- `2π`-periodicity in every coordinate direction on `ℝⁿ`. -/
def IsPeriodic2Pi {n : ℕ} (f : Euc n → ℝ) : Prop :=
  ∀ (x : Euc n) (i : Fin n), f (x + (2 * Real.pi) • EuclideanSpace.single i 1) = f x

/-- Time derivative `∂_t v(x, t)` of a scalar function `v : Euc n → ℝ → ℝ`. -/
def timeDerivAt {n : ℕ} (v : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  deriv (fun s ↦ v x s) t

/-- Spatial gradient `D_x v(x, t) ∈ Euc n` formed from Fréchet partial derivatives. -/
def spatialGrad {n : ℕ} (v : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : Euc n :=
  WithLp.toLp 2 fun i : Fin n ↦ fderiv ℝ (fun y ↦ v y t) x (EuclideanSpace.single i 1)

@[simp]
lemma spatialGrad_apply {n : ℕ} (v : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) (i : Fin n) :
    spatialGrad v x t i = fderiv ℝ (fun y ↦ v y t) x (EuclideanSpace.single i 1) := by
  rw [spatialGrad]

/-- Spatial Laplacian `Δ_x v(x, t) = ∑_i ∂²_{x_i x_i} v(x, t)`. -/
def spatialLapl {n : ℕ} (v : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1)

/-- Sufficiently smooth `2π`-periodic function on `𝕋ⁿ × [0, T]`, matching
`GGKTZ_revised.tex:2700`, `2775`, `2822`, `2899`. -/
structure SmoothPeriodic (n : ℕ) (T : ℝ) (v : Euc n → ℝ → ℝ) : Prop where
  periodic : ∀ t : ℝ, IsPeriodic2Pi (fun x ↦ v x t)
  cont : Continuous (fun q : Euc n × ℝ ↦ v q.1 q.2)
  hasDerivAt_time : ∀ x : Euc n, ∀ t : ℝ, HasDerivAt (fun s ↦ v x s) (timeDerivAt v x t) t
  cont_timeDeriv : Continuous (fun q : Euc n × ℝ ↦ timeDerivAt v q.1 q.2)
  spatial_contDiff : ∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ v x t)
  cont_grad : Continuous (fun q : Euc n × ℝ ↦ spatialGrad v q.1 q.2)
  cont_hess_diag : ∀ i : Fin n, Continuous (fun q : Euc n × ℝ ↦
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z q.2) y (EuclideanSpace.single i 1)) q.1
      (EuclideanSpace.single i 1))

lemma SmoothPeriodic.cont_lapl {n : ℕ} {T : ℝ} {v : Euc n → ℝ → ℝ}
    (hv : SmoothPeriodic n T v) :
    Continuous (fun q : Euc n × ℝ ↦ spatialLapl v q.1 q.2) :=
  continuous_finset_sum_aux Finset.univ _ fun i _ ↦ hv.cont_hess_diag i

lemma SmoothPeriodic.differentiable_space {n : ℕ} {T : ℝ} {v : Euc n → ℝ → ℝ}
    (hv : SmoothPeriodic n T v) (t : ℝ) :
    Differentiable ℝ (fun x ↦ v x t) :=
  (hv.spatial_contDiff t).differentiable (by norm_num)

lemma SmoothPeriodic.differentiable_partial {n : ℕ} {T : ℝ} {v : Euc n → ℝ → ℝ}
    (hv : SmoothPeriodic n T v) (t : ℝ) (i : Fin n) :
    Differentiable ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1)) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ (fun z ↦ v z t)) :=
    (hv.spatial_contDiff t).fderiv_right (by norm_num)
  have hf_diff : Differentiable ℝ (fderiv ℝ (fun z ↦ v z t)) :=
    hf1.differentiable (by norm_num)
  exact hf_diff.clm_apply (differentiable_const _)

lemma SmoothPeriodic.periodic_partial {n : ℕ} {T : ℝ} {v : Euc n → ℝ → ℝ}
    (hv : SmoothPeriodic n T v) (t : ℝ) (i j : Fin n) (x : Euc n) :
    fderiv ℝ (fun y ↦ v y t) (x + (2 * Real.pi) • EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ v y t) x (EuclideanSpace.single i 1) := by
  have heq : (fun y : Euc n ↦ v (y + (2 * Real.pi) • EuclideanSpace.single j 1) t) =
      fun y ↦ v y t := by
    funext y
    exact hv.periodic t y j
  rw [← fderiv_comp_add_right ((2 * Real.pi) • EuclideanSpace.single j 1), heq]

lemma timeDerivAt_add {n : ℕ} {T : ℝ} {u v : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v) (x : Euc n) (t : ℝ) :
    timeDerivAt (fun y s ↦ u y s + v y s) x t = timeDerivAt u x t + timeDerivAt v x t :=
  ((hu.hasDerivAt_time x t).add (hv.hasDerivAt_time x t)).deriv

lemma timeDerivAt_sub {n : ℕ} {T : ℝ} {u v : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v) (x : Euc n) (t : ℝ) :
    timeDerivAt (fun y s ↦ u y s - v y s) x t = timeDerivAt u x t - timeDerivAt v x t :=
  ((hu.hasDerivAt_time x t).sub (hv.hasDerivAt_time x t)).deriv

lemma spatialGrad_add {n : ℕ} {T : ℝ} {u v : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v) (x : Euc n) (t : ℝ) :
    spatialGrad (fun y s ↦ u y s + v y s) x t = spatialGrad u x t + spatialGrad v x t := by
  ext i
  simp only [spatialGrad_apply, PiLp.add_apply]
  have hf := ((hu.differentiable_space t x).hasFDerivAt.fun_add
    (hv.differentiable_space t x).hasFDerivAt).fderiv
  rw [hf, _root_.add_apply]

lemma spatialGrad_sub {n : ℕ} {T : ℝ} {u v : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v) (x : Euc n) (t : ℝ) :
    spatialGrad (fun y s ↦ u y s - v y s) x t = spatialGrad u x t - spatialGrad v x t := by
  ext i
  simp only [spatialGrad_apply, PiLp.sub_apply]
  have hf := ((hu.differentiable_space t x).hasFDerivAt.fun_sub
    (hv.differentiable_space t x).hasFDerivAt).fderiv
  rw [hf, _root_.sub_apply]

lemma spatialLapl_add {n : ℕ} {T : ℝ} {u v : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v) (x : Euc n) (t : ℝ) :
    spatialLapl (fun y s ↦ u y s + v y s) x t = spatialLapl u x t + spatialLapl v x t := by
  dsimp only [spatialLapl]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq :
      (fun y : Euc n ↦ fderiv ℝ (fun z ↦ u z t + v z t) y (EuclideanSpace.single i 1)) =
        fun y ↦
          fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single i 1) +
            fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1) := by
    funext y
    have hf := ((hu.differentiable_space t y).hasFDerivAt.fun_add
      (hv.differentiable_space t y).hasFDerivAt).fderiv
    rw [hf, _root_.add_apply]
  rw [heq]
  have hf2 := ((hu.differentiable_partial t i x).hasFDerivAt.fun_add
    (hv.differentiable_partial t i x).hasFDerivAt).fderiv
  rw [hf2, _root_.add_apply]

lemma spatialLapl_sub {n : ℕ} {T : ℝ} {u v : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v) (x : Euc n) (t : ℝ) :
    spatialLapl (fun y s ↦ u y s - v y s) x t = spatialLapl u x t - spatialLapl v x t := by
  dsimp only [spatialLapl]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq :
      (fun y : Euc n ↦ fderiv ℝ (fun z ↦ u z t - v z t) y (EuclideanSpace.single i 1)) =
        fun y ↦
          fderiv ℝ (fun z ↦ u z t) y (EuclideanSpace.single i 1) -
            fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1) := by
    funext y
    have hf := ((hu.differentiable_space t y).hasFDerivAt.fun_sub
      (hv.differentiable_space t y).hasFDerivAt).fderiv
    rw [hf, _root_.sub_apply]
  rw [heq]
  have hf2 := ((hu.differentiable_partial t i x).hasFDerivAt.fun_sub
    (hv.differentiable_partial t i x).hasFDerivAt).fderiv
  rw [hf2, _root_.sub_apply]

lemma SmoothPeriodic.add {n : ℕ} {T : ℝ} {u v : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v) :
    SmoothPeriodic n T (fun x t ↦ u x t + v x t) where
  periodic t x i := by simp [hu.periodic t x i, hv.periodic t x i]
  cont := hu.cont.add hv.cont
  hasDerivAt_time x t := by
    rw [timeDerivAt_add hu hv]
    exact (hu.hasDerivAt_time x t).add (hv.hasDerivAt_time x t)
  cont_timeDeriv := by
    have heq : (fun q : Euc n × ℝ ↦ timeDerivAt (fun y s ↦ u y s + v y s) q.1 q.2) =
        fun q ↦ timeDerivAt u q.1 q.2 + timeDerivAt v q.1 q.2 := by
      funext q
      exact timeDerivAt_add hu hv q.1 q.2
    rw [heq]
    exact hu.cont_timeDeriv.add hv.cont_timeDeriv
  spatial_contDiff t := (hu.spatial_contDiff t).add (hv.spatial_contDiff t)
  cont_grad := by
    have heq : (fun q : Euc n × ℝ ↦ spatialGrad (fun y s ↦ u y s + v y s) q.1 q.2) =
        fun q ↦ spatialGrad u q.1 q.2 + spatialGrad v q.1 q.2 := by
      funext q
      exact spatialGrad_add hu hv q.1 q.2
    rw [heq]
    exact hu.cont_grad.add hv.cont_grad
  cont_hess_diag i := by
    have heq : (fun q : Euc n × ℝ ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z q.2 + v z q.2) y
          (EuclideanSpace.single i 1)) q.1 (EuclideanSpace.single i 1)) =
        fun q ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z q.2) y
            (EuclideanSpace.single i 1)) q.1 (EuclideanSpace.single i 1) +
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z q.2) y
            (EuclideanSpace.single i 1)) q.1 (EuclideanSpace.single i 1) := by
      funext q
      have hf :
          (fun y : Euc n ↦ fderiv ℝ (fun z ↦ u z q.2 + v z q.2) y (EuclideanSpace.single i 1)) =
            fun y ↦
              fderiv ℝ (fun z ↦ u z q.2) y (EuclideanSpace.single i 1) +
                fderiv ℝ (fun z ↦ v z q.2) y (EuclideanSpace.single i 1) := by
        funext y
        have h1 := ((hu.differentiable_space q.2 y).hasFDerivAt.fun_add
          (hv.differentiable_space q.2 y).hasFDerivAt).fderiv
        rw [h1, _root_.add_apply]
      rw [hf]
      have h2 := ((hu.differentiable_partial q.2 i q.1).hasFDerivAt.fun_add
        (hv.differentiable_partial q.2 i q.1).hasFDerivAt).fderiv
      rw [h2, _root_.add_apply]
    rw [heq]
    exact (hu.cont_hess_diag i).add (hv.cont_hess_diag i)

lemma SmoothPeriodic.sub {n : ℕ} {T : ℝ} {u v : Euc n → ℝ → ℝ}
    (hu : SmoothPeriodic n T u) (hv : SmoothPeriodic n T v) :
    SmoothPeriodic n T (fun x t ↦ u x t - v x t) where
  periodic t x i := by simp [hu.periodic t x i, hv.periodic t x i]
  cont := hu.cont.sub hv.cont
  hasDerivAt_time x t := by
    rw [timeDerivAt_sub hu hv]
    exact (hu.hasDerivAt_time x t).sub (hv.hasDerivAt_time x t)
  cont_timeDeriv := by
    have heq : (fun q : Euc n × ℝ ↦ timeDerivAt (fun y s ↦ u y s - v y s) q.1 q.2) =
        fun q ↦ timeDerivAt u q.1 q.2 - timeDerivAt v q.1 q.2 := by
      funext q
      exact timeDerivAt_sub hu hv q.1 q.2
    rw [heq]
    exact hu.cont_timeDeriv.sub hv.cont_timeDeriv
  spatial_contDiff t := (hu.spatial_contDiff t).sub (hv.spatial_contDiff t)
  cont_grad := by
    have heq : (fun q : Euc n × ℝ ↦ spatialGrad (fun y s ↦ u y s - v y s) q.1 q.2) =
        fun q ↦ spatialGrad u q.1 q.2 - spatialGrad v q.1 q.2 := by
      funext q
      exact spatialGrad_sub hu hv q.1 q.2
    rw [heq]
    exact hu.cont_grad.sub hv.cont_grad
  cont_hess_diag i := by
    have heq : (fun q : Euc n × ℝ ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z q.2 - v z q.2) y
          (EuclideanSpace.single i 1)) q.1 (EuclideanSpace.single i 1)) =
        fun q ↦
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ u z q.2) y
            (EuclideanSpace.single i 1)) q.1 (EuclideanSpace.single i 1) -
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z q.2) y
            (EuclideanSpace.single i 1)) q.1 (EuclideanSpace.single i 1) := by
      funext q
      have hf :
          (fun y : Euc n ↦ fderiv ℝ (fun z ↦ u z q.2 - v z q.2) y (EuclideanSpace.single i 1)) =
            fun y ↦
              fderiv ℝ (fun z ↦ u z q.2) y (EuclideanSpace.single i 1) -
                fderiv ℝ (fun z ↦ v z q.2) y (EuclideanSpace.single i 1) := by
        funext y
        have h1 := ((hu.differentiable_space q.2 y).hasFDerivAt.fun_sub
          (hv.differentiable_space q.2 y).hasFDerivAt).fderiv
        rw [h1, _root_.sub_apply]
      rw [hf]
      have h2 := ((hu.differentiable_partial q.2 i q.1).hasFDerivAt.fun_sub
        (hv.differentiable_partial q.2 i q.1).hasFDerivAt).fderiv
      rw [h2, _root_.sub_apply]
    rw [heq]
    exact (hu.cont_hess_diag i).sub (hv.cont_hess_diag i)

/-- Squared `L²(𝕋ⁿ)` norm `∫_{𝕋ⁿ} |f(x)|² dx`. -/
def torusL2Sq (n : ℕ) (f : Euc n → ℝ) : ℝ :=
  ∫ x, (f (toEuc x)) ^ 2 ∂(torusMeasure n)

/-- Squared `L²(𝕋ⁿ)` gradient norm `∫_{𝕋ⁿ} ∑_i (∂_{x_i} f(x))² dx`. -/
def torusGradL2Sq (n : ℕ) (f : Euc n → ℝ) : ℝ :=
  ∫ x, ∑ i : Fin n, (fderiv ℝ f (toEuc x) (EuclideanSpace.single i 1)) ^ 2 ∂(torusMeasure n)

/-- Squared `L²(Q_T)` cylinder norm `∫_0^T ∫_{𝕋ⁿ} |F(x, t)|² dx dt`. -/
def slabL2Sq (n : ℕ) (T : ℝ) (F : Euc n → ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, torusL2Sq n (fun x ↦ F x t)

/-- `L²(Q_T)` norm `‖F‖_{L²(Q_T)} := √(∫_0^T ∫_{𝕋ⁿ} |F|² dx dt)`. -/
def slabL2Norm (n : ℕ) (T : ℝ) (F : Euc n → ℝ → ℝ) : ℝ :=
  Real.sqrt (slabL2Sq n T F)

/-- Squared parabolic energy norm `‖z‖²_{E(Q_T)} := sup_{0 ≤ t ≤ T} ‖z(·,t)‖²_{L²} +`
`∫_0^T ‖Dz(·,t)‖²_{L²} dt`, Eq. `(7.4)` (`GGKTZ_revised.tex:2629-2637`). -/
def energyNormSq (n : ℕ) (T : ℝ) (z : Euc n → ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ torusL2Sq n (fun x ↦ z x t)) '' Set.Icc (0 : ℝ) T) +
    ∫ t in (0 : ℝ)..T, torusGradL2Sq n (fun x ↦ z x t)

/-- Parabolic energy norm `‖z‖_{E(Q_T)} := √(‖z‖²_{E(Q_T)})`, Eq. `(7.4)`. -/
def energyNorm (n : ℕ) (T : ℝ) (z : Euc n → ℝ → ℝ) : ℝ :=
  Real.sqrt (energyNormSq n T z)

lemma torusL2Sq_nonneg {n : ℕ} (f : Euc n → ℝ) : 0 ≤ torusL2Sq n f :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma torusGradL2Sq_nonneg {n : ℕ} (f : Euc n → ℝ) : 0 ≤ torusGradL2Sq n f :=
  integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma slabL2Sq_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (F : Euc n → ℝ → ℝ) : 0 ≤ slabL2Sq n T F :=
  intervalIntegral.integral_nonneg hT fun _ _ ↦ torusL2Sq_nonneg _

lemma slabL2Norm_nonneg {n : ℕ} (T : ℝ) (F : Euc n → ℝ → ℝ) : 0 ≤ slabL2Norm n T F :=
  Real.sqrt_nonneg _

lemma energyNorm_nonneg {n : ℕ} (T : ℝ) (z : Euc n → ℝ → ℝ) : 0 ≤ energyNorm n T z :=
  Real.sqrt_nonneg _

lemma torusGradL2Sq_eq_norm_spatialGrad_sq {n : ℕ} (v : Euc n → ℝ → ℝ) (t : ℝ) :
    torusGradL2Sq n (fun x ↦ v x t) =
      ∫ x, ‖spatialGrad v (toEuc x) t‖ ^ 2 ∂(torusMeasure n) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq]
  simp only [spatialGrad_apply, Real.norm_eq_abs, sq_abs]

lemma slabL2Norm_add_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {f g : Euc n → ℝ → ℝ}
    (hf_int : ∀ t ∈ Set.Icc (0 : ℝ) T, Integrable (fun x ↦ (f (toEuc x) t) ^ 2) (torusMeasure n))
    (hg_int : ∀ t ∈ Set.Icc (0 : ℝ) T, Integrable (fun x ↦ (g (toEuc x) t) ^ 2) (torusMeasure n))
    (hfg_int : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x ↦ f (toEuc x) t * g (toEuc x) t) (torusMeasure n))
    (hf_t : IntervalIntegrable (fun t ↦ torusL2Sq n (fun x ↦ f x t)) volume 0 T)
    (hg_t : IntervalIntegrable (fun t ↦ torusL2Sq n (fun x ↦ g x t)) volume 0 T)
    (hfg_t : IntervalIntegrable
      (fun t ↦ ∫ x, f (toEuc x) t * g (toEuc x) t ∂(torusMeasure n)) volume 0 T) :
    slabL2Norm n T (fun x t ↦ f x t + g x t) ≤ slabL2Norm n T f + slabL2Norm n T g := by
  let A : ℝ := slabL2Sq n T f
  let B : ℝ := slabL2Sq n T g
  let C : ℝ := ∫ t in (0 : ℝ)..T, ∫ x, f (toEuc x) t * g (toEuc x) t ∂(torusMeasure n)
  have hA : 0 ≤ A := slabL2Sq_nonneg hT f
  have hB : 0 ≤ B := slabL2Sq_nonneg hT g
  have hquad : ∀ lam : ℝ, 0 ≤ A - 2 * lam * C + lam ^ 2 * B := by
    intro lam
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ torusL2Sq n (fun x ↦ f x t) -
        2 * lam * (∫ x, f (toEuc x) t * g (toEuc x) t ∂(torusMeasure n)) +
        lam ^ 2 * torusL2Sq n (fun x ↦ g x t) := by
      intro t ht
      let f₀ : (Fin n → ℝ) → ℝ := fun x ↦ (f (toEuc x) t) ^ 2
      let f₁ : (Fin n → ℝ) → ℝ := fun x ↦ 2 * lam * (f (toEuc x) t * g (toEuc x) t)
      let f₂ : (Fin n → ℝ) → ℝ := fun x ↦ lam ^ 2 * (g (toEuc x) t) ^ 2
      have h0 : Integrable f₀ (torusMeasure n) := hf_int t ht
      have h1 : Integrable f₁ (torusMeasure n) := (hfg_int t ht).const_mul (2 * lam)
      have h2 : Integrable f₂ (torusMeasure n) := (hg_int t ht).const_mul (lam ^ 2)
      have hsub_int : Integrable (fun x ↦ f₀ x - f₁ x) (torusMeasure n) := h0.sub h1
      have hge : ∀ x : Fin n → ℝ, 0 ≤ (f₀ x - f₁ x) + f₂ x := fun x ↦ by
        dsimp only [f₀, f₁, f₂]
        nlinarith [sq_nonneg (f (toEuc x) t - lam * g (toEuc x) t)]
      have hnonneg : (0 : ℝ) ≤ ∫ x, ((f₀ x - f₁ x) + f₂ x) ∂(torusMeasure n) :=
        MeasureTheory.integral_nonneg hge
      rw [integral_add hsub_int h2, integral_sub h0 h1] at hnonneg
      have hm1 : ∫ x, f₁ x ∂(torusMeasure n) =
          2 * lam * ∫ x, f (toEuc x) t * g (toEuc x) t ∂(torusMeasure n) :=
        integral_const_mul _ _
      have hm2 : ∫ x, f₂ x ∂(torusMeasure n) = lam ^ 2 * torusL2Sq n (fun x ↦ g x t) :=
        integral_const_mul _ _
      rw [hm1, hm2] at hnonneg
      simpa only [torusL2Sq, f₀] using hnonneg
    have hint := intervalIntegral.integral_nonneg (μ := volume) hT hpt
    rw [intervalIntegral.integral_add (hf_t.sub (hfg_t.const_mul (2 * lam)))
      (hg_t.const_mul (lam ^ 2)),
      intervalIntegral.integral_sub hf_t (hfg_t.const_mul (2 * lam)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    exact hint
  have hC : C ≤ Real.sqrt A * Real.sqrt B := by
    by_cases hB0 : B = 0
    · by_contra hgt
      push Not at hgt
      rw [hB0, Real.sqrt_zero, mul_zero] at hgt
      have hbad := hquad ((A + 1) / (2 * C))
      rw [hB0, mul_zero, add_zero] at hbad
      have hsimp : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by
        field_simp [ne_of_gt hgt]
      linarith only [hsimp, hbad]
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hdisc := hquad (C / B)
      have hring : A - 2 * (C / B) * C + (C / B) ^ 2 * B = A - C ^ 2 / B := by
        field_simp [ne_of_gt hBpos]
        ring
      rw [hring] at hdisc
      have hsq : C ^ 2 ≤ A * B := by
        have hmul := mul_le_mul_of_nonneg_right hdisc hB
        have hBne : B ≠ 0 := ne_of_gt hBpos
        have hrhs : (A - C ^ 2 / B) * B = A * B - C ^ 2 := by field_simp [hBne]
        linarith only [hmul, hrhs]
      calc C ≤ |C| := le_abs_self C
        _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
        _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B
  have hsum_sq : slabL2Sq n T (fun x t ↦ f x t + g x t) = A + 2 * C + B := by
    dsimp only [slabL2Sq]
    have hfn : ∀ t ∈ Set.uIcc (0 : ℝ) T, torusL2Sq n (fun x ↦ f x t + g x t) =
        torusL2Sq n (fun x ↦ f x t) +
          2 * (∫ x, f (toEuc x) t * g (toEuc x) t ∂(torusMeasure n)) +
          torusL2Sq n (fun x ↦ g x t) := by
      intro t ht
      rw [Set.uIcc_of_le hT] at ht
      let g₀ : (Fin n → ℝ) → ℝ := fun x ↦ (f (toEuc x) t) ^ 2
      let g₁ : (Fin n → ℝ) → ℝ := fun x ↦ 2 * (f (toEuc x) t * g (toEuc x) t)
      let g₂ : (Fin n → ℝ) → ℝ := fun x ↦ (g (toEuc x) t) ^ 2
      have h0 : Integrable g₀ (torusMeasure n) := hf_int t ht
      have h1 : Integrable g₁ (torusMeasure n) := (hfg_int t ht).const_mul 2
      have h2 : Integrable g₂ (torusMeasure n) := hg_int t ht
      have hadd_int : Integrable (fun x ↦ g₀ x + g₁ x) (torusMeasure n) := h0.add h1
      have hpt : (fun x : Fin n → ℝ ↦ (f (toEuc x) t + g (toEuc x) t) ^ 2) =
          fun x ↦ (g₀ x + g₁ x) + g₂ x := by
        funext x; dsimp only [g₀, g₁, g₂]; ring
      dsimp only [torusL2Sq]
      rw [hpt, integral_add hadd_int h2, integral_add h0 h1]
      have hm1 : ∫ x, g₁ x ∂(torusMeasure n) =
          2 * ∫ x, f (toEuc x) t * g (toEuc x) t ∂(torusMeasure n) := integral_const_mul 2 _
      rw [hm1]
    rw [intervalIntegral.integral_congr hfn,
      intervalIntegral.integral_add (hf_t.add (hfg_t.const_mul 2)) hg_t,
      intervalIntegral.integral_add hf_t (hfg_t.const_mul 2),
      intervalIntegral.integral_const_mul]
    simp only [A, B, C, slabL2Sq]
  rw [slabL2Norm, hsum_sq, slabL2Norm, slabL2Norm]
  have hsq_rhs : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
    calc (Real.sqrt A + Real.sqrt B) ^ 2
        = (Real.sqrt A) ^ 2 + 2 * (Real.sqrt A * Real.sqrt B) + (Real.sqrt B) ^ 2 := by ring
      _ = A + 2 * (Real.sqrt A * Real.sqrt B) + B := by
          rw [Real.sq_sqrt hA, Real.sq_sqrt hB]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hsq_rhs]
  linarith only [hC]

section PeriodicCalculus

private lemma periodic_ibp_coord {m : ℕ} {T : ℝ} {v : Euc (m + 1) → ℝ → ℝ}
    (hv : SmoothPeriodic (m + 1) T v) (t : ℝ) (i : Fin (m + 1)) :
    ∫ x : Fin (m + 1) → ℝ,
        v (toEuc x) t *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1))
            (toEuc x) (EuclideanSpace.single i 1) ∂(torusMeasure (m + 1)) =
      - ∫ x : Fin (m + 1) → ℝ,
          (fderiv ℝ (fun y ↦ v y t) (toEuc x) (EuclideanSpace.single i 1)) ^ 2
            ∂(torusMeasure (m + 1)) := by
  let LhsF : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
    v (toEuc x) t *
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1))
        (toEuc x) (EuclideanSpace.single i 1)
  let RhsF : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
    (fderiv ℝ (fun y ↦ v y t) (toEuc x) (EuclideanSpace.single i 1)) ^ 2
  have hL_cont : Continuous LhsF :=
    ((hv.cont.comp ((continuous_toEuc (m + 1)).prodMk continuous_const))).mul
      ((hv.cont_hess_diag i).comp ((continuous_toEuc (m + 1)).prodMk continuous_const))
  have hR_cont : Continuous RhsF := by
    have hfun : (fun x : Fin (m + 1) → ℝ ↦
        fderiv ℝ (fun y ↦ v y t) (toEuc x) (EuclideanSpace.single i 1)) =
        fun x ↦ spatialGrad v (toEuc x) t i := by
      funext x
      rw [spatialGrad_apply]
    have hg : Continuous (fun x : Fin (m + 1) → ℝ ↦
        fderiv ℝ (fun y ↦ v y t) (toEuc x) (EuclideanSpace.single i 1)) := by
      rw [hfun]
      exact (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).comp
        (hv.cont_grad.comp ((continuous_toEuc (m + 1)).prodMk continuous_const))
    exact hg.pow 2
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e (torusMeasure (m + 1))
      (torus1D.prod (Measure.pi fun _ : Fin m ↦ torus1D)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ torus1D) i
  let gL : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ LhsF (e.symm p)
  let gR : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ RhsF (e.symm p)
  have he_symm : ∀ r (y : Fin m → ℝ), e.symm (r, y) = i.insertNth r y := fun _ _ ↦ rfl
  have hL_int : Integrable gL (torus1D.prod (Measure.pi fun _ : Fin m ↦ torus1D)) := by
    change Integrable (LhsF ∘ ⇑e.symm) (torus1D.prod (Measure.pi fun _ : Fin m ↦ torus1D))
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_torusMeasure_of_continuous hL_cont)
  have hR_int : Integrable gR (torus1D.prod (Measure.pi fun _ : Fin m ↦ torus1D)) := by
    change Integrable (RhsF ∘ ⇑e.symm) (torus1D.prod (Measure.pi fun _ : Fin m ↦ torus1D))
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_torusMeasure_of_continuous hR_cont)
  have hL_eq : (fun x : Fin (m + 1) → ℝ ↦ LhsF x) = fun x ↦ gL (e x) := by
    funext x; simp [gL]
  have hR_eq : (fun x : Fin (m + 1) → ℝ ↦ RhsF x) = fun x ↦ gR (e x) := by
    funext x; simp [gR]
  have hL_rewrite : ∫ x, LhsF x ∂(torusMeasure (m + 1)) =
      ∫ y : Fin m → ℝ, (∫ r in (0 : ℝ)..(2 * Real.pi), LhsF (i.insertNth r y))
        ∂(Measure.pi fun _ : Fin m ↦ torus1D) := by
    rw [hL_eq, hmp.integral_comp' gL, MeasureTheory.integral_prod_symm _ hL_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change ∫ r, LhsF (e.symm (r, y)) ∂torus1D = _
    simp only [he_symm, torus1D]
    rw [intervalIntegral.integral_of_le (by positivity)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hR_rewrite : ∫ x, RhsF x ∂(torusMeasure (m + 1)) =
      ∫ y : Fin m → ℝ, (∫ r in (0 : ℝ)..(2 * Real.pi), RhsF (i.insertNth r y))
        ∂(Measure.pi fun _ : Fin m ↦ torus1D) := by
    rw [hR_eq, hmp.integral_comp' gR, MeasureTheory.integral_prod_symm _ hR_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    change ∫ r, RhsF (e.symm (r, y)) ∂torus1D = _
    simp only [he_symm, torus1D]
    rw [intervalIntegral.integral_of_le (by positivity)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hline_ibp : ∀ y : Fin m → ℝ,
      ∫ r in (0 : ℝ)..(2 * Real.pi), LhsF (i.insertNth r y) =
        - ∫ r in (0 : ℝ)..(2 * Real.pi), RhsF (i.insertNth r y) := by
    intro y
    let γ : ℝ → Euc (m + 1) := fun r ↦ toEuc (i.insertNth r y)
    have hγ_eq : ∀ r s : ℝ, γ (r + s) = γ r + s • EuclideanSpace.single i 1 := by
      intro r s
      ext j
      simp only [γ, toEuc_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst hj; simp [Fin.insertNth_apply_same]
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
        subst hk
        simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
    have hγ_aff : γ = fun r ↦ γ 0 + r • EuclideanSpace.single i 1 := by
      funext r
      simpa [zero_add] using hγ_eq 0 r
    have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (EuclideanSpace.single i 1) r := fun r ↦ by
      rw [hγ_aff]
      simpa using ((hasDerivAt_id r).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (γ 0)
    let φ : ℝ → ℝ := fun r ↦ v (γ r) t
    let φ' : ℝ → ℝ := fun r ↦ fderiv ℝ (fun y ↦ v y t) (γ r) (EuclideanSpace.single i 1)
    let ψ' : ℝ → ℝ := fun r ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1)) (γ r)
        (EuclideanSpace.single i 1)
    have hφ_der : ∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt φ (φ' r) r := fun r _ ↦
      (hv.differentiable_space t (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)
    have hψ_der : ∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt φ' (ψ' r) r := fun r _ ↦
      (hv.differentiable_partial t i (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ_deriv r)
    have hcont_γ : Continuous γ := by
      rw [hγ_aff]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hφ'_cont : Continuous φ' := by
      have hfun : φ' = fun r ↦ spatialGrad v (γ r) t i := by
        funext r
        dsimp only [φ']
        rw [spatialGrad_apply]
      rw [hfun]
      exact (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).comp
        (hv.cont_grad.comp (hcont_γ.prodMk continuous_const))
    have hψ'_cont : Continuous ψ' :=
      (hv.cont_hess_diag i).comp (hcont_γ.prodMk continuous_const)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ_der hψ_der
      (hφ'_cont.intervalIntegrable 0 (2 * Real.pi)) (hψ'_cont.intervalIntegrable 0 (2 * Real.pi))
    have hper_end : φ (2 * Real.pi) * φ' (2 * Real.pi) - φ 0 * φ' 0 = 0 := by
      have h2pi : γ (2 * Real.pi) = γ 0 + (2 * Real.pi) • EuclideanSpace.single i 1 := by
        simpa [zero_add] using hγ_eq 0 (2 * Real.pi)
      have h1 : φ (2 * Real.pi) = φ 0 := by
        dsimp only [φ]
        rw [h2pi]
        exact hv.periodic t (γ 0) i
      have h2 : φ' (2 * Real.pi) = φ' 0 := by
        dsimp only [φ']
        rw [h2pi]
        exact hv.periodic_partial t i i (γ 0)
      rw [h1, h2, sub_self]
    rw [hper_end, zero_sub] at hibp
    have hL_eq : (fun r ↦ LhsF (i.insertNth r y)) = fun r ↦ φ r * ψ' r := rfl
    have hR_eq : (fun r ↦ RhsF (i.insertNth r y)) = fun r ↦ φ' r * φ' r := by
      funext r; dsimp only [RhsF, φ', γ]; ring
    rw [hL_eq, hR_eq, hibp]
  rw [hL_rewrite, hR_rewrite, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall hline_ibp)

/-- Periodic integration by parts: `∫_{𝕋ⁿ} v Δv dx = - ∫_{𝕋ⁿ} |Dv|² dx`. -/
lemma periodic_ibp_laplacian {n : ℕ} {T : ℝ} {v : Euc n → ℝ → ℝ}
    (hv : SmoothPeriodic n T v) (t : ℝ) :
    ∫ x, v (toEuc x) t * spatialLapl v (toEuc x) t ∂(torusMeasure n) =
      - torusGradL2Sq n (fun x ↦ v x t) := by
  cases n with
  | zero =>
    simp [spatialLapl, torusGradL2Sq]
  | succ m =>
    have hint_L : ∀ i : Fin (m + 1), Integrable (fun x : Fin (m + 1) → ℝ ↦
        v (toEuc x) t *
          fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1))
            (toEuc x) (EuclideanSpace.single i 1)) (torusMeasure (m + 1)) := fun i ↦
      integrable_torusMeasure_of_continuous <|
        ((hv.cont.comp ((continuous_toEuc (m + 1)).prodMk continuous_const))).mul
          ((hv.cont_hess_diag i).comp ((continuous_toEuc (m + 1)).prodMk continuous_const))
    have hint_R : ∀ i : Fin (m + 1), Integrable (fun x : Fin (m + 1) → ℝ ↦
        (fderiv ℝ (fun y ↦ v y t) (toEuc x) (EuclideanSpace.single i 1)) ^ 2)
        (torusMeasure (m + 1)) := fun i ↦ by
      refine integrable_torusMeasure_of_continuous ?_
      have hfun : (fun x : Fin (m + 1) → ℝ ↦
          fderiv ℝ (fun y ↦ v y t) (toEuc x) (EuclideanSpace.single i 1)) =
          fun x ↦ spatialGrad v (toEuc x) t i := by
        funext x
        rw [spatialGrad_apply]
      have hg : Continuous (fun x : Fin (m + 1) → ℝ ↦
          fderiv ℝ (fun y ↦ v y t) (toEuc x) (EuclideanSpace.single i 1)) := by
        rw [hfun]
        exact (PiLp.continuous_apply 2 (fun _ : Fin (m + 1) ↦ ℝ) i).comp
          (hv.cont_grad.comp ((continuous_toEuc (m + 1)).prodMk continuous_const))
      exact hg.pow 2
    have hsplit : (fun x : Fin (m + 1) → ℝ ↦
        v (toEuc x) t * spatialLapl v (toEuc x) t) =
        fun x ↦ ∑ i : Fin (m + 1),
          v (toEuc x) t *
            fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1))
              (toEuc x) (EuclideanSpace.single i 1) := by
      funext x
      simp only [spatialLapl, Finset.mul_sum]
    have hL := (integral_finset_sum_aux Finset.univ (fun i x ↦
      v (toEuc x) t *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1))
          (toEuc x) (EuclideanSpace.single i 1)) fun i _ ↦ hint_L i).2
    have hR := (integral_finset_sum_aux Finset.univ (fun i x ↦
      (fderiv ℝ (fun y ↦ v y t) (toEuc x) (EuclideanSpace.single i 1)) ^ 2)
      fun i _ ↦ hint_R i).2
    rw [hsplit, hL, torusGradL2Sq, hR, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ periodic_ibp_coord hv t i

/-- Differentiation under the torus integral:
`d/dt ∫_{𝕋ⁿ} v(x,t)² dx = 2 ∫_{𝕋ⁿ} v(x,t) v_t(x,t) dx`. -/
lemma hasDerivAt_torusL2Sq {n : ℕ} {T : ℝ} {v : Euc n → ℝ → ℝ}
    (hv : SmoothPeriodic n T v) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ torusL2Sq n (fun x ↦ v x t))
      (2 * ∫ x, v (toEuc x) t₀ * timeDerivAt v (toEuc x) t₀ ∂(torusMeasure n)) t₀ := by
  let F : ℝ → (Fin n → ℝ) → ℝ := fun t x ↦ (v (toEuc x) t) ^ 2
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun t x ↦ 2 * (v (toEuc x) t * timeDerivAt v (toEuc x) t)
  let s : Set ℝ := Set.Ioo (t₀ - 1) (t₀ + 1)
  have hs_nhds : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (torusBox n ×ˢ Set.Icc (t₀ - 1) (t₀ + 1)) :=
    (isCompact_torusBox n).prod isCompact_Icc
  have hF'_cont : Continuous (fun q : (Fin n → ℝ) × ℝ ↦ F' q.2 q.1) := by
    refine continuous_const.mul ?_
    exact (hv.cont.comp ((continuous_toEuc n).comp continuous_fst |>.prodMk continuous_snd)).mul
      (hv.cont_timeDeriv.comp ((continuous_toEuc n).comp continuous_fst |>.prodMk continuous_snd))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF't₀ : Integrable (F' t₀) (torusMeasure n) :=
    integrable_torusMeasure_of_continuous <| continuous_const.mul
      ((hv.cont.comp ((continuous_toEuc n).prodMk continuous_const)).mul
        (hv.cont_timeDeriv.comp ((continuous_toEuc n).prodMk continuous_const)))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := torusMeasure n)
    (F := F) (F' := F') (bound := fun _ ↦ max C 0) hs_nhds
    (Filter.Eventually.of_forall fun t ↦ (integrable_torusMeasure_of_continuous <|
      (hv.cont.comp ((continuous_toEuc n).prodMk continuous_const)).pow 2).aestronglyMeasurable)
    (integrable_torusMeasure_of_continuous <|
      (hv.cont.comp ((continuous_toEuc n).prodMk continuous_const)).pow 2)
    hF't₀.aestronglyMeasurable
    ?_ (integrable_const _) ?_
  · have hmul2 : ∫ x, F' t₀ x ∂(torusMeasure n) =
        2 * ∫ x, v (toEuc x) t₀ * timeDerivAt v (toEuc x) t₀ ∂(torusMeasure n) := by
      simpa only [F'] using integral_const_mul (2 : ℝ)
        (fun x ↦ v (toEuc x) t₀ * timeDerivAt v (toEuc x) t₀)
    simpa only [F, torusL2Sq, hmul2] using hres.2
  · filter_upwards [ae_mem_torusBox n] with x hx t ht
    exact (hC (x, t) ⟨hx, ht.1.le, ht.2.le⟩).trans (le_max_left _ _)
  · refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    simpa only [F, F'] using
      (((hv.hasDerivAt_time (toEuc x) t).fun_pow 2).congr_deriv (by ring))

end PeriodicCalculus

section Unfolding

lemma IsPeriodic2Pi_iff {n : ℕ} (f : Euc n → ℝ) :
    IsPeriodic2Pi f ↔
      ∀ (x : Euc n) (i : Fin n), f (x + (2 * Real.pi) • EuclideanSpace.single i 1) = f x := by
  rw [IsPeriodic2Pi]

lemma torusBox_def (n : ℕ) :
    torusBox n = Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  rw [torusBox]

lemma torus1D_def : torus1D = Measure.restrict volume (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  rw [torus1D]

lemma torusMeasure_def (n : ℕ) : torusMeasure n = Measure.pi fun _ : Fin n ↦ torus1D := by
  rw [torusMeasure]

lemma toEuc_def {n : ℕ} (x : Fin n → ℝ) : toEuc x = WithLp.toLp 2 x := by
  rw [toEuc]

lemma timeDerivAt_def {n : ℕ} (v : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    timeDerivAt v x t = deriv (fun s ↦ v x s) t := by
  rw [timeDerivAt]

lemma spatialGrad_def {n : ℕ} (v : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    spatialGrad v x t =
      WithLp.toLp 2 fun i : Fin n ↦ fderiv ℝ (fun y ↦ v y t) x (EuclideanSpace.single i 1) := by
  rw [spatialGrad]

lemma spatialLapl_def {n : ℕ} (v : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    spatialLapl v x t =
      ∑ i : Fin n,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ v z t) y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := by
  rw [spatialLapl]

lemma torusL2Sq_def (n : ℕ) (f : Euc n → ℝ) :
    torusL2Sq n f = ∫ x, (f (toEuc x)) ^ 2 ∂(torusMeasure n) := by
  rw [torusL2Sq]

lemma torusGradL2Sq_def (n : ℕ) (f : Euc n → ℝ) :
    torusGradL2Sq n f =
      ∫ x, ∑ i : Fin n,
        (fderiv ℝ f (toEuc x) (EuclideanSpace.single i 1)) ^ 2 ∂(torusMeasure n) := by
  rw [torusGradL2Sq]

lemma slabL2Sq_def (n : ℕ) (T : ℝ) (F : Euc n → ℝ → ℝ) :
    slabL2Sq n T F = ∫ t in (0 : ℝ)..T, torusL2Sq n (fun x ↦ F x t) := by
  rw [slabL2Sq]

lemma slabL2Norm_def (n : ℕ) (T : ℝ) (F : Euc n → ℝ → ℝ) :
    slabL2Norm n T F = Real.sqrt (slabL2Sq n T F) := by
  rw [slabL2Norm]

lemma energyNormSq_def (n : ℕ) (T : ℝ) (z : Euc n → ℝ → ℝ) :
    energyNormSq n T z =
      sSup ((fun t ↦ torusL2Sq n (fun x ↦ z x t)) '' Set.Icc (0 : ℝ) T) +
        ∫ t in (0 : ℝ)..T, torusGradL2Sq n (fun x ↦ z x t) := by
  rw [energyNormSq]

lemma energyNorm_def (n : ℕ) (T : ℝ) (z : Euc n → ℝ → ℝ) :
    energyNorm n T z = Real.sqrt (energyNormSq n T z) := by
  rw [energyNorm]

end Unfolding

end TorusAndPeriodic

end Papers.arxiv_2611_15678
