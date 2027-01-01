/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedDeformation.Operations
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Papers.arxiv_2611_07837.CollisionFunctional

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Compact Embedding `BD(Ω) ↪↪ L¹(Ω; ℝ²)` on Bounded Lipschitz Domains

Axiom-free proof of the Temam–Strang / Anzellotti–Giaquinta compact embedding
`BD(Ω) ↪↪ L¹(Ω; ℝ²)` on any bounded Lipschitz domain `Ω ⊂ ℝ²`, used in Section 4.5
(Claim 1, Proposition 4.4) and Section 5.2 (Proposition 5.2, Corollary 5.3, Theorem 5.4).

## Exact Cancelled Temam–Strang Identity in `ℝ²`

For `w ∈ C^∞(ℝ²; ℝ²)` and a normalized bump `η ∈ C_c^∞(ball x₀ (ρ / 2))` (`∫ η = 1`),
the `+2 ∑_k η(y) (x - y)_k E_{ik}(w)` term from integrating `d/dt E_{ik}` by parts in `t`
cancels identically with the `-2 ∑_k η(y) (x - y)_k E_{ik}(w)` term from integrating
`∂_{y_i}[η(y) (x - y)_j (x - y)_k]` by parts in `y_i`, leaving the compact identity:

```
w_i(x) = ∫ w_i(y) (3 η(y) - (x - y) · ∇η(y)) dy
         - 2 ∫ η(y) ∑_k (x - y)_k E_{ik}(w)(y) dy
         + ∫₀¹ ∫ ∑_{j,k} (∂_i η)(y) (x - y)_j (x - y)_k E_{jk}(w)((1 - t) y + t x) dy dt.
```

## Main declarations

* `IsStarShapedWrtBall`: open bounded set `U ⊂ ℝ²` strictly star-shaped w.r.t. `ball x₀ ρ`.
* `smooth_temam_strang_identity`: the exact identity above for `w ∈ C^∞(ℝ²; ℝ²)`.
* `exists_finite_starShaped_cover`: every bounded Lipschitz domain in `ℝ²` admits a finite cover
  by bounded open sets star-shaped with respect to open balls contained in `Ω`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Matrix
  Matrix.Norms.Frobenius NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Star-Shaped Open Sets in `ℝ²` -/

/-- `U ⊂ ℝ²` is bounded, open, and strictly star-shaped with respect to `ball x₀ ρ`:
for every `x ∈ U`, `y ∈ closedBall x₀ ρ`, and `t ∈ [0, 1]`, `(1 - t) y + t x ∈ U`. -/
structure IsStarShapedWrtBall (U : Set R2) (x₀ : R2) (ρ : ℝ) : Prop where
  isOpen : IsOpen U
  isBounded : Bornology.IsBounded U
  pos_radius : 0 < ρ
  closedBall_subset : Metric.closedBall x₀ ρ ⊆ U
  segment_mem : ∀ x ∈ U, ∀ y ∈ Metric.closedBall x₀ ρ, ∀ t ∈ Icc (0 : ℝ) 1,
    (1 - t) • y + t • x ∈ U

/-- On a star-shaped domain `U` w.r.t. `closedBall x₀ ρ`, every convex combination
`s y + (1 - s) x` with `s ∈ (0, 1]`, `y ∈ closedBall x₀ (ρ / 2)`, `x ∈ U` has its open ball
of radius `s * (ρ / 2)` contained in `U`. -/
theorem ball_subset_starShaped_combo {U : Set R2} {x₀ : R2} {ρ : ℝ}
    (hU : IsStarShapedWrtBall U x₀ ρ) {x : R2} (hx : x ∈ U)
    {y : R2} (hy : y ∈ Metric.closedBall x₀ (ρ / 2)) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Metric.ball (s • y + (1 - s) • x) (s * (ρ / 2)) ⊆ U := by
  intro w hw
  have hnorm : ‖w - (s • y + (1 - s) • x)‖ < s * (ρ / 2) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  let y' : R2 := y + s⁻¹ • (w - (s • y + (1 - s) • x))
  have hy'_mem : y' ∈ Metric.closedBall x₀ ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖y' - x₀‖ = ‖(y - x₀) + s⁻¹ • (w - (s • y + (1 - s) • x))‖ := by
          congr 1; simp [y']; module
      _ ≤ ‖y - x₀‖ + ‖s⁻¹ • (w - (s • y + (1 - s) • x))‖ := norm_add_le _ _
      _ ≤ ρ / 2 + s⁻¹ * ‖w - (s • y + (1 - s) • x)‖ := by
          gcongr
          · simpa [Metric.mem_closedBall, dist_eq_norm] using hy
          · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
      _ ≤ ρ / 2 + s⁻¹ * (s * (ρ / 2)) := by gcongr
      _ = ρ := by field_simp; ring
  have hw_eq : w = (1 - (1 - s)) • y' + (1 - s) • x := by
    simp only [sub_sub_cancel, y']
    rw [smul_add, smul_inv_smul₀ hs0.ne']
    module
  rw [hw_eq]
  exact hU.segment_mem x hx y' hy'_mem (1 - s) ⟨by linarith, by linarith⟩

/-- Uniform distance lower bound for `s y + (1 - s) x` inside `U` when `s ∈ [ε, 1]`. -/
theorem starShaped_combo_thick {U : Set R2} {x₀ : R2} {ρ : ℝ}
    (hU : IsStarShapedWrtBall U x₀ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ x ∈ U, ∀ y ∈ Metric.closedBall x₀ (ρ / 2), ∀ s ∈ Icc ε 1,
      Metric.ball (s • y + (1 - s) • x) (ε * (ρ / 2)) ⊆ U := by
  intro x hx y hy s hs
  exact (Metric.ball_subset_ball (by nlinarith [hU.pos_radius, hs.1])).trans
    (ball_subset_starShaped_combo hU hx hy (hε.trans_le hs.1) hs.2)

/-! ### 2. Smooth Strain-Compatibility & Cancelled Temam–Strang Identity -/

/-- Partial derivative helper `fderiv ℝ f z e_k`. -/
private def pd (k : Fin 2) (f : R2 → ℝ) (z : R2) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single k 1)

private lemma pd_symm {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Fin 2) (x : R2) :
    pd a (pd b f) x = pd b (pd a f) x := by
  have hc : ContDiffAt ℝ 2 f x := (hf.of_le (by simp)).contDiffAt
  have hsym := hc.isSymmSndFDerivAt (by simp)
  have hstep : ∀ p q : Fin 2,
      pd p (pd q f) x =
        (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single p 1)) (EuclideanSpace.single q 1) := by
    intro p q
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) x
    have hcmp := ((ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single q (1 : ℝ))).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q 1)) ∘
      fderiv ℝ f) x (EuclideanSpace.single p 1) = _
    rw [hcmp]; rfl
  rw [hstep a b, hstep b a]
  exact hsym.eq _ _

private lemma symmVelGrad_eq_pd {w : R2 → R2} (hw : ContDiff ℝ ∞ w) (a b : Fin 2) (z : R2) :
    symmVelGrad w z a b = (1 / 2 : ℝ) * (pd b (fun u ↦ w u a) z + pd a (fun u ↦ w u b) z) := by
  have hfd_p : ∀ p q : Fin 2,
      (fderiv ℝ w z (EuclideanSpace.single q 1)) p = pd q (fun u ↦ w u p) z := by
    intro p q
    have hd : DifferentiableAt ℝ w z := hw.differentiable (by simp) z
    have hcmp := ((EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    change _ = fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) p) ∘ w) z (EuclideanSpace.single q 1)
    rw [hcmp]; rfl
  rw [symmVelGrad_apply, fderivMatrix_apply, fderivMatrix_apply, hfd_p a b, hfd_p b a]

/-- Exact algebraic strain-compatibility identity for smooth `w : ℝ² → ℝ²`:
`∑_{j,k} v_j v_k ∂_j ∂_k w_i = 2 ∑_{j,k} v_j v_k ∂_j E_{ik}(w) - ∑_{j,k} v_j v_k ∂_i E_{jk}(w)`. -/
private lemma second_dirDeriv_eq_strain_derivs {w : R2 → R2} (hw : ContDiff ℝ ∞ w)
    (x v : R2) (i : Fin 2) :
    ∑ j : Fin 2, ∑ k : Fin 2, v j * v k * pd j (pd k (fun u ↦ w u i)) x =
      2 * (∑ j : Fin 2, ∑ k : Fin 2, v j * v k * pd j (fun z ↦ symmVelGrad w z i k) x) -
      (∑ j : Fin 2, ∑ k : Fin 2, v j * v k * pd i (fun z ↦ symmVelGrad w z j k) x) := by
  have hcomp_cd : ∀ a : Fin 2, ContDiff ℝ ∞ (fun u : R2 ↦ w u a) := fun a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff (n := ∞) |>.comp hw
  have hpd_cd : ∀ a b : Fin 2, ContDiff ℝ ∞ (pd b (fun u : R2 ↦ w u a)) := fun a b ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).contDiff (n := ∞) |>.comp
      ((hcomp_cd a).fderiv_right (by simp))
  have hE_d : ∀ (a b c : Fin 2),
      pd c (fun z ↦ symmVelGrad w z a b) x =
        (1 / 2 : ℝ) * (pd c (pd b (fun u ↦ w u a)) x + pd c (pd a (fun u ↦ w u b)) x) := by
    intro a b c
    have heq : (fun z ↦ symmVelGrad w z a b) =
        fun z ↦ (1 / 2 : ℝ) * (pd b (fun u ↦ w u a) z + pd a (fun u ↦ w u b) z) :=
      funext (symmVelGrad_eq_pd hw a b)
    have hda := ((hpd_cd a b).differentiable (by simp) x).hasFDerivAt
    have hdb := ((hpd_cd b a).differentiable (by simp) x).hasFDerivAt
    rw [pd, heq,
      show (fun z ↦ (1 / 2 : ℝ) * (pd b (fun u ↦ w u a) z + pd a (fun u ↦ w u b) z)) =
        fun z ↦ (1 / 2 : ℝ) * ((pd b (fun u ↦ w u a) + pd a (fun u ↦ w u b)) z) from rfl,
      ((hda.add hdb).const_mul (1 / 2)).fderiv]
    simp [pd]; ring
  simp_rw [hE_d]
  have hs0 := pd_symm (hcomp_cd 0) 0 1 x
  have hs1 := pd_symm (hcomp_cd 1) 0 1 x
  fin_cases i
  · simp only [Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, hs0, hs1]; ring
  · simp only [Fin.sum_univ_two, Fin.isValue, Fin.mk_one, hs0, hs1]; ring

/-- Chain rule for a smooth scalar function along a segment `t ↦ (1 - t) y + t x`. -/
private lemma hasDerivAt_comp_seg {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (x y : R2) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ f ((1 - τ) • y + τ • x))
      (∑ j : Fin 2, (x j - y j) * pd j f ((1 - t) • y + t • x)) t := by
  have hseg : HasDerivAt (fun τ : ℝ ↦ (1 - τ) • y + τ • x) (x - y) t := by
    have heq : (fun τ : ℝ ↦ (1 - τ) • y + τ • x) = fun τ : ℝ ↦ y + τ • (x - y) := by
      funext τ; module
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hcomp := (hf.differentiable (by simp) ((1 - t) • y + t • x)).hasFDerivAt.comp_hasDerivAt
    t hseg
  refine hcomp.congr_deriv ?_
  have hv : x - y = (x 0 - y 0) • EuclideanSpace.single 0 (1 : ℝ) +
      (x 1 - y 1) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  rw [show (fderiv ℝ f ((1 - t) • y + t • x)) (x - y) =
      (fderiv ℝ f ((1 - t) • y + t • x))
        ((x 0 - y 0) • EuclideanSpace.single 0 (1 : ℝ) +
          (x 1 - y 1) • EuclideanSpace.single 1 (1 : ℝ)) from congrArg _ hv]
  rw [map_add, map_smul, map_smul]
  simp [Fin.sum_univ_two, pd]

/-- Integration by parts on `ℝ²` for a compactly supported smooth function `φ` and smooth `g`. -/
private lemma ibp_R2_smooth {φ g : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) (j : Fin 2) :
    ∫ y : R2, φ y * pd j g y = -∫ y : R2, pd j φ y * g y := by
  let ej : R2 := EuclideanSpace.single j (1 : ℝ)
  have hweak := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (μ := volume) (Ω := (⊤ : Opens R2)) (u := g) (u' := pd j g) (v := ej)
    (hg.continuous.locallyIntegrable.locallyIntegrableOn _)
    (by
      have hc : Continuous (pd j g) :=
        (ContinuousLinearMap.apply ℝ ℝ ej).continuous.comp (hg.continuous_fderiv (by simp))
      exact hc.locallyIntegrable.locallyIntegrableOn _)
    (fun y _ ↦ (hg.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt ej)
  let ψ : 𝓓((⊤ : Opens R2), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
  have hid := hweak.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  simp only [smul_eq_mul] at hid
  have hpd_φ : ∀ y, lineDeriv ℝ (ψ : R2 → ℝ) y ej = pd j φ y :=
    fun y ↦ (hφ.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hl : ∫ y : R2, pd j φ y * g y = -∫ y : R2, φ y * pd j g y := by
    calc ∫ y : R2, pd j φ y * g y
        = ∫ y : R2, lineDeriv ℝ (ψ : R2 → ℝ) y ej * g y :=
          integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hpd_φ y])
      _ = -∫ y : R2, (ψ : R2 → ℝ) y * pd j g y := hid
      _ = -∫ y : R2, φ y * pd j g y := rfl
  linarith

/-- Pointwise Taylor + strain-compatibility identity along a single ray `(1 - t) y + t x`. -/
private lemma smooth_ray_identity {w : R2 → R2} (hw : ContDiff ℝ ∞ w) (x y : R2) (i : Fin 2) :
    w x i = w y i + (∑ j : Fin 2, (x j - y j) * pd j (fun u ↦ w u i) y) -
      2 * (∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k) +
      2 * (∫ t in (0 : ℝ)..1,
        ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k) -
      ∫ t in (0 : ℝ)..1, (1 - t) *
        (∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
          pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x)) := by
  let f : ℝ → ℝ := fun t ↦ w ((1 - t) • y + t • x) i
  let f' : ℝ → ℝ := fun t ↦ ∑ j : Fin 2, (x j - y j) * pd j (fun u ↦ w u i) ((1 - t) • y + t • x)
  let f'' : ℝ → ℝ := fun t ↦
    ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
      pd j (pd k (fun u ↦ w u i)) ((1 - t) • y + t • x)
  let g : ℝ → ℝ := fun t ↦
    2 * ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k
  let g' : ℝ → ℝ := fun t ↦
    2 * ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
      pd j (fun z ↦ symmVelGrad w z i k) ((1 - t) • y + t • x)
  let h : ℝ → ℝ := fun t ↦
    ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
      pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x)
  have hcomp_cd : ∀ a : Fin 2, ContDiff ℝ ∞ (fun u : R2 ↦ w u a) := fun a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff (n := ∞) |>.comp hw
  have hpd_cd : ∀ a b : Fin 2, ContDiff ℝ ∞ (pd b (fun u : R2 ↦ w u a)) := fun a b ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).contDiff (n := ∞) |>.comp
      ((hcomp_cd a).fderiv_right (by simp))
  have hE_cd : ∀ a b : Fin 2, ContDiff ℝ ∞ (fun z ↦ symmVelGrad w z a b) := by
    intro a b
    have heq : (fun z ↦ symmVelGrad w z a b) =
        fun z ↦ (1 / 2 : ℝ) * (pd b (fun u ↦ w u a) z + pd a (fun u ↦ w u b) z) :=
      funext (symmVelGrad_eq_pd hw a b)
    rw [heq]; exact contDiff_const.mul ((hpd_cd a b).add (hpd_cd b a))
  have hpdE_cd : ∀ a b c : Fin 2, ContDiff ℝ ∞ (pd c (fun z ↦ symmVelGrad w z a b)) :=
    fun a b c ↦
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single c (1 : ℝ))).contDiff (n := ∞) |>.comp
        ((hE_cd a b).fderiv_right (by simp))
  have hseg_c : Continuous (fun t : ℝ ↦ (1 - t) • y + t • x) := by fun_prop
  have hf_d : ∀ t, HasDerivAt f (f' t) t := fun t ↦ hasDerivAt_comp_seg (hcomp_cd i) x y t
  have hf'_d : ∀ t, HasDerivAt f' (f'' t) t := by
    intro t
    have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 2))) fun k _ ↦
      (hasDerivAt_comp_seg (hpd_cd i k) x y t).const_mul (x k - y k)
    convert hsum using 1
    · funext τ; simp [f']
    · simp only [f'', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_d : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have hsum := (HasDerivAt.sum (u := (Finset.univ : Finset (Fin 2))) fun k _ ↦
      (hasDerivAt_comp_seg (hE_cd i k) x y t).const_mul (x k - y k)).const_mul 2
    convert hsum using 1
    · funext τ; simp [g]
    · simp only [g', Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htaylor : f 1 = f 0 + f' 0 + ∫ t in (0 : ℝ)..1, (1 - t) * f'' t := by
    have hd_prod : ∀ t, HasDerivAt (fun τ ↦ (1 - τ) * f' τ + f τ) ((1 - t) * f'' t) t := by
      intro t
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul (hf'_d t)
      refine (h1.add (hf_d t)).congr_deriv ?_
      simp
    have hcont : Continuous (fun t ↦ (1 - t) * f'' t) := by
      have hpd2_c : ∀ j k : Fin 2, Continuous (fun t : ℝ ↦
          pd j (pd k (fun u ↦ w u i)) ((1 - t) • y + t • x)) := fun j k ↦
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          ((hpd_cd i k).continuous_fderiv (by simp))).comp hseg_c
      simp only [f'', Fin.sum_univ_two]
      exact (continuous_const.sub continuous_id).mul
        (((continuous_const.mul (hpd2_c 0 0)).add (continuous_const.mul (hpd2_c 0 1))).add
          ((continuous_const.mul (hpd2_c 1 0)).add (continuous_const.mul (hpd2_c 1 1))))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_prod t)
      (hcont.intervalIntegrable 0 1)
    linarith
  have hg_ibp : ∫ t in (0 : ℝ)..1, (1 - t) * g' t = -g 0 + ∫ t in (0 : ℝ)..1, g t := by
    have hd_prod : ∀ t, HasDerivAt (fun τ ↦ (1 - τ) * g τ) ((1 - t) * g' t - g t) t := by
      intro t
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul (hg_d t)
      convert h1 using 1
      · funext τ; simp [Pi.sub_apply, Pi.mul_apply]
      · simp; ring
    have hg_c : Continuous g := by
      simp only [g, Fin.sum_univ_two]
      exact continuous_const.mul
        ((continuous_const.mul ((hE_cd i 0).continuous.comp hseg_c)).add
          (continuous_const.mul ((hE_cd i 1).continuous.comp hseg_c)))
    have hg'_c : Continuous g' := by
      simp only [g', Fin.sum_univ_two]
      exact continuous_const.mul
        (((continuous_const.mul ((hpdE_cd i 0 0).continuous.comp hseg_c)).add
            (continuous_const.mul ((hpdE_cd i 1 0).continuous.comp hseg_c))).add
          ((continuous_const.mul ((hpdE_cd i 0 1).continuous.comp hseg_c)).add
            (continuous_const.mul ((hpdE_cd i 1 1).continuous.comp hseg_c))))
    have h1_c : Continuous (fun t ↦ (1 - t) * g' t) :=
      (continuous_const.sub continuous_id).mul hg'_c
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd_prod t)
      ((h1_c.sub hg_c).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_sub (h1_c.intervalIntegrable 0 1)
      (hg_c.intervalIntegrable 0 1)] at hftc
    linarith
  have hf''_eq : ∀ t, f'' t = g' t - h t := fun t ↦ by
    have := second_dirDeriv_eq_strain_derivs hw ((1 - t) • y + t • x) (x - y) i
    simpa [f'', g', h, PiLp.sub_apply] using this
  have hg'_c : Continuous g' := by
    simp only [g', Fin.sum_univ_two]
    exact continuous_const.mul
      (((continuous_const.mul ((hpdE_cd i 0 0).continuous.comp hseg_c)).add
          (continuous_const.mul ((hpdE_cd i 1 0).continuous.comp hseg_c))).add
        ((continuous_const.mul ((hpdE_cd i 0 1).continuous.comp hseg_c)).add
          (continuous_const.mul ((hpdE_cd i 1 1).continuous.comp hseg_c))))
  have hh_c : Continuous h := by
    simp only [h, Fin.sum_univ_two]
    exact ((continuous_const.mul ((hpdE_cd 0 0 i).continuous.comp hseg_c)).add
        (continuous_const.mul ((hpdE_cd 0 1 i).continuous.comp hseg_c))).add
      ((continuous_const.mul ((hpdE_cd 1 0 i).continuous.comp hseg_c)).add
        (continuous_const.mul ((hpdE_cd 1 1 i).continuous.comp hseg_c)))
  have hsplit : ∫ t in (0 : ℝ)..1, (1 - t) * f'' t =
      (∫ t in (0 : ℝ)..1, (1 - t) * g' t) - ∫ t in (0 : ℝ)..1, (1 - t) * h t := by
    have hrew : (fun t ↦ (1 - t) * f'' t) = fun t ↦ (1 - t) * g' t - (1 - t) * h t := by
      funext t; rw [hf''_eq t]; ring
    have hg1_c : Continuous (fun t ↦ (1 - t) * g' t) :=
      (continuous_const.sub continuous_id).mul hg'_c
    have hh1_c : Continuous (fun t ↦ (1 - t) * h t) :=
      (continuous_const.sub continuous_id).mul hh_c
    rw [hrew, intervalIntegral.integral_sub (hg1_c.intervalIntegrable 0 1)
      (hh1_c.intervalIntegrable 0 1)]
  have hfin : f 1 = f 0 + f' 0 - g 0 + (∫ t in (0 : ℝ)..1, g t) -
      ∫ t in (0 : ℝ)..1, (1 - t) * h t := by linarith
  have hf1 : f 1 = w x i := by simp [f]
  have hf0 : f 0 = w y i := by simp [f]
  have hf'0 : f' 0 = ∑ j : Fin 2, (x j - y j) * pd j (fun u ↦ w u i) y := by simp [f']
  have hg0 : g 0 = 2 * ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k := by simp [g]
  have hg_int : ∫ t in (0 : ℝ)..1, g t = 2 * ∫ t in (0 : ℝ)..1,
      ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k := by
    simp [g]
  rw [hf1, hf0, hf'0, hg0, hg_int] at hfin
  exact hfin

/-- **Exact Cancelled Temam–Strang Identity** in `ℝ²`: for any smooth `w : ℝ² → ℝ²`,
normalized bump `η ∈ C_c^∞(ℝ²)` (`∫ η = 1`), `x ∈ ℝ²`, and `i : Fin 2`:
`w_i(x) = ∫ w_i(y) (3 η(y) - (x - y)·∇η(y)) dy - 2 ∫ η(y) ∑_k (x - y)_k E_{ik}(w)(y) dy`
`+ ∫₀¹ ∫ ∑_{j,k} (∂_i η)(y) (x - y)_j (x - y)_k E_{jk}(w)((1 - t) y + t x) dy dt`. -/
theorem smooth_temam_strang_identity {w : R2 → R2} (hw : ContDiff ℝ ∞ w)
    {η : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη_int : ∫ y : R2, η y = 1) (x : R2) (i : Fin 2) :
    w x i =
      (∫ y : R2, w y i * (3 * η y - ∑ j : Fin 2, (x j - y j) *
        fderiv ℝ η y (EuclideanSpace.single j 1))) -
      2 * (∫ y : R2, η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k) +
      ∫ t in (0 : ℝ)..1, ∫ y : R2,
        fderiv ℝ η y (EuclideanSpace.single i 1) *
          (∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
            symmVelGrad w ((1 - t) • y + t • x) j k) := by
  have hcomp_cd : ∀ a : Fin 2, ContDiff ℝ ∞ (fun u : R2 ↦ w u a) := fun a ↦
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff (n := ∞) |>.comp hw
  have hpd_cd : ∀ a b : Fin 2, ContDiff ℝ ∞ (pd b (fun u : R2 ↦ w u a)) := fun a b ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).contDiff (n := ∞) |>.comp
      ((hcomp_cd a).fderiv_right (by simp))
  have hE_cd : ∀ a b : Fin 2, ContDiff ℝ ∞ (fun z ↦ symmVelGrad w z a b) := by
    intro a b
    have heq : (fun z ↦ symmVelGrad w z a b) =
        fun z ↦ (1 / 2 : ℝ) * (pd b (fun u ↦ w u a) z + pd a (fun u ↦ w u b) z) :=
      funext (symmVelGrad_eq_pd hw a b)
    rw [heq]; exact contDiff_const.mul ((hpd_cd a b).add (hpd_cd b a))
  have hcoord_cd : ∀ j : Fin 2, ContDiff ℝ ∞ (fun y : R2 ↦ x j - y j) := fun j ↦
    contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (n := ∞))
  have hpd_coord : ∀ (j k : Fin 2) (y : R2),
      pd k (fun u : R2 ↦ x j - u j) y = if j = k then -1 else 0 := by
    intro j k y
    have h := (hasFDerivAt_const (x j) y).sub ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt)
    rw [pd, show (fun u : R2 ↦ x j - u j) =
      (fun _ : R2 ↦ x j) - ⇑(EuclideanSpace.proj (𝕜 := ℝ) j) from rfl, h.fderiv]
    fin_cases j <;> fin_cases k <;> simp
  have hpd_η_cd : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j η) := fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff (n := ∞) |>.comp
      (hη.fderiv_right (by simp))
  have hpd_η_cpt : ∀ j : Fin 2, HasCompactSupport (pd j η) := fun j ↦
    (hηc.fderiv ℝ).mono fun y hy ↦ by
      intro h0; apply hy
      have hf0 : fderiv ℝ η y = 0 := by simpa [Function.mem_support] using h0
      simp [pd, hf0]
  -- Integrate `smooth_ray_identity` against `η(y) dy`.
  have hpt : ∀ y : R2, η y * w x i =
      η y * w y i +
      (∑ j : Fin 2, (η y * (x j - y j)) * pd j (fun u ↦ w u i) y) -
      2 * (η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k) +
      2 * (∫ t in (0 : ℝ)..1,
        η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k) -
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (∑ j : Fin 2, ∑ k : Fin 2,
          (η y * (x j - y j) * (x k - y k)) *
            pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x)) := by
    intro y
    have hr := congrArg (η y * ·) (smooth_ray_identity hw x y i)
    have ht1 : η y * (∑ j : Fin 2, (x j - y j) * pd j (fun u ↦ w u i) y) =
        ∑ j : Fin 2, (η y * (x j - y j)) * pd j (fun u ↦ w u i) y := by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have ht2 : η y * (2 * ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k) =
        2 * (η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k) := by ring
    have ht3 : η y * (2 * ∫ t in (0 : ℝ)..1,
          ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k) =
        2 * ∫ t in (0 : ℝ)..1,
          η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k := by
      rw [← mul_assoc, mul_comm (η y) 2, mul_assoc, ← intervalIntegral.integral_const_mul]
    have ht4 : η y * (∫ t in (0 : ℝ)..1, (1 - t) *
          (∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
            pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x))) =
        ∫ t in (0 : ℝ)..1, (1 - t) *
          (∑ j : Fin 2, ∑ k : Fin 2, (η y * (x j - y j) * (x k - y k)) *
            pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hs : η y * ((1 - t) * ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
            pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x)) =
          (1 - t) * (η y * ∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
            pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x)) := by ring
      rw [hs]; congr 1
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [mul_sub, mul_add, mul_sub, mul_add, ht1, ht2, ht3, ht4] at hr
    exact hr
  -- Integrate term by term over `y ∈ ℝ²`.
  have hI_lhs : ∫ y : R2, η y * w x i = w x i := by
    rw [integral_mul_const, hη_int, one_mul]
  -- Helper: integrability of `φ * F` for compactly supported continuous `φ` and continuous `F`.
  have hint_cf : ∀ {φ F : R2 → ℝ}, Continuous φ → HasCompactSupport φ → Continuous F →
      Integrable (fun y ↦ φ y * F y) volume := fun hφ hφc hF ↦
    (hφ.mul hF).integrable_of_hasCompactSupport hφc.mul_right
  -- Helper: Fubini swap `∫ y, ∫ t in 0..1, G(t, y) = ∫ t in 0..1, ∫ y, G(t, y)`.
  have hswap : ∀ {G : ℝ → R2 → ℝ} {K : Set R2}, IsCompact K →
      Continuous (fun p : ℝ × R2 ↦ G p.1 p.2) → (∀ t y, y ∉ K → G t y = 0) →
      ∫ y : R2, ∫ t in (0 : ℝ)..1, G t y = ∫ t in (0 : ℝ)..1, ∫ y : R2, G t y := by
    intro G K hK hGc hG0
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK
      |>.exists_bound_of_continuousOn hGc.continuousOn
    have hint_prod : Integrable (fun p : ℝ × R2 ↦ G p.1 p.2)
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      have hdom : Integrable (fun p : ℝ × R2 ↦ B * K.indicator (fun _ ↦ (1 : ℝ)) p.2)
          ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
        have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
          integrableOn_const (by simp)
        have h2 : Integrable (fun y : R2 ↦ B * K.indicator (fun _ ↦ (1 : ℝ)) y) volume :=
          ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator
            hK.measurableSet).const_mul B
        exact (Integrable.mul_prod h1 h2).congr (ae_of_all _ fun p ↦ by simp)
      refine hdom.mono' hGc.aestronglyMeasurable ?_
      have hae_fst : ∀ᵐ p : ℝ × R2 ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod volume,
          p.1 ∈ Ioc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae_fst] with p hp
      by_cases hy : p.2 ∈ K
      · simp only [Set.indicator_of_mem hy, mul_one]
        exact hB p ⟨Ioc_subset_Icc_self hp, hy⟩
      · simp [Set.indicator_of_notMem hy, hG0 p.1 p.2 hy]
    simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (integral_integral_swap hint_prod).symm
  -- Term A: `∫ η w_i + ∑_j ∫ η (x_j - y_j) ∂_j w_i = ∫ w_i (3 η - (x - y)·∇η)`
  have hTermA : (∫ y : R2, η y * w y i) +
        (∫ y : R2, ∑ j : Fin 2, (η y * (x j - y j)) * pd j (fun u ↦ w u i) y) =
      ∫ y : R2, w y i * (3 * η y - ∑ j : Fin 2, (x j - y j) * pd j η y) := by
    have hA_i : ∀ j : Fin 2, Integrable (fun y : R2 ↦
        (η y * (x j - y j)) * pd j (fun u ↦ w u i) y) volume := fun j ↦
      hint_cf (hη.continuous.mul (hcoord_cd j).continuous) hηc.mul_right (hpd_cd i j).continuous
    rw [show (fun y : R2 ↦ ∑ j : Fin 2, (η y * (x j - y j)) * pd j (fun u ↦ w u i) y) =
      fun y ↦ (η y * (x 0 - y 0)) * pd 0 (fun u ↦ w u i) y +
        (η y * (x 1 - y 1)) * pd 1 (fun u ↦ w u i) y from funext fun y ↦ Fin.sum_univ_two _,
      integral_add (hA_i 0) (hA_i 1)]
    have hA_j : ∀ j : Fin 2,
        ∫ y : R2, (η y * (x j - y j)) * pd j (fun u ↦ w u i) y =
          ∫ y : R2, w y i * (η y - (x j - y j) * pd j η y) := by
      intro j
      rw [ibp_R2_smooth (hη.mul (hcoord_cd j)) hηc.mul_right (hcomp_cd i) j, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      have hfd := ((hη.differentiable (by simp) y).hasFDerivAt.mul
        ((hasFDerivAt_const (x j) y).sub (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt)).fderiv
      have hpd_prod : pd j (fun u ↦ η u * (x j - u j)) y =
          (x j - y j) * pd j η y - η y := by
        rw [pd, show (fun u : R2 ↦ η u * (x j - u j)) =
          η * ((fun _ : R2 ↦ x j) - ⇑(EuclideanSpace.proj (𝕜 := ℝ) j)) from rfl, hfd]
        simp [pd]; ring
      dsimp only; rw [hpd_prod]; ring
    simp_rw [hA_j]
    have hA_cpt : ∀ j : Fin 2, HasCompactSupport (fun y : R2 ↦
        w y i * (η y - (x j - y j) * pd j η y)) := fun j ↦
      (hηc.sub ((hpd_η_cpt j).mul_left)).mul_left
    have hA_rhs_i : ∀ j : Fin 2, Integrable (fun y : R2 ↦
        w y i * (η y - (x j - y j) * pd j η y)) volume := fun j ↦
      ((hcomp_cd i).continuous.mul
        (hη.continuous.sub ((hcoord_cd j).continuous.mul (hpd_η_cd j).continuous)))
      |>.integrable_of_hasCompactSupport (hA_cpt j)
    have hsum_A : (∫ y : R2, w y i * (η y - (x 0 - y 0) * pd 0 η y)) +
        (∫ y : R2, w y i * (η y - (x 1 - y 1) * pd 1 η y)) =
      ∫ y : R2, (w y i * (η y - (x 0 - y 0) * pd 0 η y) +
        w y i * (η y - (x 1 - y 1) * pd 1 η y)) := (integral_add (hA_rhs_i 0) (hA_rhs_i 1)).symm
    have hsum_A2 : (∫ y : R2, η y * w y i) +
        (∫ y : R2, (w y i * (η y - (x 0 - y 0) * pd 0 η y) +
          w y i * (η y - (x 1 - y 1) * pd 1 η y))) =
      ∫ y : R2, (η y * w y i + (w y i * (η y - (x 0 - y 0) * pd 0 η y) +
        w y i * (η y - (x 1 - y 1) * pd 1 η y))) :=
      (integral_add (hint_cf hη.continuous hηc (hcomp_cd i).continuous)
        ((hA_rhs_i 0).add (hA_rhs_i 1))).symm
    rw [hsum_A, hsum_A2]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Fin.sum_univ_two]; ring
  -- Helpers for parametric continuity, integrability, and Fubini swap on `tsupport η`.
  have hseg_c : Continuous (fun p : ℝ × R2 ↦ (1 - p.1) • p.2 + p.1 • x) := by fun_prop
  have hpdE_c : ∀ a b c : Fin 2, Continuous (pd c (fun z ↦ symmVelGrad w z a b)) := fun a b c ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single c (1 : ℝ))).continuous.comp
      ((hE_cd a b).continuous_fderiv (by simp))
  have hcont_G1 : Continuous (fun p : ℝ × R2 ↦
      η p.2 * ∑ k : Fin 2, (x k - p.2 k) * symmVelGrad w ((1 - p.1) • p.2 + p.1 • x) i k) := by
    simp only [Fin.sum_univ_two]
    exact (hη.continuous.comp continuous_snd).mul
      ((((hcoord_cd 0).continuous.comp continuous_snd).mul ((hE_cd i 0).continuous.comp hseg_c)).add
        (((hcoord_cd 1).continuous.comp continuous_snd).mul ((hE_cd i 1).continuous.comp hseg_c)))
  have hcont_G2 : Continuous (fun p : ℝ × R2 ↦
      (1 - p.1) * ∑ j : Fin 2, ∑ k : Fin 2,
        (η p.2 * (x j - p.2 j) * (x k - p.2 k)) *
          pd i (fun z ↦ symmVelGrad w z j k) ((1 - p.1) • p.2 + p.1 • x)) := by
    have hterm : ∀ j k : Fin 2, Continuous (fun p : ℝ × R2 ↦
        (η p.2 * (x j - p.2 j) * (x k - p.2 k)) *
          pd i (fun z ↦ symmVelGrad w z j k) ((1 - p.1) • p.2 + p.1 • x)) := fun j k ↦
      (((hη.continuous.comp continuous_snd).mul ((hcoord_cd j).continuous.comp continuous_snd)).mul
        ((hcoord_cd k).continuous.comp continuous_snd)).mul ((hpdE_c j k i).comp hseg_c)
    simp only [Fin.sum_univ_two]
    exact (continuous_const.sub continuous_fst).mul
      (((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1)))
  have hcont_t : ∀ {G : ℝ → R2 → ℝ}, Continuous (fun p : ℝ × R2 ↦ G p.1 p.2) →
      (∀ t y, y ∉ tsupport η → G t y = 0) →
      Continuous (fun t : ℝ ↦ ∫ y : R2, G t y) := by
    intro G hGc hG0
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    let hM : ℝ := max (|t₀| + 1) 1
    obtain ⟨BM, hBM⟩ := (isCompact_Icc (a := -hM) (b := hM)).prod hηc
      |>.exists_bound_of_continuousOn hGc.continuousOn
    refine continuousAt_of_dominated
      (bound := fun y ↦ BM * (tsupport η).indicator (fun _ ↦ (1 : ℝ)) y)
      (Eventually.of_forall fun t ↦
        (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        have hnhds : Icc (-hM) hM ∈ 𝓝 t₀ := Icc_mem_nhds
          (by dsimp only [hM]; linarith [neg_abs_le t₀, le_max_left (|t₀| + 1) 1])
          (by dsimp only [hM]; linarith [le_abs_self t₀, le_max_left (|t₀| + 1) 1])
        filter_upwards [hnhds] with t ht
        refine ae_of_all _ fun y ↦ ?_
        by_cases hy : y ∈ tsupport η
        · simp only [Set.indicator_of_mem hy, mul_one]; exact hBM (t, y) ⟨ht, hy⟩
        · simp [Set.indicator_of_notMem hy, hG0 t y hy])
      (((integrableOn_const hηc.measure_lt_top.ne).integrable_indicator
        hηc.measurableSet).const_mul BM)
      (ae_of_all _ fun y ↦ (hGc.comp (continuous_id.prodMk continuous_const)).continuousAt)
  -- Term B: swap `t` and `y`, then IBP in `y_i` cancels the `2 ∫ η (x - y)_k E_{ik}` term!
  have hTermB :
      2 * (∫ y : R2, ∫ t in (0 : ℝ)..1,
        η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k) -
      (∫ y : R2, ∫ t in (0 : ℝ)..1,
        (1 - t) * (∑ j : Fin 2, ∑ k : Fin 2,
          (η y * (x j - y j) * (x k - y k)) *
            pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x))) =
      ∫ t in (0 : ℝ)..1, ∫ y : R2,
        pd i η y * (∑ j : Fin 2, ∑ k : Fin 2, (x j - y j) * (x k - y k) *
          symmVelGrad w ((1 - t) • y + t • x) j k) := by
    let G1 : ℝ → R2 → ℝ := fun t y ↦
      η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k
    let G2 : ℝ → R2 → ℝ := fun t y ↦
      (1 - t) * ∑ j : Fin 2, ∑ k : Fin 2,
        (η y * (x j - y j) * (x k - y k)) *
          pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x)
    have hG1_0 : ∀ t y, y ∉ tsupport η → G1 t y = 0 := fun t y hy ↦ by
      simp [G1, image_eq_zero_of_notMem_tsupport hy]
    have hG2_0 : ∀ t y, y ∉ tsupport η → G2 t y = 0 := fun t y hy ↦ by
      simp [G2, image_eq_zero_of_notMem_tsupport hy]
    have hsw1 : ∫ y, ∫ t in (0 : ℝ)..1, G1 t y = ∫ t in (0 : ℝ)..1, ∫ y, G1 t y :=
      hswap hηc hcont_G1 hG1_0
    have hsw2 : ∫ y, ∫ t in (0 : ℝ)..1, G2 t y = ∫ t in (0 : ℝ)..1, ∫ y, G2 t y :=
      hswap hηc hcont_G2 hG2_0
    change 2 * (∫ y, ∫ t in (0 : ℝ)..1, G1 t y) - (∫ y, ∫ t in (0 : ℝ)..1, G2 t y) = _
    have hG1_i : IntervalIntegrable (fun t ↦ 2 * ∫ y, G1 t y) volume 0 1 :=
      (continuous_const.mul (hcont_t hcont_G1 hG1_0)).intervalIntegrable 0 1
    have hG2_i : IntervalIntegrable (fun t ↦ ∫ y, G2 t y) volume 0 1 :=
      (hcont_t hcont_G2 hG2_0).intervalIntegrable 0 1
    rw [hsw1, hsw2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hG1_i hG2_i]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [G1, G2]
    have hsym_E : ∀ z j k, symmVelGrad w z j k = symmVelGrad w z k j := fun z j k ↦ by
      rw [symmVelGrad_apply, symmVelGrad_apply]; ring
    have hIBP_t : ∀ j k : Fin 2,
        ∫ y : R2, (1 - t) * ((η y * (x j - y j) * (x k - y k)) *
            pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x)) =
        -∫ y : R2, pd i (fun u ↦ η u * (x j - u j) * (x k - u k)) y *
            symmVelGrad w ((1 - t) • y + t • x) j k := by
      intro j k
      let F : R2 → ℝ := fun y ↦ symmVelGrad w ((1 - t) • y + t • x) j k
      have hF_cd : ContDiff ℝ ∞ F :=
        (hE_cd j k).comp ((contDiff_id.const_smul (1 - t)).add contDiff_const)
      have hpd_F : ∀ y : R2, pd i F y =
          (1 - t) * pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x) := by
        intro y
        have hlin : HasFDerivAt (fun u : R2 ↦ (1 - t) • u + t • x)
            ((1 - t) • ContinuousLinearMap.id ℝ R2) y := by
          simpa using ((hasFDerivAt_id y).const_smul (1 - t)).add_const (t • x)
        have hcmp := ((hE_cd j k).differentiable (by simp) _).hasFDerivAt.comp y hlin
        rw [pd, show F = (fun z ↦ symmVelGrad w z j k) ∘ fun u : R2 ↦ (1 - t) • u + t • x from rfl,
          hcmp.fderiv]
        simp [pd]
      calc _ = ∫ y : R2, (η y * (x j - y j) * (x k - y k)) * pd i F y :=
            integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hpd_F y]; ring)
        _ = -∫ y : R2, pd i (fun u ↦ η u * (x j - u j) * (x k - u k)) y * F y :=
            ibp_R2_smooth ((hη.mul (hcoord_cd j)).mul (hcoord_cd k))
              (hηc.mul_right.mul_right) hF_cd i
    have h1_int : ∀ j k : Fin 2, Integrable (fun y : R2 ↦
        (1 - t) * ((η y * (x j - y j) * (x k - y k)) *
          pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x))) volume := fun j k ↦
      (hint_cf ((hη.continuous.mul (hcoord_cd j).continuous).mul (hcoord_cd k).continuous)
        hηc.mul_right.mul_right
        ((hpdE_c j k i).comp (by fun_prop : Continuous fun y : R2 ↦ (1 - t) • y + t • x)))
      |>.const_mul (1 - t)
    have h2_int : ∀ j k : Fin 2, Integrable (fun y : R2 ↦
        pd i (fun u ↦ η u * (x j - u j) * (x k - u k)) y *
          symmVelGrad w ((1 - t) • y + t • x) j k) volume := fun j k ↦ by
      let φjk : R2 → ℝ := fun u ↦ η u * (x j - u j) * (x k - u k)
      have hφjk_cpt : HasCompactSupport φjk := hηc.mul_right.mul_right
      exact hint_cf
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.comp
          (((hη.mul (hcoord_cd j)).mul (hcoord_cd k)).continuous_fderiv (by simp)))
        ((hφjk_cpt.fderiv ℝ).mono fun y hy ↦ by
          intro h0; apply hy
          have hf0 : fderiv ℝ φjk y = 0 := by simpa [Function.mem_support] using h0
          simp [pd, φjk, hf0])
        ((hE_cd j k).continuous.comp (by fun_prop : Continuous fun y : R2 ↦ (1 - t) • y + t • x))
    have hsum_ibp :
        ∫ y : R2, (1 - t) * (∑ j : Fin 2, ∑ k : Fin 2,
          (η y * (x j - y j) * (x k - y k)) *
            pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x)) =
        -∫ y : R2, ∑ j : Fin 2, ∑ k : Fin 2,
          pd i (fun u ↦ η u * (x j - u j) * (x k - u k)) y *
            symmVelGrad w ((1 - t) • y + t • x) j k := by
      simp_rw [Fin.sum_univ_two, mul_add]
      have hL1 := integral_add ((h1_int 0 0).add (h1_int 0 1)) ((h1_int 1 0).add (h1_int 1 1))
      have hL2 := integral_add (h1_int 0 0) (h1_int 0 1)
      have hL3 := integral_add (h1_int 1 0) (h1_int 1 1)
      have hR1 := integral_add ((h2_int 0 0).add (h2_int 0 1)) ((h2_int 1 0).add (h2_int 1 1))
      have hR2 := integral_add (h2_int 0 0) (h2_int 0 1)
      have hR3 := integral_add (h2_int 1 0) (h2_int 1 1)
      dsimp only [Pi.add_apply] at hL1 hR1
      rw [hL1, hL2, hL3, hIBP_t 0 0, hIBP_t 0 1, hIBP_t 1 0, hIBP_t 1 1, hR1, hR2, hR3]
      ring
    have h0_int : Integrable (fun y : R2 ↦ 2 * (η y *
        ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k)) volume := by
      have hc : Continuous (fun y : R2 ↦
          ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k) := by
        simp only [Fin.sum_univ_two]
        exact ((hcoord_cd 0).continuous.mul ((hE_cd i 0).continuous.comp (by fun_prop))).add
          ((hcoord_cd 1).continuous.mul ((hE_cd i 1).continuous.comp (by fun_prop)))
      exact (hint_cf hη.continuous hηc hc).const_mul 2
    have h2_sum_int : Integrable (fun y : R2 ↦ ∑ j : Fin 2, ∑ k : Fin 2,
        pd i (fun u ↦ η u * (x j - u j) * (x k - u k)) y *
          symmVelGrad w ((1 - t) • y + t • x) j k) volume := by
      simp only [Fin.sum_univ_two]
      exact ((h2_int 0 0).add (h2_int 0 1)).add ((h2_int 1 0).add (h2_int 1 1))
    rw [hsum_ibp, sub_neg_eq_add, ← integral_const_mul, ← integral_add h0_int h2_sum_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hpd_triple : ∀ j k : Fin 2,
        pd i (fun u ↦ η u * (x j - u j) * (x k - u k)) y =
          pd i η y * (x j - y j) * (x k - y k) -
          (if j = i then η y * (x k - y k) else 0) -
          (if k = i then η y * (x j - y j) else 0) := by
      intro j k
      have h1 := ((hη.differentiable (by simp) y).hasFDerivAt.mul
        ((hasFDerivAt_const (x j) y).sub (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt))
      have h2 := h1.mul
        ((hasFDerivAt_const (x k) y).sub (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt)
      rw [pd, show (fun u : R2 ↦ η u * (x j - u j) * (x k - u k)) =
        (η * ((fun _ : R2 ↦ x j) - ⇑(EuclideanSpace.proj (𝕜 := ℝ) j))) *
          ((fun _ : R2 ↦ x k) - ⇑(EuclideanSpace.proj (𝕜 := ℝ) k)) from rfl, h2.fderiv]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [pd] <;> ring
    simp_rw [hpd_triple]
    have hs := hsym_E ((1 - t) • y + t • x) 0 1
    fin_cases i
    · simp only [Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, ↓reduceIte, one_ne_zero, hs]; ring
    · simp only [Fin.sum_univ_two, Fin.isValue, Fin.mk_one, ↓reduceIte, zero_ne_one, hs]; ring
  -- Combine all terms.
  have hsum_all := integral_congr_ae (μ := volume) (ae_of_all _ hpt)
  rw [hI_lhs] at hsum_all
  have hiA1 := hint_cf hη.continuous hηc (hcomp_cd i).continuous
  have hiA2 : Integrable (fun y : R2 ↦
      ∑ j : Fin 2, (η y * (x j - y j)) * pd j (fun u ↦ w u i) y) volume := by
    simp only [Fin.sum_univ_two]
    exact (hint_cf (hη.continuous.mul (hcoord_cd 0).continuous) hηc.mul_right
        (hpd_cd i 0).continuous).add
      (hint_cf (hη.continuous.mul (hcoord_cd 1).continuous) hηc.mul_right (hpd_cd i 1).continuous)
  have hiB0 : Integrable (fun y : R2 ↦ 2 * (η y *
      ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k)) volume := by
    have hc : Continuous (fun y : R2 ↦ ∑ k : Fin 2, (x k - y k) * symmVelGrad w y i k) := by
      simp only [Fin.sum_univ_two]
      exact ((hcoord_cd 0).continuous.mul (hE_cd i 0).continuous).add
        ((hcoord_cd 1).continuous.mul (hE_cd i 1).continuous)
    exact (hint_cf hη.continuous hηc hc).const_mul 2
  have hint_param : ∀ {G : ℝ → R2 → ℝ}, Continuous (fun p : ℝ × R2 ↦ G p.1 p.2) →
      (∀ t y, y ∉ tsupport η → G t y = 0) →
      Integrable (fun y : R2 ↦ ∫ t in (0 : ℝ)..1, G t y) volume := by
    intro G hGc hG0
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hηc
      |>.exists_bound_of_continuousOn hGc.continuousOn
    let B' : ℝ := max B 0
    have hB'_nn : 0 ≤ B' := le_max_right B 0
    have hB' : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ tsupport η, ‖G p.1 p.2‖ ≤ B' :=
      fun p hp ↦ (hB p hp).trans (le_max_left B 0)
    refine (((integrableOn_const (C := (1 : ℝ)) hηc.measure_lt_top.ne).integrable_indicator
      hηc.measurableSet).const_mul B').mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · have hci : Continuous fun y : R2 ↦ ∫ t in (0 : ℝ)..1, G t y := by
        simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
        exact continuous_of_dominated
          (fun y ↦ (hGc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
          (fun y ↦ by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            by_cases hy : y ∈ tsupport η
            · exact hB' (t, y) ⟨Ioc_subset_Icc_self ht, hy⟩
            · simp [hG0 t y hy, hB'_nn])
          (integrableOn_const (by simp))
          (ae_of_all _ fun t ↦ hGc.comp (continuous_const.prodMk continuous_id))
      exact hci.aestronglyMeasurable
    · by_cases hy : y ∈ tsupport η
      · simp only [Set.indicator_of_mem hy, mul_one]
        calc ‖∫ t in (0 : ℝ)..1, G t y‖
            ≤ ∫ t in (0 : ℝ)..1, ‖G t y‖ :=
              intervalIntegral.norm_integral_le_integral_norm zero_le_one
          _ ≤ ∫ _ in (0 : ℝ)..1, B' := intervalIntegral.integral_mono_on zero_le_one
              ((hGc.comp (continuous_id.prodMk continuous_const)).norm.intervalIntegrable 0 1)
              intervalIntegrable_const (fun t ht ↦ hB' (t, y) ⟨ht, hy⟩)
          _ = B' := by simp
      · simp [Set.indicator_of_notMem hy, hG0 _ y hy]
  have hiB1 : Integrable (fun y : R2 ↦ 2 * ∫ t in (0 : ℝ)..1,
      η y * ∑ k : Fin 2, (x k - y k) * symmVelGrad w ((1 - t) • y + t • x) i k) volume :=
    (hint_param hcont_G1 (fun t y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])).const_mul 2
  have hiB2 : Integrable (fun y : R2 ↦ ∫ t in (0 : ℝ)..1,
      (1 - t) * (∑ j : Fin 2, ∑ k : Fin 2,
        (η y * (x j - y j) * (x k - y k)) *
          pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • y + t • x))) volume :=
    hint_param hcont_G2 (fun t y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])
  have hsplit_all :
      ∫ a : R2,
        (η a * w a i + (∑ j : Fin 2, (η a * (x j - a j)) * pd j (fun u ↦ w u i) a) -
          2 * (η a * ∑ k : Fin 2, (x k - a k) * symmVelGrad w a i k) +
          2 * (∫ t in (0 : ℝ)..1,
            η a * ∑ k : Fin 2, (x k - a k) * symmVelGrad w ((1 - t) • a + t • x) i k) -
          ∫ t in (0 : ℝ)..1, (1 - t) * (∑ j : Fin 2, ∑ k : Fin 2,
            (η a * (x j - a j) * (x k - a k)) *
              pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • a + t • x))) =
      (∫ a : R2, η a * w a i) +
        (∫ a : R2, ∑ j : Fin 2, (η a * (x j - a j)) * pd j (fun u ↦ w u i) a) -
        2 * (∫ a : R2, η a * ∑ k : Fin 2, (x k - a k) * symmVelGrad w a i k) +
        2 * (∫ a : R2, ∫ t in (0 : ℝ)..1,
          η a * ∑ k : Fin 2, (x k - a k) * symmVelGrad w ((1 - t) • a + t • x) i k) -
        ∫ a : R2, ∫ t in (0 : ℝ)..1, (1 - t) * (∑ j : Fin 2, ∑ k : Fin 2,
          (η a * (x j - a j) * (x k - a k)) *
            pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • a + t • x)) := by
    have hs1 := integral_sub (μ := volume)
      (f := fun a ↦ (η a * w a i + (∑ j : Fin 2, (η a * (x j - a j)) * pd j (fun u ↦ w u i) a) -
        2 * (η a * ∑ k : Fin 2, (x k - a k) * symmVelGrad w a i k) +
        2 * ∫ t in (0 : ℝ)..1,
          η a * ∑ k : Fin 2, (x k - a k) * symmVelGrad w ((1 - t) • a + t • x) i k))
      (g := fun a ↦ ∫ t in (0 : ℝ)..1, (1 - t) * (∑ j : Fin 2, ∑ k : Fin 2,
        (η a * (x j - a j) * (x k - a k)) *
          pd i (fun z ↦ symmVelGrad w z j k) ((1 - t) • a + t • x)))
      (((hiA1.add hiA2).sub hiB0).add hiB1) hiB2
    have hs2 := integral_add (μ := volume)
      (f := fun a ↦ η a * w a i + (∑ j : Fin 2, (η a * (x j - a j)) * pd j (fun u ↦ w u i) a) -
        2 * (η a * ∑ k : Fin 2, (x k - a k) * symmVelGrad w a i k))
      (g := fun a ↦ 2 * ∫ t in (0 : ℝ)..1,
        η a * ∑ k : Fin 2, (x k - a k) * symmVelGrad w ((1 - t) • a + t • x) i k)
      ((hiA1.add hiA2).sub hiB0) hiB1
    have hs3 := integral_sub (μ := volume)
      (f := fun a ↦ η a * w a i + (∑ j : Fin 2, (η a * (x j - a j)) * pd j (fun u ↦ w u i) a))
      (g := fun a ↦ 2 * (η a * ∑ k : Fin 2, (x k - a k) * symmVelGrad w a i k))
      (hiA1.add hiA2) hiB0
    have hs4 := integral_add (μ := volume)
      (f := fun a ↦ η a * w a i)
      (g := fun a ↦ ∑ j : Fin 2, (η a * (x j - a j)) * pd j (fun u ↦ w u i) a)
      hiA1 hiA2
    rw [hs1, hs2, hs3, hs4, integral_const_mul, integral_const_mul]
  rw [hsplit_all] at hsum_all
  dsimp only [pd] at hTermA hTermB hsum_all
  linarith [hTermA, hTermB]


end Papers.arxiv_2611_07837
