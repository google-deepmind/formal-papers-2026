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

public import Papers.arxiv_2611_15678.MoserComposition

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Smoothing Kernels and Spatial Convolution Operators

This module constructs nonnegative smooth mollifiers (`NonnegMollifier`) and arbitrary-order
vanishing-moment smoothing kernels (`SmoothingKernel`) on `ℝⁿ`, defines the spatial smoothing
operator `smoothOp` (`S_θ w`) and rescaled kernel `rescaledKernel` (`ρ_θ`), and establishes
smoothness, derivative-splitting (`spatialPartial_smoothOp_split`), and joint continuity of spatial
derivatives (`smoothOp_continuousOn_partial`) for Section 6 (`GGKTZ_revised.tex:1437-1458`).
-/

namespace Papers.arxiv_2611_15678

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace

public section

noncomputable section

/-! ### Helper Combinatorics & Regularity -/

private lemma contDiff_finset_prod {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {k : ℕ} (f : ι → E → ℝ) (hf : ∀ i ∈ s, ContDiff ℝ (k : ℕ) (f i)) :
    ContDiff ℝ (k : ℕ) (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Total degree is additive on multi-indices. -/
theorem degree_add_eq {d : ℕ} (α β : MultiIndex d) :
    (α + β).degree = α.degree + β.degree := by
  change ∑ l : Fin d, (α l + β l) = (∑ l : Fin d, α l) + ∑ l : Fin d, β l
  exact Finset.sum_add_distrib

/-- Basis multi-index `Pi.single i 1` has total degree `1`. -/
theorem degree_single_one {d : ℕ} (i : Fin d) :
    MultiIndex.degree (Pi.single i 1) = 1 := by
  change ∑ l : Fin d, (Pi.single i 1 : Fin d → ℕ) l = 1
  simp

/-- A multi-index of total degree `0` is identically zero. -/
theorem multiIndex_eq_zero_of_degree_eq_zero {d : ℕ} {α : MultiIndex d} (h : α.degree = 0) :
    α = 0 := by
  ext l
  exact Nat.eq_zero_of_le_zero <|
    (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)).trans_eq h

/-- A map supported inside `closedBall 0 R` vanishes in a neighborhood of any point outside. -/
theorem eventuallyEq_zero_of_support_subset_closedBall {n : ℕ} {E : Type*} [Zero E]
    {ρ : Euc n → E} {R : ℝ} (hsupp : Function.support ρ ⊆ Metric.closedBall 0 R)
    {v : Euc n} (hv : v ∉ Metric.closedBall (0 : Euc n) R) :
    ρ =ᶠ[nhds v] (0 : Euc n → E) := by
  have hvn : R < ‖v‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hv
  let δ : ℝ := ‖v‖ - R
  filter_upwards [Metric.ball_mem_nhds v (by linarith : 0 < δ)] with w hw
  have hwn : R < ‖w‖ := by
    have hball : ‖w - v‖ < δ := Metric.mem_ball.mp hw
    have htri : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := norm_le_norm_sub_add _ _
    rw [norm_sub_rev] at htri
    dsimp [δ] at hball
    linarith
  have hnot : w ∉ Metric.closedBall (0 : Euc n) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hwn
  by_contra hnz
  exact hnot (hsupp (Function.mem_support.mpr hnz))

/-- A continuous map supported inside `closedBall x₀ R` is integrable on `Euc n`. -/
theorem integrable_of_continuous_support_closedBall {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {f : Euc n → F} (hf : Continuous f)
    {x₀ : Euc n} {R : ℝ} (hsupp : Function.support f ⊆ Metric.closedBall x₀ R) :
    Integrable f :=
  hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R) hsupp)

/-- Iterated multi-index differentiation obeys `(α + β).partialDerivAlpha f = α (β f)`. -/
theorem partialDerivAlpha_add_multi {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ∀ (k : ℕ) (α β : MultiIndex d), α.degree = k → ∀ {f : Euc d → F},
      ContDiff ℝ ((α.degree + β.degree : ℕ) : WithTop ℕ∞) f → ∀ x : Euc d,
      (α + β).partialDerivAlpha f x = α.partialDerivAlpha (β.partialDerivAlpha f) x
  | 0, α, β, hk, _f, _hf, x => by
    have hα0 := multiIndex_eq_zero_of_degree_eq_zero hk
    subst hα0
    simp
  | k + 1, α, β, hk, f, hf, x => by
    obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ α.degree)
    let α' : MultiIndex d := α - Pi.single i 1
    have hα_eq : α' + Pi.single i 1 = α := sub_single_add_single hi
    have hα_deg : α.degree = α'.degree + 1 := by
      rw [← hα_eq, degree_add_eq, degree_single_one]
    have hα'_deg : α'.degree = k := by omega
    have hsum_deg : (α' + β).degree + 1 = α.degree + β.degree := by
      rw [degree_add_eq]; omega
    have hf_sub : ContDiff ℝ (((α' + β).degree + 1 : ℕ) : WithTop ℕ∞) f := by
      simpa only [hsum_deg] using hf
    have hf_ih : ContDiff ℝ ((α'.degree + β.degree : ℕ) : WithTop ℕ∞) f :=
      hf.of_le (Nat.cast_le.mpr (by omega))
    have hf_inner : ContDiff ℝ ((α'.degree + 1 : ℕ) : WithTop ℕ∞) (β.partialDerivAlpha f) :=
      MultiIndex.ContDiff.partialDerivAlpha hf β (m := ((α'.degree + 1 : ℕ) : WithTop ℕ∞))
        (by norm_cast; omega)
    have hstep : α.partialDerivAlpha (β.partialDerivAlpha f) x =
        PaperLib.Analysis.PDE.partialDeriv i (α'.partialDerivAlpha (β.partialDerivAlpha f)) x := by
      conv_lhs => rw [← hα_eq]
      exact MultiIndex.partialDerivAlpha_add_single α' i hf_inner.contDiffAt
    have heq : (α' + β) + Pi.single i 1 = α + β := by
      rw [add_right_comm, hα_eq]
    have hstep_lhs : (α + β).partialDerivAlpha f x =
        PaperLib.Analysis.PDE.partialDeriv i ((α' + β).partialDerivAlpha f) x := by
      rw [← heq]
      exact MultiIndex.partialDerivAlpha_add_single (α' + β) i hf_sub.contDiffAt
    rw [hstep_lhs, hstep]
    have hfun : (α' + β).partialDerivAlpha f = α'.partialDerivAlpha (β.partialDerivAlpha f) :=
      funext fun y ↦ partialDerivAlpha_add_multi k α' β hα'_deg hf_ih y
    rw [hfun]

private lemma partialDerivAlpha_split {d : ℕ} (s : ℕ) :
    ∀ (k : ℕ) (β : MultiIndex d), β.degree = k → ∃ δ γ : MultiIndex d,
      β = δ + γ ∧ γ.degree = min β.degree s ∧ δ.degree + γ.degree = β.degree
  | 0, β, hk => ⟨0, β, (zero_add β).symm, by simp [hk], by simp⟩
  | k + 1, β, hk => by
    by_cases hle : β.degree ≤ s
    · exact ⟨0, β, (zero_add β).symm, by simp [min_eq_left hle], by simp⟩
    · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
      let β' : MultiIndex d := β - Pi.single i 1
      have hβ_eq : β' + Pi.single i 1 = β := sub_single_add_single hi
      have hβ_deg : β.degree = β'.degree + 1 := by
        rw [← hβ_eq, degree_add_eq, degree_single_one]
      have hβ'_deg : β'.degree = k := by omega
      obtain ⟨δ', γ, hsplit, hγdeg, hsum⟩ := partialDerivAlpha_split s k β' hβ'_deg
      refine ⟨δ' + Pi.single i 1, γ, ?_, ?_, ?_⟩
      · rw [← hβ_eq, hsplit, add_right_comm]
      · have hs1 : s ≤ β'.degree := by omega
        rw [hγdeg, min_eq_right hs1, min_eq_right (le_of_not_ge hle)]
      · rw [degree_add_eq, degree_single_one]; omega

private lemma smulRight_eq_sum_proj {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : Euc n →L[ℝ] ℝ) (w : F) :
    φ.smulRight w = ∑ i : Fin n,
      (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
        (φ (EuclideanSpace.single i 1) • w) := by
  ext v
  simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_sum, Finset.sum_apply]
  calc
    φ v • w = φ (∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) • w := by
        rw [← euc_eq_sum_single v]
    _ = (∑ i : Fin n, v.ofLp i * φ (EuclideanSpace.single i 1)) • w := by
        congr 1; simp [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i : Fin n, (v.ofLp i * φ (EuclideanSpace.single i 1)) • w := Finset.sum_smul
    _ = ∑ i : Fin n, v.ofLp i • (φ (EuclideanSpace.single i 1) • w) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]
    _ = ∑ i : Fin n, ((ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
          (φ (EuclideanSpace.single i 1) • w)) v := by
        refine Finset.sum_congr rfl fun i _ ↦ rfl

/-- Multi-index derivatives preserve support containment in `closedBall 0 R`. -/
theorem support_partialDerivAlpha_subset {n : ℕ} {R : ℝ} :
    ∀ (k : ℕ) (α : MultiIndex n), α.degree = k → ∀ {ρ : Euc n → ℝ},
      Function.support ρ ⊆ Metric.closedBall 0 R →
      Function.support (α.partialDerivAlpha ρ) ⊆ Metric.closedBall 0 R
  | 0, α, hk, ρ, hsupp => by
    have hα0 := multiIndex_eq_zero_of_degree_eq_zero hk
    subst hα0
    have h0 : MultiIndex.partialDerivAlpha 0 ρ = ρ := funext (MultiIndex.partialDerivAlpha_zero ρ)
    rw [h0]
    exact hsupp
  | _ + 1, α, _hk, ρ, hsupp => fun v hv ↦ by
    by_contra hnot; apply hv
    rw [MultiIndex.partialDerivAlpha_congr_nhds α
      (eventuallyEq_zero_of_support_subset_closedBall hsupp hnot)]
    simp

/-! ### Nonnegative Mollifiers and Vanishing-Moment Smoothing Kernels -/

/-- A smooth, even, compactly supported, unit-mass nonnegative mollifier on `ℝⁿ`. -/
structure NonnegMollifier (n : ℕ) where
  /-- Underlying radial bump mollifier function on `ℝⁿ`. -/
  fn : Euc n → ℝ
  smooth : ∀ k : ℕ, ContDiff ℝ (k : ℕ) fn
  nonneg : ∀ y : Euc n, 0 ≤ fn y
  support_subset : Function.support fn ⊆ Metric.closedBall 0 1
  integral_eq_one : ∫ y : Euc n, fn y = 1
  even_symm : ∀ y : Euc n, fn (-y) = fn y

private lemma contDiffBump_integral_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasureTheory.Measure.IsOpenPosMeasure (volume : Measure E)]
    (φ : ContDiffBump (0 : E)) :
    0 < ∫ y : E, (φ y : ℝ) := by
  have hsupp : Function.support (⇑φ : E → ℝ) ⊆ Metric.closedBall 0 φ.rOut := by
    rw [φ.support_eq]
    exact Metric.ball_subset_closedBall
  have hint : Integrable (⇑φ : E → ℝ) :=
    φ.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 φ.rOut) hsupp)
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg φ.nonneg' hint, φ.support_eq]
  exact Metric.measure_ball_pos volume 0 (φ.rIn_pos.trans φ.rIn_lt_rOut)

/-- Every Euclidean dimension `n` admits a nonnegative unit-mass smooth mollifier. -/
theorem exists_nonnegMollifier (n : ℕ) : Nonempty (NonnegMollifier n) := by
  let φ : ContDiffBump (0 : Euc n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hpos : 0 < ∫ y : Euc n, (φ y : ℝ) := contDiffBump_integral_pos φ
  let c : ℝ := ∫ y : Euc n, (φ y : ℝ)
  refine ⟨⟨fun y ↦ c⁻¹ * φ y, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    have hcd : ContDiff ℝ ((k : ℕ∞) : WithTop ℕ∞) (⇑φ) :=
      (φ.contDiff (n := (⊤ : ℕ∞))).of_le (WithTop.coe_le_coe.mpr le_top)
    exact (hcd : ContDiff ℝ (k : ℕ) (⇑φ)).const_smul c⁻¹
  · exact fun y ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (φ.nonneg' y)
  · intro y hy
    have hφy : φ y ≠ 0 := fun h0 ↦ hy (by dsimp; rw [h0, mul_zero])
    exact Metric.ball_subset_closedBall
      (by simpa only [φ.support_eq] using Function.mem_support.mpr hφy)
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  · exact fun y ↦ by simp [φ.neg y]

/-- A smooth, even, unit-mass smoothing kernel on `ℝⁿ` supported in the unit ball with vanishing
polynomial moments of orders `1 ≤ |α| ≤ r` (`GGKTZ_revised.tex:1438-1444`). -/
structure SmoothingKernel (n r : ℕ) where
  /-- Underlying compactly supported kernel function on `ℝⁿ`. -/
  fn : Euc n → ℝ
  smooth : ∀ k : ℕ, ContDiff ℝ (k : ℕ) fn
  support_subset : Function.support fn ⊆ Metric.closedBall 0 1
  integral_eq_one : ∫ y : Euc n, fn y = 1
  even_symm : ∀ y : Euc n, fn (-y) = fn y
  vanishing_moments : ∀ α : MultiIndex n, 1 ≤ α.degree → α.degree ≤ r →
    ∫ y : Euc n, MultiIndex.monomial y.ofLp α * fn y = 0

/-- Any nonnegative mollifier is an order-`0` `SmoothingKernel`. -/
def NonnegMollifier.toSmoothingKernel {n : ℕ} (φ : NonnegMollifier n) : SmoothingKernel n 0 where
  fn := φ.fn
  smooth := φ.smooth
  support_subset := φ.support_subset
  integral_eq_one := φ.integral_eq_one
  even_symm := φ.even_symm
  vanishing_moments _ h1 h0 := absurd (h1.trans h0) (by decide)

@[simp]
theorem NonnegMollifier.toSmoothingKernel_fn {n : ℕ} (φ : NonnegMollifier n) :
    φ.toSmoothingKernel.fn = φ.fn := by
  rw [toSmoothingKernel]

private lemma exists_oneD_moment_kernel (r : ℕ) :
    ∃ χ : ℝ → ℝ,
      (∀ k : ℕ, ContDiff ℝ (k : ℕ) χ) ∧
      (Function.support χ ⊆ Metric.closedBall 0 1) ∧
      (∫ y : ℝ, χ y = 1) ∧
      (∀ y : ℝ, χ (-y) = χ y) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ r → ∫ y : ℝ, y ^ k * χ y = 0) := by
  let φ₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hpos : 0 < ∫ z : ℝ, (φ₀ z : ℝ) := contDiffBump_integral_pos φ₀
  let c₀ : ℝ := ∫ z : ℝ, (φ₀ z : ℝ)
  let ψ : ℝ → ℝ := fun y ↦ c₀⁻¹ * φ₀ y
  have hψ_cd : ∀ k : ℕ, ContDiff ℝ (k : ℕ) ψ := fun k ↦ by
    have hcd : ContDiff ℝ ((k : ℕ∞) : WithTop ℕ∞) (⇑φ₀) :=
      (φ₀.contDiff (n := (⊤ : ℕ∞))).of_le (WithTop.coe_le_coe.mpr le_top)
    exact (hcd : ContDiff ℝ (k : ℕ) (⇑φ₀)).const_smul c₀⁻¹
  have hψ_int : ∫ y : ℝ, ψ y = 1 := by
    dsimp [ψ]; rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
  have hψ_supp : Function.support ψ ⊆ Metric.closedBall 0 1 := by
    intro y hy
    have h0 : φ₀ y ≠ 0 := fun h ↦ hy (by dsimp [ψ]; rw [h, mul_zero])
    exact Metric.ball_subset_closedBall
      (by simpa only [φ₀.support_eq] using Function.mem_support.mpr h0)
  let s : Finset ℕ := Finset.range (r + 1)
  let v : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  have hv_inj : Set.InjOn v (s : Set ℕ) := fun a _ b _ hab ↦ by
    dsimp [v] at hab
    exact Nat.cast_injective (add_right_cancel (inv_inj.mp hab))
  let w : ℕ → ℝ := fun j ↦ Polynomial.eval 0 (Lagrange.basis s v j)
  have hw_moment : ∀ k : ℕ, k ≤ r →
      ∑ j ∈ s, w j * (v j) ^ k = if k = 0 then 1 else 0 := fun k hk ↦ by
    have hdeg : (Polynomial.X ^ k : Polynomial ℝ).degree < (s.card : WithBot ℕ) := by
      calc
        (Polynomial.X ^ k : Polynomial ℝ).degree ≤ (k : WithBot ℕ) := Polynomial.degree_X_pow_le k
        _ < ((r + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_of_le hk
        _ = (s.card : WithBot ℕ) := by simp [s]
    have hev := congr_arg (Polynomial.eval (0 : ℝ)) (Lagrange.eq_interpolate hv_inj hdeg)
    rw [Lagrange.interpolate_apply] at hev
    change Polynomial.eval (0 : ℝ) (Polynomial.X ^ k) =
        (Polynomial.evalRingHom (0 : ℝ))
          (∑ j ∈ s, Polynomial.C (Polynomial.eval (v j) (Polynomial.X ^ k)) *
            Lagrange.basis s v j) at hev
    rw [map_sum (Polynomial.evalRingHom (0 : ℝ))] at hev
    have hleft : Polynomial.eval (0 : ℝ) (Polynomial.X ^ k) = if k = 0 then 1 else 0 := by
      cases k <;> simp
    rw [hleft] at hev
    rw [hev]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, w]
    ring
  let χ : ℝ → ℝ := fun y ↦ ∑ j ∈ s, w j * (((j : ℝ) + 1) * ψ (((j : ℝ) + 1) * y))
  have hχ_cd : ∀ k : ℕ, ContDiff ℝ (k : ℕ) χ := fun k ↦ ContDiff.sum fun j _ ↦
    (((hψ_cd k).comp ((contDiff_const (c := (j : ℝ) + 1)).mul contDiff_id)).const_smul
      ((j : ℝ) + 1)).const_smul (w j)
  have hscale_supp : ∀ j : ℕ, ∀ y : ℝ, ψ (((j : ℝ) + 1) * y) ≠ 0 →
      y ∈ Metric.closedBall (0 : ℝ) 1 := fun j y hnz ↦ by
    have hmem := hψ_supp (Function.mem_support.mpr hnz)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul] at hmem
    have h1a : (1 : ℝ) ≤ |(j : ℝ) + 1| := by
      rw [abs_of_pos (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have habs_y : |y| ≤ |(j : ℝ) + 1| * |y| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1a (abs_nonneg y)
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using habs_y.trans hmem
  have hχ_supp : Function.support χ ⊆ Metric.closedBall 0 1 := fun y hy ↦ by
    by_contra hnout
    apply hy
    exact Finset.sum_eq_zero fun j _ ↦ by
      have h0 : ψ (((j : ℝ) + 1) * y) = 0 := by
        by_contra hnz; exact hnout (hscale_supp j y hnz)
      simp [h0]
  have hχ_even : ∀ y : ℝ, χ (-y) = χ y := fun y ↦ Finset.sum_congr rfl fun j _ ↦ by
    have hev : ψ (-(((j : ℝ) + 1) * y)) = ψ (((j : ℝ) + 1) * y) := by simp [ψ, φ₀.neg]
    simp [mul_neg, hev]
  have hχ_mom_all : ∀ k : ℕ, k ≤ r → ∫ y : ℝ, y ^ k * χ y = if k = 0 then 1 else 0 := by
    intro k hk
    have hterm_int : ∀ j ∈ s, Integrable (fun y : ℝ ↦ y ^ k * (w j * (((j : ℝ) + 1) *
        ψ (((j : ℝ) + 1) * y)))) := fun j _ ↦
      Continuous.integrable_of_hasCompactSupport
        ((continuous_id.pow k).mul (continuous_const.mul (continuous_const.mul
          ((hψ_cd 0).continuous.comp (continuous_const.mul continuous_id)))))
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun y hy ↦
          hscale_supp j y fun h0 ↦ hy (by dsimp; rw [h0, mul_zero, mul_zero, mul_zero]))
    have hfun_eq : (fun y : ℝ ↦ y ^ k * χ y) = fun y ↦ ∑ j ∈ s,
        y ^ k * (w j * (((j : ℝ) + 1) * ψ (((j : ℝ) + 1) * y))) := by
      ext y; dsimp [χ]; rw [Finset.mul_sum]
    rw [hfun_eq, MeasureTheory.integral_finsetSum s hterm_int]
    have hterm_eval : ∀ j ∈ s,
        (∫ y : ℝ, y ^ k * (w j * (((j : ℝ) + 1) * ψ (((j : ℝ) + 1) * y)))) =
          (w j * (v j) ^ k) * ∫ u : ℝ, u ^ k * ψ u := fun j _ ↦ by
      let a : ℝ := (j : ℝ) + 1
      have ha : 0 < a := by positivity
      have hfactor : (fun y : ℝ ↦ y ^ k * (w j * (a * ψ (a * y)))) =
          fun y ↦ (w j * a) * ((a⁻¹ * (a * y)) ^ k * ψ (a * y)) := by
        ext y; rw [inv_mul_cancel_left₀ ha.ne']; ring
      rw [hfactor, integral_const_mul]
      have hsub := Measure.integral_comp_mul_left (fun u : ℝ ↦ (a⁻¹ * u) ^ k * ψ u) a
      change (w j * a) * (∫ y : ℝ, (a⁻¹ * (a * y)) ^ k * ψ (a * y)) = _
      rw [hsub, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
      have hu : (fun u : ℝ ↦ (a⁻¹ * u) ^ k * ψ u) = fun u ↦ (a⁻¹ ^ k) * (u ^ k * ψ u) := by
        ext u; ring
      rw [hu, integral_const_mul]; dsimp [v, a]; field_simp [ha.ne']
    rw [Finset.sum_congr rfl hterm_eval, ← Finset.sum_mul, hw_moment k hk]
    split_ifs with hk0
    · subst hk0; simp [hψ_int]
    · simp
  refine ⟨χ, hχ_cd, hχ_supp, ?_, hχ_even, fun k hk1 hkr ↦ ?_⟩
  · simpa only [pow_zero, one_mul, ite_true] using hχ_mom_all 0 (Nat.zero_le r)
  · have hne : k ≠ 0 := by omega
    simpa only [hne, ite_false] using hχ_mom_all k hkr

/-- In every dimension `n` and order `r`, there exists a `SmoothingKernel n r`. -/
theorem exists_smoothingKernel (n r : ℕ) : Nonempty (SmoothingKernel n r) := by
  obtain ⟨χ, hχ_cd, hχ_supp, hχ_int, hχ_even, hχ_mom⟩ := exists_oneD_moment_kernel r
  let c : ℝ := (n : ℝ) + 1
  have hc_pos : 0 < c := by positivity
  let Kfn : Euc n → ℝ := fun y ↦ c ^ n * ∏ i : Fin n, χ (c * y.ofLp i)
  have hK_cd : ∀ k : ℕ, ContDiff ℝ (k : ℕ) Kfn := fun k ↦ by
    have hproj_cd : ∀ i : Fin n, ContDiff ℝ (k : ℕ) (fun y : Euc n ↦ y.ofLp i) := fun i ↦ by
      have h : (fun y : Euc n ↦ y.ofLp i) =
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) := rfl
      rw [h]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ).contDiff
    exact (contDiff_finset_prod Finset.univ
      (fun (i : Fin n) (y : Euc n) ↦ χ (c * y.ofLp i)) fun i _ ↦
      (hχ_cd k).comp ((contDiff_const (c := c)).mul (hproj_cd i))).const_smul (c ^ n)
  have hK_supp : Function.support Kfn ⊆ Metric.closedBall 0 1 := fun y hy ↦ by
    have hprod_nz : ∏ i : Fin n, χ (c * y.ofLp i) ≠ 0 := fun h0 ↦ hy (by simp [Kfn, h0])
    have hcoord : ∀ i : Fin n, ‖y.ofLp i‖ ≤ c⁻¹ := fun i ↦ by
      have hnz : χ (c * y.ofLp i) ≠ 0 :=
        fun h0 ↦ hprod_nz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
      have hmem := hχ_supp (Function.mem_support.mpr hnz)
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_pos hc_pos] at hmem
      rw [Real.norm_eq_abs]
      calc
        |y.ofLp i| = c⁻¹ * (c * |y.ofLp i|) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
        _ ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hc_pos.le)
        _ = c⁻¹ := mul_one _
    have hsq : ‖y‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum fun i _ ↦ sq_le_sq'
        (by linarith [norm_nonneg (y.ofLp i), hcoord i]) (hcoord i)).trans ?_
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_pow]
      rw [← div_eq_mul_inv, div_le_one (pow_pos hc_pos 2)]
      dsimp [c]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact by simpa only [Metric.mem_closedBall, dist_zero_right] using
      (by nlinarith [norm_nonneg y] : ‖y‖ ≤ 1)
  have hK_even : ∀ y : Euc n, Kfn (-y) = Kfn y := fun y ↦ by
    dsimp [Kfn]; congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by
      change χ (c * (-y.ofLp i)) = χ (c * y.ofLp i)
      simp [mul_neg, hχ_even]
  have hK_mom : ∀ α : MultiIndex n, α.degree ≤ r →
      ∫ y : Euc n, MultiIndex.monomial y.ofLp α * Kfn y = if α.degree = 0 then 1 else 0 := by
    intro α hα
    let g : Euc n → ℝ := fun z ↦
      (c⁻¹) ^ α.degree * MultiIndex.monomial z.ofLp α * ∏ i : Fin n, χ (z.ofLp i)
    have hsub_eq : (fun y : Euc n ↦ MultiIndex.monomial y.ofLp α * Kfn y) =
        fun y ↦ c ^ n * g (c • y) := by
      ext y; dsimp [Kfn, g]
      have hmon : MultiIndex.monomial (c • y.ofLp) α =
          c ^ α.degree * MultiIndex.monomial y.ofLp α :=
        MultiIndex.monomial_smul c y.ofLp α
      rw [hmon]
      have hcpow : (c⁻¹) ^ α.degree * c ^ α.degree = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hc_pos.ne', one_pow]
      rw [← mul_assoc (c⁻¹ ^ α.degree), hcpow, one_mul]; ring
    rw [hsub_eq, integral_const_mul]
    have hsmul := Measure.integral_comp_smul (volume : Measure (Euc n)) g c
    change c ^ n * (∫ y : Euc n, g (c • y)) = _
    rw [hsmul, finrank_euclideanSpace_fin, smul_eq_mul,
      abs_of_pos (inv_pos.mpr (pow_pos hc_pos n)), ← mul_assoc,
      mul_inv_cancel₀ (pow_pos hc_pos n).ne', one_mul]
    have hg_factor : (∫ z : Euc n, g z) = (c⁻¹) ^ α.degree *
        ∫ z : Euc n, MultiIndex.monomial z.ofLp α * ∏ i : Fin n, χ (z.ofLp i) := by
      dsimp [g]
      have hre : (fun z : Euc n ↦ (c⁻¹) ^ α.degree * MultiIndex.monomial z.ofLp α *
          ∏ i : Fin n, χ (z.ofLp i)) = fun z ↦ (c⁻¹) ^ α.degree *
          (MultiIndex.monomial z.ofLp α * ∏ i : Fin n, χ (z.ofLp i)) := by
        ext z; ring
      rw [hre, integral_const_mul]
    rw [hg_factor]
    have hproj0 : ∀ i : Fin n, ContDiff ℝ (0 : ℕ) (fun z : Euc n ↦ z.ofLp i) := fun i ↦ by
      have h : (fun z : Euc n ↦ z.ofLp i) =
          ⇑(EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) := rfl
      rw [h]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ).contDiff
    have hcont_m : Continuous (fun z : Euc n ↦
        MultiIndex.monomial z.ofLp α * ∏ i : Fin n, χ (z.ofLp i)) :=
      ((MultiIndex.contDiff_monomial_euclideanSpace (𝕜 := ℝ)
          (n := ((0 : ℕ) : WithTop ℕ∞)) α).mul
        (contDiff_finset_prod Finset.univ (fun (i : Fin n) (z : Euc n) ↦ χ (z.ofLp i))
          fun i _ ↦ (hχ_cd 0).comp (hproj0 i))).continuous
    have hmap : ∫ z : Euc n, MultiIndex.monomial z.ofLp α * ∏ i : Fin n, χ (z.ofLp i) =
        ∫ x : Fin n → ℝ, ∏ i : Fin n, x i ^ (α i) * χ (x i) := by
      conv_lhs => rw [← (PiLp.volume_preserving_toLp (Fin n)).map_eq]
      rw [integral_map (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).aemeasurable
        hcont_m.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change (∏ i : Fin n, (x i) ^ (α i)) * ∏ i : Fin n, χ (x i) = _
      rw [← Finset.prod_mul_distrib]
    rw [hmap]
    have hprod_int : (∫ x : Fin n → ℝ, ∏ i : Fin n, x i ^ (α i) * χ (x i)) =
        ∏ i : Fin n, ∫ t : ℝ, t ^ (α i) * χ t := by
      change (∫ x : Fin n → ℝ, ∏ i : Fin n, x i ^ (α i) * χ (x i)
        ∂(Measure.pi fun _ : Fin n ↦ volume)) = _
      exact MeasureTheory.integral_fintype_prod_eq_prod (fun i t ↦ t ^ (α i) * χ t)
    rw [hprod_int]
    by_cases h0 : α.degree = 0
    · simp only [h0, ↓reduceIte]
      have hcoord0 : ∀ i : Fin n, α i = 0 := fun i ↦ Nat.eq_zero_of_le_zero <|
        (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq h0
      have hprod1 : ∏ i : Fin n, ∫ t : ℝ, t ^ (α i) * χ t = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [hcoord0 i, hχ_int]
      simp [hprod1]
    · simp only [h0, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ := le_of_exists_pos (Nat.pos_of_ne_zero h0)
      have hi₀_le : α i₀ ≤ r :=
        (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀)).trans hα
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hχ_mom (α i₀) hi₀ hi₀_le), mul_zero]
  refine ⟨⟨Kfn, hK_cd, hK_supp, ?_, hK_even, fun α h1 hα ↦ ?_⟩⟩
  · simpa only [MultiIndex.monomial_zero_right, one_mul, MultiIndex.degree_zero, ite_true] using
      hK_mom 0 (by rw [MultiIndex.degree_zero]; exact Nat.zero_le r)
  · have hne : α.degree ≠ 0 := by omega
    simpa only [hne, ite_false] using hK_mom α hα

/-! ### Smoothing Operator, Rescaled Kernel, and Derivative Identities -/

/-- Spatial convolution smoothing operator `(S_θ w)(x, t) = ∫ ρ(y) w(x - θ⁻¹ y, t) dy`
(`GGKTZ_revised.tex:1453-1458`). -/
@[expose] def smoothOp {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : SmoothingKernel n r) (θ : ℝ) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) : F :=
  ∫ y : Euc n, K.fn y • w (x - θ⁻¹ • y) t

theorem smoothOp_def {n r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : SmoothingKernel n r) (θ : ℝ) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) :
    smoothOp K θ w x t = ∫ y : Euc n, K.fn y • w (x - θ⁻¹ • y) t :=
  rfl

/-- Rescaled smoothing kernel `ρ_θ(v) = θⁿ ρ(θ v)` (`GGKTZ_revised.tex:1454`). -/
@[expose] def rescaledKernel {n r : ℕ} (K : SmoothingKernel n r) (θ : ℝ) (v : Euc n) : ℝ :=
  θ ^ n * K.fn (θ • v)

theorem rescaledKernel_def {n r : ℕ} (K : SmoothingKernel n r) (θ : ℝ) (v : Euc n) :
    rescaledKernel K θ v = θ ^ n * K.fn (θ • v) :=
  rfl

private def convKer {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Euc n → ℝ) (g : Euc n → F) (x : Euc n) : F :=
  ∫ z : Euc n, ρ (x - z) • g z

private lemma smoothKer_eq_convKer {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ : Euc n → ℝ) {θ : ℝ} (hθ : 0 < θ) (g : Euc n → F) (x : Euc n) :
    (∫ y : Euc n, ρ y • g (x - θ⁻¹ • y)) = convKer (fun v ↦ θ ^ n * ρ (θ • v)) g x := by
  dsimp [convKer]
  have hshift : (∫ z : Euc n, (θ ^ n * ρ (θ • (x - z))) • g z) =
      ∫ v : Euc n, (θ ^ n * ρ (θ • v)) • g (x - v) := by
    have hs := MeasureTheory.integral_sub_left_eq_self
      (fun w : Euc n ↦ (θ ^ n * ρ (θ • w)) • g (x - w)) volume x
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans hs
    rw [sub_sub_cancel]
  rw [hshift]
  have hsmul_pull : (fun v : Euc n ↦ (θ ^ n * ρ (θ • v)) • g (x - v)) =
      fun v ↦ θ ^ n • (ρ (θ • v) • g (x - θ⁻¹ • (θ • v))) := by
    ext v
    have hv : θ⁻¹ • (θ • v) = v := by
      rw [smul_smul, inv_mul_cancel₀ hθ.ne', one_smul]
    rw [hv, smul_smul]
  rw [hsmul_pull, integral_smul]
  have hcomp := Measure.integral_comp_smul (volume : Measure (Euc n))
    (fun y : Euc n ↦ ρ y • g (x - θ⁻¹ • y)) θ
  change ∫ y : Euc n, ρ y • g (x - θ⁻¹ • y) = θ ^ n • ∫ v : Euc n, _
  rw [hcomp, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hθ n)), smul_smul,
    mul_inv_cancel₀ (pow_pos hθ n).ne', one_smul]

private lemma fderiv_eq_zero_of_notMem_support_ball {n : ℕ} {ρ : Euc n → ℝ} {R : ℝ}
    (hsupp : Function.support ρ ⊆ Metric.closedBall 0 R) {x₀ x z : Euc n}
    (hx : x ∈ Metric.ball x₀ 1) (hz : z ∉ Metric.closedBall x₀ (R + 1)) :
    ρ (x - z) = 0 ∧ fderiv ℝ ρ (x - z) = 0 := by
  have hx0 : dist x x₀ < 1 := Metric.mem_ball.mp hx
  have hz0 : R + 1 < dist z x₀ := by simpa only [Metric.mem_closedBall, not_le] using hz
  have hdist : R < ‖x - z‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle z x x₀, dist_comm z x, hx0, hz0]
  have hnot : x - z ∉ Metric.closedBall (0 : Euc n) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hdist
  have hρ0 : ρ (x - z) = 0 := by by_contra hnz; exact hnot (hsupp (Function.mem_support.mpr hnz))
  have hev := eventuallyEq_zero_of_support_subset_closedBall hsupp hnot
  have hf0 : fderiv ℝ ρ (x - z) = 0 := by
    rw [hev.fderiv_eq]
    change fderiv ℝ (fun _ : Euc n ↦ (0 : ℝ)) (x - z) = 0
    simp
  exact ⟨hρ0, hf0⟩

private lemma convKer_integrable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : Euc n → ℝ} (hρ : Continuous ρ) {R : ℝ}
    (hsupp : Function.support ρ ⊆ Metric.closedBall 0 R)
    {g : Euc n → F} (hg_cont : Continuous g) (x : Euc n) :
    Integrable (fun z : Euc n ↦ ρ (x - z) • g z) :=
  integrable_of_continuous_support_closedBall
    ((hρ.comp (continuous_const.sub continuous_id)).smul hg_cont) fun z hz ↦ by
      have hnz : ρ (x - z) ≠ 0 := fun h0 ↦ hz (by dsimp; rw [h0, zero_smul])
      have hmem := hsupp (Function.mem_support.mpr hnz)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact hmem

private lemma support_partialDeriv_subset {n : ℕ} {ρ : Euc n → ℝ} {R : ℝ}
    (hsupp : Function.support ρ ⊆ Metric.closedBall 0 R) (i : Fin n) :
    Function.support (PaperLib.Analysis.PDE.partialDeriv i ρ) ⊆ Metric.closedBall 0 R := by
  intro v hv
  by_contra hnot
  apply hv
  have hf0 : fderiv ℝ ρ v = 0 := by
    rw [(eventuallyEq_zero_of_support_subset_closedBall hsupp hnot).fderiv_eq]
    change fderiv ℝ (fun _ : Euc n ↦ (0 : ℝ)) v = 0
    simp
  simp [PaperLib.Analysis.PDE.partialDeriv_def, hf0]

private lemma integrable_indicator_const_closedBall {n : ℕ} (x₀ : Euc n) (R M : ℝ) :
    Integrable ((Metric.closedBall x₀ R).indicator fun _ ↦ M) :=
  (integrableOn_const (C := M) (isCompact_closedBall x₀ R).measure_lt_top.ne
    eNorm_lt_top.ne).integrable_indicator measurableSet_closedBall

private lemma norm_smulRight_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E →L[ℝ] ℝ) (w : F) :
    ‖φ.smulRight w‖ ≤ ‖φ‖ * ‖w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun v ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc
    |φ v| * ‖w‖ ≤ (‖φ‖ * ‖v‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using φ.le_opNorm v)
          (norm_nonneg w)
    _ = ‖φ‖ * ‖w‖ * ‖v‖ := by ring

private lemma hasFDerivAt_convKer {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : Euc n → ℝ} (hρ : ContDiff ℝ (1 : ℕ) ρ) {R M₀ : ℝ} (_hM₀ : 0 ≤ M₀)
    (hsupp : Function.support ρ ⊆ Metric.closedBall 0 R)
    {g : Euc n → F} (hg_cont : Continuous g) (hg_bd : ∀ z : Euc n, ‖g z‖ ≤ M₀) (x₀ : Euc n) :
    HasFDerivAt (convKer ρ g)
      (∑ i : Fin n, (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
        (convKer (PaperLib.Analysis.PDE.partialDeriv i ρ) g x₀)) x₀ := by
  have hρ_fd_cont : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv one_ne_zero
  obtain ⟨C₁, hC₁_mem⟩ := (isCompact_closedBall (0 : Euc n) R).exists_bound_of_continuousOn
    hρ_fd_cont.continuousOn
  let C : ℝ := max C₁ 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hfd_bd : ∀ v : Euc n, ‖fderiv ℝ ρ v‖ ≤ C := fun v ↦ by
    by_cases hv : v ∈ Metric.closedBall (0 : Euc n) R
    · exact (hC₁_mem v hv).trans (le_max_left _ _)
    · have hf0 : fderiv ℝ ρ v = 0 := by
        rw [(eventuallyEq_zero_of_support_subset_closedBall hsupp hv).fderiv_eq]
        change fderiv ℝ (fun _ : Euc n ↦ (0 : ℝ)) v = 0
        simp
      simp [hf0, hC0]
  let Ff : Euc n → Euc n → F := fun x z ↦ ρ (x - z) • g z
  let F' : Euc n → Euc n → (Euc n →L[ℝ] F) := fun x z ↦ (fderiv ℝ ρ (x - z)).smulRight (g z)
  let bound : Euc n → ℝ := (Metric.closedBall x₀ (R + 1)).indicator fun _ ↦ C * M₀
  have hbound_int : Integrable bound := integrable_indicator_const_closedBall x₀ (R + 1) (C * M₀)
  have hF_meas : ∀ᶠ x in nhds x₀, AEStronglyMeasurable (Ff x) volume :=
    Filter.Eventually.of_forall fun x ↦
      (convKer_integrable hρ.continuous hsupp hg_cont x).aestronglyMeasurable
  have hF_int : Integrable (Ff x₀) volume := convKer_integrable hρ.continuous hsupp hg_cont x₀
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    ((ContinuousLinearMap.smulRightL ℝ (Euc n) F).continuous₂.comp₂
      (hρ_fd_cont.comp (continuous_const.sub continuous_id)) hg_cont).aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, ∀ x ∈ Metric.ball x₀ 1, ‖F' x z‖ ≤ bound z :=
    ae_of_all _ fun z x hx ↦ by
      dsimp only [bound]
      by_cases hz : z ∈ Metric.closedBall x₀ (R + 1)
      · rw [Set.indicator_of_mem hz]
        exact (norm_smulRight_le _ _).trans
          (mul_le_mul (hfd_bd (x - z)) (hg_bd z) (norm_nonneg _) hC0)
      · rw [Set.indicator_of_notMem hz]
        have hf0 := (fderiv_eq_zero_of_notMem_support_ball hsupp hx hz).2
        have hsm0 : (0 : Euc n →L[ℝ] ℝ).smulRight (g z) = 0 := by ext v; simp
        dsimp only [F']; rw [hf0, hsm0, norm_zero]
  have h_diff : ∀ᵐ z ∂volume, ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun y ↦ Ff y z) (F' x z) x := ae_of_all _ fun z x _hx ↦ by
    have hfd := (hρ.differentiable one_ne_zero (x - z)).hasFDerivAt
    have hlin : HasFDerivAt (fun y : Euc n ↦ y - z) (ContinuousLinearMap.id ℝ (Euc n)) x :=
      (hasFDerivAt_id x).sub_const z
    have hρ_at : HasFDerivAt (fun y : Euc n ↦ ρ (y - z)) (fderiv ℝ ρ (x - z)) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hfd.comp x hlin
    exact hρ_at.smul_const (g z)
  have hhas := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hsum_eq : (∫ z : Euc n, F' x₀ z) = ∑ i : Fin n,
      (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
        (convKer (PaperLib.Analysis.PDE.partialDeriv i ρ) g x₀) := by
    have hpt : F' x₀ = fun z ↦ ∑ i : Fin n,
        (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
          (PaperLib.Analysis.PDE.partialDeriv i ρ (x₀ - z) • g z) := by
      ext z v
      exact congr_fun (congr_arg (fun L : Euc n →L[ℝ] F ↦ (L : Euc n → F))
        (smulRight_eq_sum_proj (fderiv ℝ ρ (x₀ - z)) (g z))) v
    rw [hpt]
    have hsupp_pd := support_partialDeriv_subset hsupp
    have hpd_cd : ∀ i : Fin n, Continuous (PaperLib.Analysis.PDE.partialDeriv i ρ) := fun i ↦
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv (m := (0 : WithTop ℕ∞))
        hρ (by simp) i).continuous
    have hterm_int : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun z : Euc n ↦
        (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
          (PaperLib.Analysis.PDE.partialDeriv i ρ (x₀ - z) • g z)) := fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i)).integrable_comp
        (convKer_integrable (hpd_cd i) (hsupp_pd i) hg_cont x₀)
    rw [MeasureTheory.integral_finsetSum Finset.univ hterm_int]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (ContinuousLinearMap.smulRightL ℝ (Euc n) F
      (EuclideanSpace.proj i)).integral_comp_comm
      (convKer_integrable (hpd_cd i) (hsupp_pd i) hg_cont x₀)
  change HasFDerivAt (convKer ρ g) (∫ z : Euc n, F' x₀ z) x₀ at hhas
  rwa [hsum_eq] at hhas

private lemma contDiff_convKer {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    ∀ (k : ℕ) {ρ : Euc n → ℝ}, ContDiff ℝ (k : ℕ) ρ → ∀ {R M₀ : ℝ},
      0 ≤ M₀ → Function.support ρ ⊆ Metric.closedBall 0 R →
      ∀ {g : Euc n → F}, Continuous g → (∀ z, ‖g z‖ ≤ M₀) →
      ContDiff ℝ (k : ℕ) (convKer ρ g)
  | 0, ρ, hρ, R, M₀, hM₀, hsupp, g, hg_cont, hg_bd => by
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro x₀
    have hρ_cont : Continuous ρ := by rw [Nat.cast_zero, contDiff_zero] at hρ; exact hρ
    obtain ⟨C, hC_mem⟩ := (isCompact_closedBall (0 : Euc n) R).exists_bound_of_continuousOn
      hρ_cont.continuousOn
    let C₀ : ℝ := max C 0
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    have hρ_bd : ∀ v : Euc n, |ρ v| ≤ C₀ := fun v ↦ by
      by_cases hv : v ∈ Metric.closedBall (0 : Euc n) R
      · exact (hC_mem v hv).trans (le_max_left _ _)
      · have h0 : ρ v = 0 := by by_contra hnz; exact hv (hsupp (Function.mem_support.mpr hnz))
        simp [h0, hC₀]
    let bound : Euc n → ℝ := (Metric.closedBall x₀ (R + 1)).indicator fun _ ↦ C₀ * M₀
    have hbound_int : Integrable bound := integrable_indicator_const_closedBall x₀ (R + 1) (C₀ * M₀)
    refine MeasureTheory.continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · exact Filter.Eventually.of_forall fun x ↦
        (convKer_integrable hρ_cont hsupp hg_cont x).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
      refine ae_of_all _ fun z ↦ ?_
      dsimp only [bound]
      by_cases hz : z ∈ Metric.closedBall x₀ (R + 1)
      · rw [Set.indicator_of_mem hz, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hρ_bd (x - z)) (hg_bd z) (norm_nonneg _) hC₀
      · rw [Set.indicator_of_notMem hz]
        have h0 := (fderiv_eq_zero_of_notMem_support_ball hsupp hx hz).1
        rw [h0, zero_smul, norm_zero]
    · exact ae_of_all _ fun z ↦
        ((hρ_cont.comp (continuous_id.sub continuous_const)).smul continuous_const).continuousAt
  | k + 1, ρ, hρ, R, M₀, hM₀, hsupp, g, hg_cont, hg_bd => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    have hρ1 : ContDiff ℝ (1 : ℕ) ρ := hρ.of_le (Nat.cast_le.mpr (by omega))
    have hdiff : Differentiable ℝ (convKer ρ g) := fun x₀ ↦
      (hasFDerivAt_convKer hρ1 hM₀ hsupp hg_cont hg_bd x₀).differentiableAt
    have hfd_eq : fderiv ℝ (convKer ρ g) = fun x₀ ↦ ∑ i : Fin n,
        (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
          (convKer (PaperLib.Analysis.PDE.partialDeriv i ρ) g x₀) := by
      ext x₀ v; rw [(hasFDerivAt_convKer hρ1 hM₀ hsupp hg_cont hg_bd x₀).fderiv]
    refine ⟨hdiff, fun hω ↦ absurd hω (by simp), ?_⟩
    rw [hfd_eq]
    refine ContDiff.sum fun i _ ↦ ?_
    have hpd_cd : ContDiff ℝ (k : ℕ) (PaperLib.Analysis.PDE.partialDeriv i ρ) :=
      PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ le_rfl i
    exact (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i)).contDiff.comp
      (contDiff_convKer k hpd_cd hM₀ (support_partialDeriv_subset hsupp i) hg_cont hg_bd)

private lemma partialDerivAlpha_convKer {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] :
    ∀ (k : ℕ) (α : MultiIndex n), α.degree = k → ∀ {ρ : Euc n → ℝ},
      ContDiff ℝ (k : ℕ) ρ → ∀ {R M₀ : ℝ}, 0 ≤ M₀ →
      Function.support ρ ⊆ Metric.closedBall 0 R →
      ∀ {g : Euc n → F}, Continuous g → (∀ z, ‖g z‖ ≤ M₀) → ∀ x : Euc n,
      α.partialDerivAlpha (convKer ρ g) x = convKer (α.partialDerivAlpha ρ) g x
  | 0, α, hk, ρ, _hρ, _R, _M₀, _hM₀, _hsupp, g, _hg_cont, _hg_bd, x => by
    have hα0 := multiIndex_eq_zero_of_degree_eq_zero hk
    subst hα0
    have h0 : MultiIndex.partialDerivAlpha 0 ρ = ρ := funext (MultiIndex.partialDerivAlpha_zero ρ)
    rw [h0, MultiIndex.partialDerivAlpha_zero]
  | k + 1, α, hk, ρ, hρ, R, M₀, hM₀, hsupp, g, hg_cont, hg_bd, x => by
    obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ α.degree)
    let α' : MultiIndex n := α - Pi.single i 1
    have hα_eq : α' + Pi.single i 1 = α := sub_single_add_single hi
    have hα_deg : α.degree = α'.degree + 1 := by rw [← hα_eq, degree_add_eq, degree_single_one]
    have hα'_deg : α'.degree = k := by omega
    have hconv_cd : ContDiff ℝ ((α'.degree + 1 : ℕ) : WithTop ℕ∞) (convKer ρ g) := by
      simpa only [hα'_deg] using contDiff_convKer (k + 1) hρ hM₀ hsupp hg_cont hg_bd
    have hρ1 : ContDiff ℝ (1 : ℕ) ρ := hρ.of_le (Nat.cast_le.mpr (by omega))
    have hpd_fun : PaperLib.Analysis.PDE.partialDeriv i (convKer ρ g) =
        convKer (PaperLib.Analysis.PDE.partialDeriv i ρ) g := by
      ext y
      rw [PaperLib.Analysis.PDE.partialDeriv_def]
      dsimp only
      rw [(hasFDerivAt_convKer hρ1 hM₀ hsupp hg_cont hg_bd y).fderiv]
      simp
    have hρ_cd_in : ContDiff ℝ ((α'.degree + 1 : ℕ) : WithTop ℕ∞) ρ := by
      simpa only [hα'_deg] using hρ
    have hpd_cd : ContDiff ℝ (k : ℕ) (PaperLib.Analysis.PDE.partialDeriv i ρ) :=
      PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ le_rfl i
    conv_lhs => rw [← hα_eq, MultiIndex.partialDerivAlpha_add_single_inner α' i hconv_cd.contDiffAt,
      hpd_fun]
    rw [partialDerivAlpha_convKer k α' hα'_deg hpd_cd hM₀
      (support_partialDeriv_subset hsupp i) hg_cont hg_bd x]
    have hcomm : (α' + Pi.single i 1).partialDerivAlpha ρ =
        α'.partialDerivAlpha (PaperLib.Analysis.PDE.partialDeriv i ρ) :=
      funext fun _z ↦ MultiIndex.partialDerivAlpha_add_single_inner α' i hρ_cd_in.contDiffAt
    rw [← hα_eq, hcomm]

private lemma partialDerivAlpha_rescaled {n : ℕ} :
    ∀ (k : ℕ) (δ : MultiIndex n), δ.degree = k → ∀ {ρ : Euc n → ℝ},
      ContDiff ℝ (k : ℕ) ρ → ∀ (c θ : ℝ) (v : Euc n),
      δ.partialDerivAlpha (fun y ↦ c * ρ (θ • y)) v =
        (c * θ ^ δ.degree) * δ.partialDerivAlpha ρ (θ • v)
  | 0, δ, hk, _ρ, _hρ, c, θ, v => by
    have hδ0 := multiIndex_eq_zero_of_degree_eq_zero hk
    subst hδ0; simp
  | k + 1, δ, hk, ρ, hρ, c, θ, v => by
    obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ δ.degree)
    let δ' : MultiIndex n := δ - Pi.single i 1
    have hδ_eq : δ' + Pi.single i 1 = δ := sub_single_add_single hi
    have hδ_deg : δ.degree = δ'.degree + 1 := by rw [← hδ_eq, degree_add_eq, degree_single_one]
    have hδ'_deg : δ'.degree = k := by omega
    have hcomp_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun y : Euc n ↦ c * ρ (θ • y)) :=
      (hρ.comp ((contDiff_const (c := θ)).smul contDiff_id)).const_smul c
    have hcomp_at : ContDiffAt ℝ ((δ'.degree + 1 : ℕ) : WithTop ℕ∞)
        (fun y : Euc n ↦ c * ρ (θ • y)) v := by
      simpa only [hδ'_deg] using hcomp_cd.contDiffAt
    have hpd_chain : ∀ z : Euc n, PaperLib.Analysis.PDE.partialDeriv i
        (fun y : Euc n ↦ c * ρ (θ • y)) z =
        (c * θ) * PaperLib.Analysis.PDE.partialDeriv i ρ (θ • z) := fun z ↦ by
      have hρ1 : ContDiff ℝ (1 : ℕ) ρ := hρ.of_le (Nat.cast_le.mpr (by omega))
      have hfd1 := (hρ1.differentiable one_ne_zero (θ • z)).hasFDerivAt
      have hlin : HasFDerivAt (fun y : Euc n ↦ θ • y) (θ • ContinuousLinearMap.id ℝ (Euc n)) z :=
        (hasFDerivAt_id z).const_smul θ
      have hcomp : HasFDerivAt (fun y : Euc n ↦ c * ρ (θ • y))
          (c • ((fderiv ℝ ρ (θ • z)).comp (θ • ContinuousLinearMap.id ℝ (Euc n)))) z :=
        (hfd1.comp z hlin).const_smul c
      rw [PaperLib.Analysis.PDE.partialDeriv_def, PaperLib.Analysis.PDE.partialDeriv_def]
      dsimp only
      rw [hcomp.fderiv]
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, map_smul]
      ring
    have hρ_cd_in : ContDiff ℝ ((δ'.degree + 1 : ℕ) : WithTop ℕ∞) ρ := by
      simpa only [hδ'_deg] using hρ
    have hpd_ρ : ContDiff ℝ (k : ℕ) (PaperLib.Analysis.PDE.partialDeriv i ρ) :=
      PaperLib.Analysis.PDE.ContDiff.partialDeriv hρ le_rfl i
    rw [← hδ_eq, MultiIndex.partialDerivAlpha_add_single_inner δ' i hcomp_at]
    have hfun : PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ c * ρ (θ • y)) =
        fun z ↦ (c * θ) * PaperLib.Analysis.PDE.partialDeriv i ρ (θ • z) := funext hpd_chain
    rw [hfun, partialDerivAlpha_rescaled k δ' hδ'_deg hpd_ρ (c * θ) θ v,
      ← MultiIndex.partialDerivAlpha_add_single_inner δ' i hρ_cd_in.contDiffAt, hδ_eq, hδ_deg,
      pow_succ]
    ring

private lemma hasFDerivAt_smoothKer_right {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ρ : Euc n → ℝ} (hρ_cont : Continuous ρ)
    (hsupp : Function.support ρ ⊆ Metric.closedBall 0 1) {θ : ℝ} (_hθ : 0 < θ)
    {g : Euc n → F} (hg : ContDiff ℝ (1 : ℕ) g) {M₁ : ℝ} (_hM₁ : 0 ≤ M₁)
    (hgd : ∀ z : Euc n, ‖fderiv ℝ g z‖ ≤ M₁) (x₀ : Euc n) :
    HasFDerivAt (fun x : Euc n ↦ ∫ y : Euc n, ρ y • g (x - θ⁻¹ • y))
      (∑ i : Fin n, (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
        (∫ y : Euc n, ρ y • PaperLib.Analysis.PDE.partialDeriv i g (x₀ - θ⁻¹ • y))) x₀ := by
  obtain ⟨C, hC_mem⟩ := (isCompact_closedBall (0 : Euc n) 1).exists_bound_of_continuousOn
    hρ_cont.continuousOn
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hρ_bd : ∀ y : Euc n, |ρ y| ≤ C₀ := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : Euc n) 1
    · exact (hC_mem y hy).trans (le_max_left _ _)
    · have h0 : ρ y = 0 := by by_contra hnz; exact hy (hsupp (Function.mem_support.mpr hnz))
      simp [h0, hC₀]
  let Ff : Euc n → Euc n → F := fun x y ↦ ρ y • g (x - θ⁻¹ • y)
  let F' : Euc n → Euc n → (Euc n →L[ℝ] F) := fun x y ↦ ρ y • fderiv ℝ g (x - θ⁻¹ • y)
  let bound : Euc n → ℝ := (Metric.closedBall (0 : Euc n) 1).indicator fun _ ↦ C₀ * M₁
  have hbound_int : Integrable bound := integrable_indicator_const_closedBall 0 1 (C₀ * M₁)
  have hshift_cont : Continuous (fun y : Euc n ↦ x₀ - θ⁻¹ • y) :=
    continuous_const.sub (continuous_id.const_smul θ⁻¹)
  have hF_meas : ∀ᶠ x in nhds x₀, AEStronglyMeasurable (Ff x) volume :=
    Filter.Eventually.of_forall fun x ↦
      (integrable_of_continuous_support_closedBall
        (hρ_cont.smul (hg.continuous.comp (continuous_const.sub (continuous_id.const_smul θ⁻¹))))
        fun y hy ↦ hsupp fun h0 ↦ hy (by dsimp [Ff]; rw [h0, zero_smul])).aestronglyMeasurable
  have hF_int : Integrable (Ff x₀) volume :=
    integrable_of_continuous_support_closedBall
      (hρ_cont.smul (hg.continuous.comp hshift_cont))
      fun y hy ↦ hsupp fun h0 ↦ hy (by dsimp [Ff]; rw [h0, zero_smul])
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (hρ_cont.smul ((hg.continuous_fderiv one_ne_zero).comp hshift_cont)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1, ‖F' x y‖ ≤ bound y :=
    ae_of_all _ fun y x _hx ↦ by
      dsimp only [bound]
      by_cases hy : y ∈ Metric.closedBall (0 : Euc n) 1
      · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hρ_bd y) (hgd _) (norm_nonneg _) hC₀
      · have h0 : ρ y = 0 := by by_contra hnz; exact hy (hsupp (Function.mem_support.mpr hnz))
        rw [Set.indicator_of_notMem hy]
        dsimp only [F']; rw [h0, zero_smul, norm_zero]
  have h_diff : ∀ᵐ y ∂volume, ∀ x ∈ Metric.ball x₀ 1,
      HasFDerivAt (fun x' ↦ Ff x' y) (F' x y) x := ae_of_all _ fun y x _hx ↦ by
    have hfd := (hg.differentiable one_ne_zero (x - θ⁻¹ • y)).hasFDerivAt
    have hlin : HasFDerivAt (fun x' : Euc n ↦ x' - θ⁻¹ • y)
        (ContinuousLinearMap.id ℝ (Euc n)) x :=
      (hasFDerivAt_id x).sub_const _
    have hcomp : HasFDerivAt (fun x' ↦ g (x' - θ⁻¹ • y)) (fderiv ℝ g (x - θ⁻¹ • y)) x := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hfd.comp x hlin
    exact hcomp.const_smul (ρ y)
  have hhas := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hsum_eq : (∫ y : Euc n, F' x₀ y) = ∑ i : Fin n,
      (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
        (∫ y : Euc n, ρ y • PaperLib.Analysis.PDE.partialDeriv i g (x₀ - θ⁻¹ • y)) := by
    have hpt : F' x₀ = fun y ↦ ∑ i : Fin n,
        (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
          (ρ y • PaperLib.Analysis.PDE.partialDeriv i g (x₀ - θ⁻¹ • y)) := by
      ext y v
      dsimp [F']
      simp only [FunLike.coe_sum, Finset.sum_apply]
      calc
        ρ y • (fderiv ℝ g (x₀ - θ⁻¹ • y)) v
          = ρ y • (fderiv ℝ g (x₀ - θ⁻¹ • y))
              (∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
              rw [← euc_eq_sum_single v]
        _ = ρ y • ∑ i : Fin n, v.ofLp i •
              PaperLib.Analysis.PDE.partialDeriv i g (x₀ - θ⁻¹ • y) := by
              congr 1; simp [map_sum, map_smul, PaperLib.Analysis.PDE.partialDeriv_def]
        _ = ∑ i : Fin n, v.ofLp i •
              (ρ y • PaperLib.Analysis.PDE.partialDeriv i g (x₀ - θ⁻¹ • y)) := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
        _ = ∑ i : Fin n, ((ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
              (ρ y • PaperLib.Analysis.PDE.partialDeriv i g (x₀ - θ⁻¹ • y))) v := by
              refine Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hpt]
    have hpd_cont : ∀ i : Fin n, Continuous (PaperLib.Analysis.PDE.partialDeriv i g) := fun i ↦
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv (m := (0 : WithTop ℕ∞)) hg (by simp)
        i).continuous
    have hterm_int : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (fun y : Euc n ↦
        (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i))
          (ρ y • PaperLib.Analysis.PDE.partialDeriv i g (x₀ - θ⁻¹ • y))) := fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ (Euc n) F (EuclideanSpace.proj i)).integrable_comp
        (integrable_of_continuous_support_closedBall
          (hρ_cont.smul ((hpd_cont i).comp hshift_cont))
          fun y hy ↦ hsupp fun h0 ↦ hy (by dsimp; rw [h0, zero_smul]))
    rw [MeasureTheory.integral_finsetSum Finset.univ hterm_int]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (ContinuousLinearMap.smulRightL ℝ (Euc n) F
      (EuclideanSpace.proj i)).integral_comp_comm
      (integrable_of_continuous_support_closedBall
        (hρ_cont.smul ((hpd_cont i).comp hshift_cont))
        fun y hy ↦ hsupp fun h0 ↦ hy (by dsimp; rw [h0, zero_smul]))
  change HasFDerivAt (fun x ↦ ∫ y : Euc n, Ff x y) (∫ y : Euc n, F' x₀ y) x₀ at hhas
  rwa [hsum_eq] at hhas

private lemma partialDerivAlpha_smoothKer_right {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ρ : Euc n → ℝ}
    (hρ : ∀ m : ℕ, ContDiff ℝ (m : ℕ) ρ)
    (hsupp : Function.support ρ ⊆ Metric.closedBall 0 1) {θ : ℝ} (hθ : 0 < θ) :
    ∀ (k : ℕ) (γ : MultiIndex n), γ.degree = k → ∀ {g : Euc n → F},
      ContDiff ℝ (k : ℕ) g →
      (∃ M : ℝ, ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ z : Euc n,
        ‖α.partialDerivAlpha g z‖ ≤ M) →
      ∀ x : Euc n,
      γ.partialDerivAlpha (fun y ↦ ∫ z : Euc n, ρ z • g (y - θ⁻¹ • z)) x =
        ∫ z : Euc n, ρ z • γ.partialDerivAlpha g (x - θ⁻¹ • z)
  | 0, γ, hk, _g, _hg, _hbd, x => by
    have hγ0 := multiIndex_eq_zero_of_degree_eq_zero hk
    subst hγ0; simp
  | k + 1, γ, hk, g, hg, hbd, x => by
    obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ γ.degree)
    let γ' : MultiIndex n := γ - Pi.single i 1
    have hγ_eq : γ' + Pi.single i 1 = γ := sub_single_add_single hi
    have hγ_deg : γ.degree = γ'.degree + 1 := by rw [← hγ_eq, degree_add_eq, degree_single_one]
    have hγ'_deg : γ'.degree = k := by omega
    obtain ⟨M₀, hM₀_all⟩ := hbd
    let M : ℝ := max M₀ 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hM_all : ∀ α ∈ MultiIndex.degreeLeFinset n (k + 1), ∀ z : Euc n,
        ‖α.partialDerivAlpha g z‖ ≤ M := fun α hα z ↦ (hM₀_all α hα z).trans (le_max_left _ _)
    have hg0_bd : ∀ z : Euc n, ‖g z‖ ≤ M := fun z ↦ by
      simpa only [MultiIndex.partialDerivAlpha_zero] using
        hM_all 0 (MultiIndex.zero_mem_degreeLeFinset n (k + 1)) z
    have hg1 : ContDiff ℝ (1 : ℕ) g := hg.of_le (Nat.cast_le.mpr (by omega))
    have hgd : ∀ z : Euc n, ‖fderiv ℝ g z‖ ≤ (n : ℝ) * M := fun z ↦
      norm_fderiv_le_of_partialDeriv_le hM0 fun j ↦ by
        rw [← MultiIndex.partialDerivAlpha_single_one j g z]
        exact hM_all (Pi.single j 1)
          (MultiIndex.mem_degreeLeFinset_iff.mpr (by rw [degree_single_one]; omega)) z
    have hres_cd : ∀ m : ℕ, ContDiff ℝ (m : ℕ) (fun v : Euc n ↦ θ ^ n * ρ (θ • v)) :=
      fun m ↦ ((hρ m).comp ((contDiff_const (c := θ)).smul contDiff_id)).const_smul (θ ^ n)
    have hsupp_res : Function.support (fun v ↦ θ ^ n * ρ (θ • v)) ⊆ Metric.closedBall 0 θ⁻¹ := by
      intro v hv
      have hnz : ρ (θ • v) ≠ 0 := fun h0 ↦ hv (by simp [h0])
      have hmem := hsupp (Function.mem_support.mpr hnz)
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hθ] at hmem
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖v‖ = θ⁻¹ * (θ * ‖v‖) := by rw [inv_mul_cancel_left₀ hθ.ne']
        _ ≤ θ⁻¹ * 1 := mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hθ.le)
        _ = θ⁻¹ := mul_one _
    have hconv_eq : (fun y ↦ ∫ z : Euc n, ρ z • g (y - θ⁻¹ • z)) =
        convKer (fun v ↦ θ ^ n * ρ (θ • v)) g :=
      funext fun y ↦ smoothKer_eq_convKer ρ hθ g y
    have hsm_cd : ContDiff ℝ ((γ'.degree + 1 : ℕ) : WithTop ℕ∞)
        (fun y ↦ ∫ z : Euc n, ρ z • g (y - θ⁻¹ • z)) := by
      rw [hconv_eq, hγ'_deg]
      exact contDiff_convKer (k + 1) (hres_cd (k + 1)) hM0 hsupp_res hg.continuous hg0_bd
    have hpd_fun : PaperLib.Analysis.PDE.partialDeriv i
        (fun y ↦ ∫ z : Euc n, ρ z • g (y - θ⁻¹ • z)) =
        fun y ↦ ∫ z : Euc n, ρ z • PaperLib.Analysis.PDE.partialDeriv i g (y - θ⁻¹ • z) := by
      ext y
      have hhas := hasFDerivAt_smoothKer_right (hρ 0).continuous hsupp hθ hg1
        (by positivity) hgd y
      rw [PaperLib.Analysis.PDE.partialDeriv_def]
      dsimp only
      rw [hhas.fderiv]
      simp
    have hpd_bd : ∃ M' : ℝ, ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ z : Euc n,
        ‖α.partialDerivAlpha (PaperLib.Analysis.PDE.partialDeriv i g) z‖ ≤ M' := by
      refine ⟨M, fun α hα z ↦ ?_⟩
      have hα_le : α.degree ≤ k := MultiIndex.mem_degreeLeFinset_iff.mp hα
      have hg_at : ContDiffAt ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞) g z :=
        (hg.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
      rw [← MultiIndex.partialDerivAlpha_add_single_inner α i hg_at]
      exact hM_all (α + Pi.single i 1)
        (MultiIndex.mem_degreeLeFinset_iff.mpr (by rw [degree_add_eq, degree_single_one]; omega)) z
    have hpd_cd_in : ContDiff ℝ ((γ'.degree + 1 : ℕ) : WithTop ℕ∞) g := by
      simpa only [hγ'_deg] using hg
    have hpd_g : ContDiff ℝ (k : ℕ) (PaperLib.Analysis.PDE.partialDeriv i g) :=
      PaperLib.Analysis.PDE.ContDiff.partialDeriv hg le_rfl i
    conv_lhs => rw [← hγ_eq, MultiIndex.partialDerivAlpha_add_single_inner γ' i hsm_cd.contDiffAt,
      hpd_fun]
    rw [partialDerivAlpha_smoothKer_right hρ hsupp hθ k γ' hγ'_deg hpd_g hpd_bd x]
    congr 1; ext z; congr 1
    rw [← hγ_eq, MultiIndex.partialDerivAlpha_add_single_inner γ' i hpd_cd_in.contDiffAt]

/-- For every `m : ℕ` and `0 < θ`, `x ↦ smoothOp K θ w x t` is `C^m` on `ℝⁿ`. -/
theorem smoothOp_contDiff_all {n r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : SmoothingKernel n r) {θ : ℝ} (hθ : 0 < θ) {T : ℝ} {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T 0 w) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (m : ℕ) :
    ContDiff ℝ (m : ℕ) (fun x ↦ smoothOp K θ w x t) := by
  have hsub : (fun x ↦ smoothOp K θ w x t) = convKer (rescaledKernel K θ) (fun z ↦ w z t) :=
    funext fun x ↦ smoothKer_eq_convKer K.fn hθ (fun z ↦ w z t) x
  rw [hsub]
  have hcw : Continuous (fun z ↦ w z t) := by
    have hcd := ((hasBoundedSpatialDerivs_iff _).mp hw).1 t ht
    rw [Nat.cast_zero, contDiff_zero] at hcd
    exact hcd
  have hbd : ∀ z : Euc n, ‖w z t‖ ≤ spatialNorm n T 0 w := fun z ↦ norm_le_spatialNorm hw z ht
  have hsupp_res : Function.support (rescaledKernel K θ) ⊆ Metric.closedBall 0 θ⁻¹ := by
    intro v hv
    have hnz : K.fn (θ • v) ≠ 0 := fun h0 ↦ hv (by simp [rescaledKernel, h0])
    have hmem := K.support_subset (Function.mem_support.mpr hnz)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hθ] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖v‖ = θ⁻¹ * (θ * ‖v‖) := by rw [inv_mul_cancel_left₀ hθ.ne']
      _ ≤ θ⁻¹ * 1 := mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hθ.le)
      _ = θ⁻¹ := mul_one _
  have hres_cd : ContDiff ℝ (m : ℕ) (rescaledKernel K θ) :=
    ((K.smooth m).comp ((contDiff_const (c := θ)).smul contDiff_id)).const_smul (θ ^ n)
  exact contDiff_convKer m hres_cd (spatialNorm_nonneg _ _ _ _) hsupp_res hcw hbd

/-- Split `D^β (S_θ w) = θ^{|δ|} ∫ (D^δ ρ)(y) D^γ w(x - θ⁻¹ y, t) dy` with `|γ| = min |β| s`. -/
theorem spatialPartial_smoothOp_split {n r s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : SmoothingKernel n r) {θ : ℝ} (hθ : 0 < θ)
    {T : ℝ} {w : Euc n → ℝ → F} (hw : HasBoundedSpatialDerivs n T s w)
    (β : MultiIndex n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∃ δ γ : MultiIndex n, β = δ + γ ∧ γ.degree = min β.degree s ∧
      ∀ x : Euc n, spatialPartial β (smoothOp K θ w) x t =
        θ ^ δ.degree • ∫ y : Euc n, (δ.partialDerivAlpha K.fn y) •
          spatialPartial γ w (x - θ⁻¹ • y) t := by
  obtain ⟨δ, γ, hsplit, hγdeg, hsum⟩ := partialDerivAlpha_split s β.degree β rfl
  refine ⟨δ, γ, hsplit, hγdeg, fun x ↦ ?_⟩
  have hw0 : HasBoundedSpatialDerivs n T 0 w := hw.mono (Nat.zero_le s)
  have hsm_cd : ContDiff ℝ ((δ.degree + γ.degree : ℕ) : WithTop ℕ∞)
      (fun y ↦ smoothOp K θ w y t) := by
    simpa only [hsum] using smoothOp_contDiff_all K hθ hw0 ht β.degree
  rw [spatialPartial_def]
  conv_lhs => rw [hsplit]
  rw [partialDerivAlpha_add_multi δ.degree δ γ rfl hsm_cd x]
  have hcd_w_γ : ContDiff ℝ (γ.degree : ℕ) (fun z ↦ w z t) :=
    (((hasBoundedSpatialDerivs_iff _).mp hw).1 t ht).of_le (Nat.cast_le.mpr (by omega))
  have hbd_w : ∃ M : ℝ, ∀ α ∈ MultiIndex.degreeLeFinset n γ.degree, ∀ z : Euc n,
      ‖α.partialDerivAlpha (fun y ↦ w y t) z‖ ≤ M :=
    ⟨spatialNorm n T s w, fun α hα z ↦ by
      have hαs : α ∈ MultiIndex.degreeLeFinset n s := MultiIndex.mem_degreeLeFinset_iff.mpr
        ((MultiIndex.mem_degreeLeFinset_iff.mp hα).trans (by omega))
      simpa only [spatialPartial_def] using norm_spatialPartial_le hw hαs z ht⟩
  have hinner : (fun y : Euc n ↦ γ.partialDerivAlpha (fun y' ↦ smoothOp K θ w y' t) y) =
      fun y ↦ ∫ z : Euc n, K.fn z • spatialPartial γ w (y - θ⁻¹ • z) t := by
    ext y
    simp only [smoothOp_def, spatialPartial_def]
    exact partialDerivAlpha_smoothKer_right K.smooth K.support_subset hθ γ.degree γ rfl
      hcd_w_γ hbd_w y
  change δ.partialDerivAlpha (fun y ↦ γ.partialDerivAlpha (fun y' ↦ smoothOp K θ w y' t) y) x = _
  rw [hinner]
  have hconv_eq : (fun y ↦ ∫ z : Euc n, K.fn z • spatialPartial γ w (y - θ⁻¹ • z) t) =
      convKer (rescaledKernel K θ) (fun z ↦ spatialPartial γ w z t) :=
    funext fun y ↦ smoothKer_eq_convKer K.fn hθ (fun z ↦ spatialPartial γ w z t) y
  rw [hconv_eq]
  have hγ_cd0 : Continuous (fun z ↦ spatialPartial γ w z t) := by
    have hcd := MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞)) hcd_w_γ γ (by simp)
    rw [funext fun z ↦ spatialPartial_def γ w z t]
    exact contDiff_zero.mp hcd
  have hγ_bd : ∀ z : Euc n, ‖spatialPartial γ w z t‖ ≤ spatialNorm n T s w := fun z ↦
    norm_spatialPartial_le hw (MultiIndex.mem_degreeLeFinset_iff.mpr (by omega)) z ht
  have hsupp_res : Function.support (rescaledKernel K θ) ⊆ Metric.closedBall 0 θ⁻¹ := by
    intro v hv
    have hnz : K.fn (θ • v) ≠ 0 := fun h0 ↦ hv (by simp [rescaledKernel, h0])
    have hmem := K.support_subset (Function.mem_support.mpr hnz)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hθ] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖v‖ = θ⁻¹ * (θ * ‖v‖) := by rw [inv_mul_cancel_left₀ hθ.ne']
      _ ≤ θ⁻¹ * 1 := mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hθ.le)
      _ = θ⁻¹ := mul_one _
  have hres_cd : ContDiff ℝ (δ.degree : ℕ) (rescaledKernel K θ) :=
    ((K.smooth δ.degree).comp ((contDiff_const (c := θ)).smul contDiff_id)).const_smul (θ ^ n)
  rw [partialDerivAlpha_convKer δ.degree δ rfl hres_cd (spatialNorm_nonneg _ _ _ _)
    hsupp_res hγ_cd0 hγ_bd x]
  have hder_res : δ.partialDerivAlpha (rescaledKernel K θ) =
      fun v ↦ θ ^ n * (θ ^ δ.degree * δ.partialDerivAlpha K.fn (θ • v)) := by
    ext v
    have hfun : rescaledKernel K θ = fun y ↦ θ ^ n * K.fn (θ • y) := rfl
    rw [hfun, partialDerivAlpha_rescaled δ.degree δ rfl (K.smooth δ.degree) (θ ^ n) θ v]
    ring
  rw [hder_res]
  calc
    convKer (fun v ↦ θ ^ n * (θ ^ δ.degree * δ.partialDerivAlpha K.fn (θ • v)))
        (fun z ↦ spatialPartial γ w z t) x
      = θ ^ δ.degree • convKer (fun v ↦ θ ^ n * δ.partialDerivAlpha K.fn (θ • v))
          (fun z ↦ spatialPartial γ w z t) x := by
          dsimp [convKer]
          have hpull : (fun z : Euc n ↦ (θ ^ n * (θ ^ δ.degree *
              δ.partialDerivAlpha K.fn (θ • (x - z)))) • spatialPartial γ w z t) =
              fun z ↦ θ ^ δ.degree • ((θ ^ n * δ.partialDerivAlpha K.fn (θ • (x - z))) •
                spatialPartial γ w z t) := by
            ext z; rw [smul_smul]; congr 1; ring
          rw [hpull, integral_smul]
    _ = θ ^ δ.degree • ∫ y : Euc n, (δ.partialDerivAlpha K.fn y) •
          spatialPartial γ w (x - θ⁻¹ • y) t := by
          congr 1
          exact (smoothKer_eq_convKer (δ.partialDerivAlpha K.fn) hθ _ x).symm

/-- If `w` is jointly continuous and bounded on `ℝⁿ × [0, T]`, then every spatial derivative
`D^β (S_θ w)` is jointly continuous on `ℝⁿ × [0, T]`. -/
theorem smoothOp_continuousOn_partial {n r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : SmoothingKernel n r) {θ : ℝ} (hθ : 0 < θ)
    {T : ℝ} {w : Euc n → ℝ → F}
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Icc 0 T))
    (hw_bd : HasBoundedSpatialDerivs n T 0 w) (β : MultiIndex n) :
    ContinuousOn (Function.uncurry (spatialPartial β (smoothOp K θ w)))
      (Set.univ ×ˢ Set.Icc 0 T) := by
  have hrew : ∀ p ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) T,
      Function.uncurry (spatialPartial β (smoothOp K θ w)) p =
        θ ^ β.degree • ∫ y : Euc n, (β.partialDerivAlpha K.fn y) •
          Function.uncurry w (p.1 - θ⁻¹ • y, p.2) := by
    intro ⟨x, t⟩ ⟨_, ht⟩
    obtain ⟨δ, γ, hsplit, hγdeg, hval⟩ := spatialPartial_smoothOp_split K hθ hw_bd β ht
    have hγ0 : γ = 0 := multiIndex_eq_zero_of_degree_eq_zero (by simp [hγdeg])
    subst hγ0
    rw [add_zero] at hsplit; subst hsplit
    simpa only [Function.uncurry_apply_pair, spatialPartial_zero] using hval x
  refine ContinuousOn.congr ?_ hrew
  refine ContinuousOn.const_smul ?_ (θ ^ β.degree)
  let ρ := β.partialDerivAlpha K.fn
  have hρ_cont : Continuous ρ :=
    contDiff_zero.mp
      (MultiIndex.ContDiff.partialDerivAlpha (m := (0 : WithTop ℕ∞)) (K.smooth β.degree) β
        (by simp))
  have hρ_supp : Function.support ρ ⊆ Metric.closedBall 0 1 :=
    support_partialDerivAlpha_subset β.degree β rfl K.support_subset
  obtain ⟨C, hC_mem⟩ := (isCompact_closedBall (0 : Euc n) 1).exists_bound_of_continuousOn
    hρ_cont.continuousOn
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hρ_bd : ∀ y : Euc n, |ρ y| ≤ C₀ := fun y ↦ by
    by_cases hy : y ∈ Metric.closedBall (0 : Euc n) 1
    · exact (hC_mem y hy).trans (le_max_left _ _)
    · have h0 : ρ y = 0 := by by_contra hnz; exact hy (hρ_supp (Function.mem_support.mpr hnz))
      simp [h0, hC₀]
  let M := spatialNorm n T 0 w
  let bound : Euc n → ℝ := (Metric.closedBall (0 : Euc n) 1).indicator fun _ ↦ C₀ * M
  have hbound_int : Integrable bound := integrable_indicator_const_closedBall 0 1 (C₀ * M)
  refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · intro ⟨x, t⟩ ⟨_, ht⟩
    have hct : Continuous (fun y : Euc n ↦ Function.uncurry w (x - θ⁻¹ • y, t)) := by
      have hw_x := ((hasBoundedSpatialDerivs_iff _).mp hw_bd).1 t ht
      rw [Nat.cast_zero, contDiff_zero] at hw_x
      exact hw_x.comp (continuous_const.sub (continuous_id.const_smul θ⁻¹))
    exact (integrable_of_continuous_support_closedBall (hρ_cont.smul hct)
      fun y hy ↦ hρ_supp fun h0 ↦ hy (by dsimp; rw [h0, zero_smul])).aestronglyMeasurable
  · intro ⟨x, t⟩ ⟨_, ht⟩
    refine ae_of_all _ fun y ↦ ?_
    dsimp only [bound]
    by_cases hy : y ∈ Metric.closedBall (0 : Euc n) 1
    · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hρ_bd y) (norm_le_spatialNorm hw_bd _ ht) (norm_nonneg _) hC₀
    · have h0 : ρ y = 0 := by by_contra hnz; exact hy (hρ_supp (Function.mem_support.mpr hnz))
      rw [Set.indicator_of_notMem hy]
      change ‖ρ y • Function.uncurry w (x - θ⁻¹ • y, t)‖ ≤ 0
      rw [h0, zero_smul, norm_zero]
  · refine ae_of_all _ fun y ↦ ContinuousOn.const_smul ?_ (ρ y)
    exact hw_cont.comp (Continuous.continuousOn ((continuous_fst.sub continuous_const).prodMk
      continuous_snd)) fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ⟨trivial, ht⟩

end

end

end Papers.arxiv_2611_15678
