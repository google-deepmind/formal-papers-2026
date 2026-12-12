module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.SpinModels
public import Papers.arxiv_2610_40510.HolomorphicRSSC
public import Papers.arxiv_2610_40510.VariationalConditions
public import Papers.arxiv_2610_40510.VariationalBridges
public import Papers.arxiv_2610_40510.PottsVariationalBridges
public import Papers.arxiv_2610_40510.CountingFPTAS

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Sharpness of the Zero-Free Regions at the RSB Threshold (Remark 4.4)

Formalizes Remark 4.4 (`rem:sharpness-zero-free`) of Chen–Wang–Zhang (arXiv:2610.40510v2):
the complex zero-free region cannot extend across the replica symmetry breaking threshold
`α_RSB(d)` for the hardcore model or across `β_RSB(d, q) > 0` for the antiferromagnetic Potts
(and Ising) model.

1. **Borel–Carathéodory & Holomorphic Logarithm Branch**: proves the standard Borel–Carathéodory
   estimate on `Metric.ball z₀ R`, upgrades it via a Möbius disk automorphism to arbitrary
   basepoints `t₀ ∈ Metric.ball z₀ R` and arbitrary compact subsets `K ⊆ Metric.ball z₀ R`, and
   constructs a normalized real-on-real holomorphic logarithm branch on a disk.
2. **General Sharpness Theorem (`sharpness_zero_free_disk`)**: combines diagonalization,
   Borel–Carathéodory, Montel compactness (`isCompact_of_compactSupNorm_le`), and the identity
   theorem (`prop_identity`) to show that on any open disk crossing from an RS sequence to an RSB
   strict-gap point, the zero-free probability under `rrgMeasure d n` tends to `0`.
3. **Model Instantiations**: specializes to `hardcore_zero_free_sharpness`,
   `potts_zero_free_sharpness`, and `ising_zero_free_sharpness`.
-/

public section

namespace Papers.arxiv_2610_40510

open Complex Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.HolomorphicFunctions
  (differentiableOn_extend extend extend_apply extend_apply_of_not_mem)
open scoped BigOperators ENNReal Finset ProbabilityTheory

/-! ### 1. Borel–Carathéodory Theorem and Holomorphic Logarithm Branch on a Disk -/

section ComplexAnalysisTools

/-- **Borel–Carathéodory theorem on an open disk**: if `f` is holomorphic on `Metric.ball z₀ R`
(`R > 0`) with `(f z).re ≤ M` there, then for `0 ≤ r < R` and every `z ∈ Metric.closedBall z₀ r`,
`‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re)`. -/
theorem borel_caratheodory_ball {f : ℂ → ℂ} {z₀ : ℂ} {R M r : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ z ∈ Metric.ball z₀ R, (f z).re ≤ M)
    {z : ℂ} (hz : z ∈ Metric.closedBall z₀ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hM0 : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ (Metric.mem_ball_self hR))
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hz_norm : ‖z - z₀‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hK_bd : ∀ K : ℝ, M - (f z₀).re < K → ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * K := by
    intro K hK
    have hK_pos : 0 < K := lt_of_le_of_lt hM0 hK
    let g : ℂ → ℂ := fun u ↦ f (z₀ + u) - f z₀
    have hmap : Set.MapsTo (fun u : ℂ ↦ z₀ + u) (Metric.ball (0 : ℂ) R) (Metric.ball z₀ R) :=
      fun u hu ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) :=
      (hf.comp ((differentiable_const z₀).add differentiable_id).differentiableOn hmap).sub
        (differentiableOn_const _)
    have hg_re : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ K} := fun u hu ↦ by
      rw [Set.mem_ofPred_eq]
      dsimp only [g]
      have h1 := hre (z₀ + u) (hmap hu)
      simp only [Complex.sub_re]; linarith
    have hg0 : g 0 = 0 := by simp [g]
    have hbc := Complex.borelCaratheodory_zero hK_pos hg_diff hg_re hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hden_pos : 0 < R - ‖z - z₀‖ := by linarith
    have hfrac : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
      rw [div_le_div_iff₀ hden_pos hRr]
      nlinarith
    calc ‖f z - f z₀‖ ≤ 2 * K * ‖z - z₀‖ / (R - ‖z - z₀‖) := hbc
      _ = (2 * K) * (‖z - z₀‖ / (R - ‖z - z₀‖)) := by ring
      _ ≤ (2 * K) * (r / (R - r)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (2 * r / (R - r)) * K := by ring
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc_nn : 0 ≤ 2 * r / (R - r) := by positivity
  let δ : ℝ := ε / (2 * r / (R - r) + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have h1 := hK_bd (M - (f z₀).re + δ) (by linarith)
  have h2 : (2 * r / (R - r)) * δ ≤ ε := by
    dsimp only [δ]
    rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 2 * r / (R - r) + 1)]
    nlinarith
  linarith

/-- Centered Borel–Carathéodory norm bound: if `Re f ≤ M` on `Metric.ball z₀ R` and
`‖f z₀‖ ≤ B`, then `‖f z‖ ≤ B + (2 * r / (R - r)) * (M + B)` on `Metric.closedBall z₀ r`. -/
theorem borel_caratheodory_norm_le {f : ℂ → ℂ} {z₀ : ℂ} {R M B r : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ z ∈ Metric.ball z₀ R, (f z).re ≤ M) (hz₀ : ‖f z₀‖ ≤ B)
    {z : ℂ} (hz : z ∈ Metric.closedBall z₀ r) :
    ‖f z‖ ≤ B + (2 * r / (R - r)) * (M + B) := by
  have hbc := borel_caratheodory_ball hR hr0 hrR hf hre hz
  have hre0 : -(f z₀).re ≤ B := by
    have h1 : |(f z₀).re| ≤ ‖f z₀‖ := Complex.abs_re_le_norm (f z₀)
    linarith [(abs_le.mp h1).1]
  have htri : ‖f z‖ ≤ ‖f z₀‖ + ‖f z - f z₀‖ := by
    simpa [add_sub_cancel] using norm_add_le (f z₀) (f z - f z₀)
  have hc_nn : 0 ≤ 2 * r / (R - r) := by positivity
  have hmul : (2 * r / (R - r)) * (M - (f z₀).re) ≤ (2 * r / (R - r)) * (M + B) :=
    mul_le_mul_of_nonneg_left (by linarith) hc_nn
  linarith

private lemma mobius_normSq_identity (a w : ℂ) :
    Complex.normSq (1 + star a * w) - Complex.normSq (w + a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- **Uniform Borel–Carathéodory bound on compact subsets for an arbitrary basepoint**:
given `t₀ ∈ Metric.ball z₀ R`, a compact subset `K ⊆ Metric.ball z₀ R`, and constants `M, B`,
there exists `C_K` (depending only on `z₀, R, t₀, K, M, B`) such that every holomorphic function
`f` on `Metric.ball z₀ R` satisfying `Re f ≤ M` on `Metric.ball z₀ R` and `‖f t₀‖ ≤ B` satisfies
`‖f z‖ ≤ C_K` for all `z ∈ K`. -/
theorem borel_caratheodory_compact_bound {z₀ t₀ : ℂ} {R M B : ℝ}
    (hR : 0 < R) (ht₀ : t₀ ∈ Metric.ball z₀ R)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ Metric.ball z₀ R) :
    ∃ C_K : ℝ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball z₀ R) →
      (∀ z ∈ Metric.ball z₀ R, (f z).re ≤ M) → ‖f t₀‖ ≤ B → ∀ z ∈ K, ‖f z‖ ≤ C_K := by
  by_cases hKne : K.Nonempty
  · obtain ⟨w_max, hw_max, hmax⟩ :=
      hK.exists_isMaxOn hKne (continuous_id.dist continuous_const).continuousOn
    let r : ℝ := dist w_max z₀
    have hr0 : 0 ≤ r := dist_nonneg
    have hrR : r < R := Metric.mem_ball.mp (hKD hw_max)
    have hKsub : K ⊆ Metric.closedBall z₀ r := fun z hz ↦ hmax hz
    let a : ℂ := (t₀ - z₀) / (R : ℂ)
    have ha_norm : ‖a‖ < 1 := by
      rw [norm_div, Complex.norm_of_nonneg hR.le, div_lt_one hR]
      simpa [Metric.mem_ball, dist_eq_norm] using ht₀
    have ha_sq : Complex.normSq a < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    let ρ : ℝ := r / R
    have hρ0 : 0 ≤ ρ := div_nonneg hr0 hR.le
    have hρ1 : ρ < 1 := (div_lt_one hR).mpr hrR
    let γ : ℝ := (1 - Complex.normSq a) * (1 - ρ ^ 2) / 4
    have hγ_pos : 0 < γ := by
      have h1 : 0 < 1 - Complex.normSq a := by linarith
      have h2 : 0 < 1 - ρ ^ 2 := by nlinarith
      positivity
    have hγ_le1 : γ ≤ 1 := by
      have h1 : 1 - Complex.normSq a ≤ 1 := by linarith [Complex.normSq_nonneg a]
      have h2 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
      have h3 : 0 ≤ 1 - Complex.normSq a := by linarith
      dsimp only [γ]; nlinarith
    let r' : ℝ := Real.sqrt (1 - γ)
    have hr'0 : 0 ≤ r' := Real.sqrt_nonneg _
    have hr'1 : r' < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    refine ⟨B + (2 * r' / (1 - r')) * (M + B), fun f hf hre hft₀ z hz ↦ ?_⟩
    let φ : ℂ → ℂ := fun w ↦ (w + a) / (1 + star a * w)
    let ψ : ℂ → ℂ := fun w ↦ z₀ + (R : ℂ) * φ w
    have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 + star a * w ≠ 0 := fun w hw h0 ↦ by
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have h1 : ‖star a * w‖ = 1 := by
        have : star a * w = -1 := by linear_combination h0
        rw [this, norm_neg, norm_one]
      rw [norm_mul, norm_star] at h1
      nlinarith [norm_nonneg a, norm_nonneg w]
    have hψ_maps : Set.MapsTo ψ (Metric.ball (0 : ℂ) 1) (Metric.ball z₀ R) := fun w hw ↦ by
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hw_sq : Complex.normSq w < 1 := by
        rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
      have hden_pos : 0 < Complex.normSq (1 + star a * w) :=
        Complex.normSq_pos.mpr (hden_ne w hw)
      have hdiff := mobius_normSq_identity a w
      have hφ_sq : Complex.normSq (φ w) < 1 := by
        dsimp only [φ]
        rw [map_div₀, div_lt_one hden_pos]
        have : 0 < (1 - Complex.normSq a) * (1 - Complex.normSq w) :=
          mul_pos (by linarith) (by linarith)
        linarith
      have hφ_lt : ‖φ w‖ < 1 := by
        rw [Complex.normSq_eq_norm_sq] at hφ_sq
        nlinarith [norm_nonneg (φ w)]
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [ψ, norm_mul, abs_of_pos hR] using mul_lt_mul_of_pos_left hφ_lt hR
    have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) := by
      refine (differentiableOn_const z₀).add ((differentiableOn_const (R : ℂ)).mul ?_)
      exact (differentiableOn_id.add (differentiableOn_const a)).div
        ((differentiableOn_const 1).add ((differentiableOn_const (star a)).mul differentiableOn_id))
        hden_ne
    have hfψ_diff : DifferentiableOn ℂ (f ∘ ψ) (Metric.ball (0 : ℂ) 1) :=
      hf.comp hψ_diff hψ_maps
    have hψ0 : ψ 0 = t₀ := by
      dsimp only [ψ, φ, a]
      have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      field_simp [hRC]; ring
    let u : ℂ := (z - z₀) / (R : ℂ)
    have hu_le : ‖u‖ ≤ ρ := by
      dsimp only [u, ρ]
      rw [norm_div, Complex.norm_of_nonneg hR.le]
      have hz_le : ‖z - z₀‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hKsub hz
      exact div_le_div_of_nonneg_right hz_le hR.le
    have hu_sq : Complex.normSq u ≤ ρ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg u) hu_le 2
    have hden_u_ne : 1 - star a * u ≠ 0 := fun h0 ↦ by
      have h1 : ‖star a * u‖ = 1 := by
        have : star a * u = 1 := by linear_combination -h0
        rw [this, norm_one]
      rw [norm_mul, norm_star] at h1
      nlinarith [norm_nonneg a, norm_nonneg u]
    let w : ℂ := (u - a) / (1 - star a * u)
    have hw_sq : Complex.normSq w ≤ 1 - γ := by
      have hden_u_pos : 0 < Complex.normSq (1 - star a * u) :=
        Complex.normSq_pos.mpr hden_u_ne
      have hid := mobius_normSq_identity (-a) u
      have hid' : Complex.normSq (1 - star a * u) - Complex.normSq (u - a) =
          (1 - Complex.normSq a) * (1 - Complex.normSq u) := by
        simpa [sub_eq_add_neg, neg_mul, Complex.normSq_neg] using hid
      have hden_u_le4 : Complex.normSq (1 - star a * u) ≤ 4 := by
        rw [Complex.normSq_eq_norm_sq]
        have htri : ‖1 - star a * u‖ ≤ 2 := by
          calc ‖1 - star a * u‖ ≤ ‖(1 : ℂ)‖ + ‖star a * u‖ := norm_sub_le _ _
            _ = 1 + ‖a‖ * ‖u‖ := by rw [norm_one, norm_mul, norm_star]
            _ ≤ 2 := by nlinarith [norm_nonneg a, norm_nonneg u]
        nlinarith [norm_nonneg (1 - star a * u)]
      have hnum_ge : (1 - Complex.normSq a) * (1 - ρ ^ 2) ≤
          (1 - Complex.normSq a) * (1 - Complex.normSq u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hfrac_ge : γ ≤
          (Complex.normSq (1 - star a * u) - Complex.normSq (u - a)) /
            Complex.normSq (1 - star a * u) := by
        have h1mρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith
        have h1ma : 0 ≤ 1 - Complex.normSq a := by linarith
        have hprod_nn : 0 ≤ (1 - Complex.normSq a) * (1 - ρ ^ 2) := mul_nonneg h1ma h1mρ
        rw [hid']
        dsimp only [γ]
        rw [le_div_iff₀ hden_u_pos]
        nlinarith
      have hw_eq : Complex.normSq w =
          1 - (Complex.normSq (1 - star a * u) - Complex.normSq (u - a)) /
            Complex.normSq (1 - star a * u) := by
        dsimp only [w]
        rw [map_div₀, sub_div, div_self hden_u_pos.ne']
        ring
      linarith
    have hw_cl : w ∈ Metric.closedBall (0 : ℂ) r' := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖w‖ ^ 2 ≤ r' ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Real.sq_sqrt (by linarith)]; exact hw_sq
      nlinarith [norm_nonneg w]
    have hψw : ψ w = z := by
      have h1ma : (1 : ℂ) - star a * a ≠ 0 := fun h0 ↦ by
        have h1 : (1 : ℂ) - star a * a = ((1 - Complex.normSq a : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
          push_cast; ring
        rw [h1] at h0
        have := Complex.ofReal_eq_zero.mp h0
        linarith
      have hφw : φ w = u := by
        dsimp only [φ, w]
        have hden_w : 1 + star a * ((u - a) / (1 - star a * u)) =
            (1 - star a * a) / (1 - star a * u) := by
          rw [eq_div_iff hden_u_ne, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hden_u_ne]
          ring
        have hnum_w : (u - a) / (1 - star a * u) + a =
            u * (1 - star a * a) / (1 - star a * u) := by
          rw [eq_div_iff hden_u_ne, add_mul, div_mul_cancel₀ _ hden_u_ne]
          ring
        rw [hnum_w, hden_w, div_div_div_cancel_right₀ hden_u_ne, mul_div_cancel_right₀ u h1ma]
      dsimp only [ψ]
      rw [hφw]
      dsimp only [u]
      have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      rw [mul_div_cancel₀ _ hRC, add_sub_cancel]
    have hbc := borel_caratheodory_norm_le zero_lt_one hr'0 hr'1 hfψ_diff
      (fun v hv ↦ hre (ψ v) (hψ_maps hv)) (by simpa [Function.comp_apply, hψ0] using hft₀) hw_cl
    simpa [Function.comp_apply, hψw] using hbc
  · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
    exact ⟨0, fun _ _ _ _ _ hz ↦ hz.elim⟩

/-- **Normalized holomorphic logarithm on an open disk**: if `Z` is holomorphic and nowhere zero on
`Metric.ball z₀ R`, real-valued on `{t : ℝ | (t : ℂ) ∈ Metric.ball z₀ R}`, and positive at a real
basepoint `t₀` with `(t₀ : ℂ) ∈ Metric.ball z₀ R`, then there is a holomorphic logarithm `L` on
`Metric.ball z₀ R` satisfying `exp (L z) = Z z`, `(L z).re = Real.log ‖Z z‖`, and for every real
`t` in the disk, `0 < (Z t).re` and `L t = (Real.log (Z t).re : ℂ)`. -/
theorem exists_holomorphic_log_on_ball {Z : ℂ → ℂ} {z₀ : ℂ} {R t₀ : ℝ}
    (hR : 0 < R) (ht₀ : (t₀ : ℂ) ∈ Metric.ball z₀ R)
    (hZ : DifferentiableOn ℂ Z (Metric.ball z₀ R))
    (hZ_nz : ∀ z ∈ Metric.ball z₀ R, Z z ≠ 0)
    (hZ_real : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball z₀ R → (Z (t : ℂ)).im = 0)
    (hZt₀_pos : 0 < (Z (t₀ : ℂ)).re) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball z₀ R) ∧
      (∀ z ∈ Metric.ball z₀ R, Complex.exp (L z) = Z z) ∧
      (∀ z ∈ Metric.ball z₀ R, (L z).re = Real.log ‖Z z‖) ∧
      (∀ t : ℝ, (t : ℂ) ∈ Metric.ball z₀ R →
        0 < (Z (t : ℂ)).re ∧ L (t : ℂ) = (Real.log (Z (t : ℂ)).re : ℂ)) := by
  have hsc : IsSimplyConnected (Metric.ball z₀ R) := by
    let _ : ContractibleSpace (Metric.ball z₀ R) :=
      ((convex_ball z₀ R).starConvex (Metric.mem_ball_self hR)).contractibleSpace
        ⟨z₀, Metric.mem_ball_self hR⟩
    exact SimplyConnectedSpace.ofContractible (Metric.ball z₀ R)
  have h0_nmem : (0 : ℂ) ∉ Z '' Metric.ball z₀ R := by
    rintro ⟨z, hz, h0⟩; exact hZ_nz z hz h0
  obtain ⟨L₀, hL₀_diff, hL₀_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc Metric.isOpen_ball hZ h0_nmem
  let L : ℂ → ℂ := fun z ↦ L₀ z - L₀ (t₀ : ℂ) + (Real.log (Z (t₀ : ℂ)).re : ℂ)
  have hL_diff : DifferentiableOn ℂ L (Metric.ball z₀ R) :=
    (hL₀_diff.sub (differentiableOn_const _)).add (differentiableOn_const _)
  have hZt₀_eq : Z (t₀ : ℂ) = ((Z (t₀ : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simp [hZ_real t₀ ht₀])
  have hL_exp : ∀ z ∈ Metric.ball z₀ R, Complex.exp (L z) = Z z := fun z hz ↦ by
    have h1 : Complex.exp (L₀ z) = Z z := hL₀_exp hz
    have h2 : Complex.exp (L₀ (t₀ : ℂ)) = Z (t₀ : ℂ) := hL₀_exp ht₀
    dsimp only [L]
    rw [Complex.exp_add, Complex.exp_sub, h1, h2, ← Complex.ofReal_exp, Real.exp_log hZt₀_pos,
      ← hZt₀_eq, div_mul_cancel₀ _ (hZ_nz _ ht₀)]
  have hL_re : ∀ z ∈ Metric.ball z₀ R, (L z).re = Real.log ‖Z z‖ := fun z hz ↦ by
    rw [← hL_exp z hz, Complex.norm_exp, Real.log_exp]
  have hI_conn : IsPreconnected {t : ℝ | (t : ℂ) ∈ Metric.ball z₀ R} := by
    have hconv : Convex ℝ {t : ℝ | (t : ℂ) ∈ Metric.ball z₀ R} := by
      intro a ha b hb u v hu hv huv
      have hconvB := convex_ball z₀ R
      have hmem := hconvB ha hb hu hv huv
      simpa only [Set.mem_ofPred_eq, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.real_smul] using hmem
    exact hconv.isPreconnected
  have hZ_pos_real : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball z₀ R → 0 < (Z (t : ℂ)).re := by
    intro t ht
    by_contra hle
    push Not at hle
    have hcont : ContinuousOn (fun s : ℝ ↦ (Z (s : ℂ)).re)
        {s : ℝ | (s : ℂ) ∈ Metric.ball z₀ R} :=
      Complex.continuous_re.comp_continuousOn
        (hZ.continuousOn.comp Complex.continuous_ofReal.continuousOn fun _ hs ↦ hs)
    have h0_mem :
        (0 : ℝ) ∈ (fun s : ℝ ↦ (Z (s : ℂ)).re) '' {s : ℝ | (s : ℂ) ∈ Metric.ball z₀ R} :=
      hI_conn.intermediate_value ht ht₀ hcont ⟨hle, hZt₀_pos.le⟩
    rcases h0_mem with ⟨s, hs, hs0⟩
    have hZs0 : Z (s : ℂ) = 0 := Complex.ext hs0 (hZ_real s hs)
    exact hZ_nz (s : ℂ) hs hZs0
  have hL_real : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball z₀ R →
      L (t : ℂ) = (Real.log (Z (t : ℂ)).re : ℂ) := by
    intro t ht
    have hpos := hZ_pos_real t ht
    have hre_t : (L (t : ℂ)).re = Real.log (Z (t : ℂ)).re := by
      rw [hL_re (t : ℂ) ht]
      have hZt : Z (t : ℂ) = ((Z (t : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hZ_real t ht])
      rw [hZt, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, Complex.ofReal_re]
    have him_t : (L (t : ℂ)).im = 0 := by
      have hint : ∀ s : ℝ, (s : ℂ) ∈ Metric.ball z₀ R →
          ∃ k : ℤ, (L (s : ℂ)).im / (2 * Real.pi) = (k : ℝ) := fun s hs ↦ by
        have hpos_s := hZ_pos_real s hs
        have hZs : Z (s : ℂ) = ((Z (s : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hZ_real s hs])
        have hexp_eq : Complex.exp (L (s : ℂ)) = Complex.exp (Real.log (Z (s : ℂ)).re : ℂ) := by
          rw [hL_exp (s : ℂ) hs, ← Complex.ofReal_exp, Real.exp_log hpos_s, ← hZs]
        rcases Complex.exp_eq_exp_iff_exists_int.mp hexp_eq with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have him : (L (s : ℂ)).im = (k : ℝ) * (2 * Real.pi) := by
          have h := congrArg Complex.im hk
          simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using h
        have h2pi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
        rw [him, mul_div_cancel_right₀ _ h2pi]
      by_contra hne
      rcases hint t ht with ⟨k, hk⟩
      have hcont_im : ContinuousOn (fun s : ℝ ↦ (L (s : ℂ)).im / (2 * Real.pi))
          {s : ℝ | (s : ℂ) ∈ Metric.ball z₀ R} :=
        (Complex.continuous_im.comp_continuousOn
          (hL_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
            fun _ hs ↦ hs)).div_const _
      have ht₀_val : (L (t₀ : ℂ)).im / (2 * Real.pi) = 0 := by simp [L]
      have hk_ne : k ≠ 0 := fun hk0 ↦ by
        rw [hk0, Int.cast_zero, div_eq_zero_iff] at hk
        exact hne (hk.resolve_right (by positivity))
      have hhalf_mem : ∃ s : ℝ, (s : ℂ) ∈ Metric.ball z₀ R ∧
          (L (s : ℂ)).im / (2 * Real.pi) =
            if (0 : ℤ) < k then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
        by_cases hkpos : (0 : ℤ) < k
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
          have hmem : (1 / 2 : ℝ) ∈ (fun s : ℝ ↦ (L (s : ℂ)).im / (2 * Real.pi)) ''
              {s : ℝ | (s : ℂ) ∈ Metric.ball z₀ R} :=
            hI_conn.intermediate_value ht₀ ht hcont_im ⟨by linarith, by linarith⟩
          rcases hmem with ⟨s, hs, hsval⟩
          exact ⟨s, hs, by simp [hkpos, hsval]⟩
        · have hkneg : k ≤ -1 := by omega
          have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
          have hmem : (-(1 / 2 : ℝ)) ∈ (fun s : ℝ ↦ (L (s : ℂ)).im / (2 * Real.pi)) ''
              {s : ℝ | (s : ℂ) ∈ Metric.ball z₀ R} :=
            hI_conn.intermediate_value ht ht₀ hcont_im ⟨by linarith, by linarith⟩
          rcases hmem with ⟨s, hs, hsval⟩
          exact ⟨s, hs, by simp [hkpos, hsval]⟩
      rcases hhalf_mem with ⟨s, hs, hsval⟩
      rcases hint s hs with ⟨m, hm⟩
      rw [hsval] at hm
      split_ifs at hm
      · have : (2 : ℤ) * m = 1 := by exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 1 by linarith)
        omega
      · have : (2 : ℤ) * m = -1 := by exact_mod_cast (show (2 : ℝ) * (m : ℝ) = -1 by linarith)
        omega
    exact Complex.ext hre_t (by simpa using him_t)
  exact ⟨L, hL_diff, hL_exp, hL_re, fun t ht ↦ ⟨hZ_pos_real t ht, hL_real t ht⟩⟩

end ComplexAnalysisTools

/-! ### 2. General Sharpness Theorem (`sharpness_zero_free_disk`) -/

section GeneralSharpness

private lemma isProbabilityMeasure_rrgMeasure_ev' {d : ℕ} (hd : 3 ≤ d) :
    ∀ᶠ n in admissibleFilter d, IsProbabilityMeasure (rrgMeasure d n) := by
  obtain ⟨p₀, hp₀, hsimp⟩ := simplicity_prob_lower hd
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _),
    Filter.mem_inf_of_left hsimp] with n hadm hsp
  have : IsProbabilityMeasure (cmMeasure d n) := isProbabilityMeasure_cmMeasure hadm
  have hPA_ne : (cmMeasure d n) {σ | SimpleGraph.IsSimplePairing σ} ≠ 0 := fun h0 ↦
    (lt_of_lt_of_le hp₀ (hsp hadm)).ne' (by rw [Measure.real, h0, ENNReal.toReal_zero])
  have : IsProbabilityMeasure
      ((cmMeasure d n)[|{σ : RegPairing d n | SimpleGraph.IsSimplePairing σ}]) :=
    cond_isProbabilityMeasure hPA_ne
  rw [← map_cond_isSimplePairing_cmMeasure d n]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

private lemma tendsto_rrg_prescribedDegreeSet {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun n ↦ (rrgMeasure d n).real (SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)))
      (admissibleFilter d) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [isProbabilityMeasure_rrgMeasure_ev' hd] with n _
  have hcompl :
      (rrgMeasure d n).real (SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d))ᶜ = 0 := by
    rw [Measure.real, rrgMeasure, SimpleGraph.uniformPrescribedDegreeMeasure_def,
      ProbabilityTheory.uniformOn, ProbabilityTheory.cond, smul_apply,
      Measure.restrict_apply (Set.toFinite _).measurableSet, Set.compl_inter_self, measure_empty,
      smul_zero, ENNReal.toReal_zero]
  have hadd := measureReal_add_measureReal_compl (μ := rrgMeasure d n)
    (s := SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)) (Set.toFinite _).measurableSet
  rw [hcompl, add_zero, probReal_univ] at hadd
  exact hadd.symm

/-- **General Sharpness of Zero-Free Disks (Remark 4.4)**:
let `D₀ = Metric.ball (t_* : ℂ) R` (`R > 0`) carry a holomorphic free-energy prediction `φ` that is
real on `D₀ ∩ ℝ`. Suppose `Z n G` is holomorphic on `D₀`, real on `D₀ ∩ ℝ`, uniformly bounded above
by `exp (C * n)` on `D₀`, and bounded below by `exp (-C * n)` at a real basepoint `t₀ ∈ D₀` for all
`d`-regular graphs `G`. If `n⁻¹ log (Z n G (ts k)).re →_p (φ (ts k)).re` along a sequence
`ts k → t₀` (`ts k ≠ t₀`) in `D₀ ∩ ℝ`, while `n⁻¹ log (Z n G t₁).re ≤ (φ t₁).re - ε₁` with
probability `→ 1` at a point `t₁ ∈ D₀ ∩ ℝ` (`ε₁ > 0`), then the probability that `Z n G` is
zero-free on `D₀` tends to `0` along `admissibleFilter d`. -/
theorem sharpness_zero_free_disk {d : ℕ} (hd : 3 ≤ d) {t_star R C t₀ t₁ ε₁ : ℝ}
    (hR : 0 < R)
    (ht₀ : (t₀ : ℂ) ∈ Metric.ball (t_star : ℂ) R)
    (ht₁ : (t₁ : ℂ) ∈ Metric.ball (t_star : ℂ) R)
    (hε₁ : 0 < ε₁)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (t_star : ℂ) R))
    (hφ_real : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (t_star : ℂ) R → (φ (t : ℂ)).im = 0)
    (Z : ∀ n, SimpleGraph (Fin n) → ℂ → ℂ)
    (hZ_holo : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      DifferentiableOn ℂ (Z n G) (Metric.ball (t_star : ℂ) R))
    (hZ_real : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (t_star : ℂ) R → (Z n G (t : ℂ)).im = 0)
    (hZ_upper : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      ∀ z ∈ Metric.ball (t_star : ℂ) R, ‖Z n G z‖ ≤ Real.exp (C * (n : ℝ)))
    (hZ_t₀_lower : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      Real.exp (-C * (n : ℝ)) ≤ (Z n G (t₀ : ℂ)).re)
    {ts : ℕ → ℝ} (hts_mem : ∀ k, (ts k : ℂ) ∈ Metric.ball (t_star : ℂ) R)
    (hts_ne : ∀ k, ts k ≠ t₀) (hts_lim : Tendsto ts atTop (𝓝 t₀))
    (hRS : ∀ k : ℕ, ∀ ε > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (Z n G (ts k : ℂ)).re ∧
        |Real.log (Z n G (ts k : ℂ)).re / (n : ℝ) - (φ (ts k : ℂ)).re| < ε})
      (admissibleFilter d) (𝓝 1))
    (hRSB : Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        Real.log (Z n G (t₁ : ℂ)).re / (n : ℝ) ≤ (φ (t₁ : ℂ)).re - ε₁})
      (admissibleFilter d) (𝓝 1)) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (t_star : ℂ) R, Z n G z ≠ 0})
      (admissibleFilter d) (𝓝 0) := by
  let D₀ : Set ℂ := Metric.ball (t_star : ℂ) R
  let D₀_open : Opens ℂ := ⟨D₀, Metric.isOpen_ball⟩
  let ZF : ∀ n, Set (SimpleGraph (Fin n)) := fun n ↦ {G | ∀ z ∈ D₀, Z n G z ≠ 0}
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  rcases hnot with ⟨η, hη, hfreq⟩
  have hη_sub : ∀ N : ℕ, ∃ n ≥ N, AdmissibleN d n ∧ η ≤ (rrgMeasure d n).real (ZF n) := by
    intro N
    rw [Filter.frequently_iff] at hfreq
    have hmem : {n : ℕ | N ≤ n ∧ AdmissibleN d n} ∈ admissibleFilter d :=
      Filter.inter_mem (Filter.mem_inf_of_left (Filter.eventually_ge_atTop N))
        (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    rcases hfreq hmem with ⟨n, ⟨hnN, hadm⟩, hdist⟩
    refine ⟨n, hnN, hadm, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  -- Diagonal selection of zero-free graphs with RS convergence at `ts 0..m` and RSB gap at `t₁`.
  have hdiag : ∀ m : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      AdmissibleN d n ∧
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) ∧
      G ∈ ZF n ∧
      Real.log (Z n G (t₁ : ℂ)).re / (n : ℝ) ≤ (φ (t₁ : ℂ)).re - ε₁ ∧
      ∀ k ≤ m, 0 < (Z n G (ts k : ℂ)).re ∧
        |Real.log (Z n G (ts k : ℂ)).re / (n : ℝ) - (φ (ts k : ℂ)).re| <
          1 / ((m : ℝ) + 1) := by
    intro m
    let Good : ∀ n, Set (SimpleGraph (Fin n)) := fun n ↦
      ⋂ i ∈ (Finset.range (m + 3)),
        if i = 0 then SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)
        else if i = 1 then
          {G | Real.log (Z n G (t₁ : ℂ)).re / (n : ℝ) ≤ (φ (t₁ : ℂ)).re - ε₁}
        else
          {G | 0 < (Z n G (ts (i - 2) : ℂ)).re ∧
            |Real.log (Z n G (ts (i - 2) : ℂ)).re / (n : ℝ) - (φ (ts (i - 2) : ℂ)).re| <
              1 / ((m : ℝ) + 1)}
    have hGood_lim : Tendsto (fun n ↦ (rrgMeasure d n).real (Good n))
        (admissibleFilter d) (𝓝 1) := by
      refine tendsto_rrg_biInter_of_finset hd (Finset.range (m + 3)) fun i _ ↦ ?_
      split_ifs
      · exact tendsto_rrg_prescribedDegreeSet hd
      · exact hRSB
      · exact hRS (i - 2) (1 / ((m : ℝ) + 1)) (by positivity)
    have hev := (isProbabilityMeasure_rrgMeasure_ev' hd).and
      (hGood_lim.eventually (lt_mem_nhds (show 1 - η / 2 < 1 by linarith)))
    rw [admissibleFilter, Filter.eventually_inf_principal] at hev
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    obtain ⟨n, hnN, hadm, hZF_ge⟩ := hη_sub N
    obtain ⟨hprob, hGood_gt⟩ := hN n hnN hadm
    have hpos_inter : 0 < (rrgMeasure d n).real (ZF n ∩ Good n) := by
      have h1 := measureReal_add_measureReal_compl (μ := rrgMeasure d n) (s := ZF n)
        (Set.toFinite _).measurableSet
      have h2 := measureReal_add_measureReal_compl (μ := rrgMeasure d n) (s := Good n)
        (Set.toFinite _).measurableSet
      have h3 := measureReal_add_measureReal_compl (μ := rrgMeasure d n) (s := ZF n ∩ Good n)
        (Set.toFinite _).measurableSet
      rw [probReal_univ] at h1 h2 h3
      have hu : (rrgMeasure d n).real (ZF n ∩ Good n)ᶜ ≤
          (rrgMeasure d n).real (ZF n)ᶜ + (rrgMeasure d n).real (Good n)ᶜ := by
        rw [Set.compl_inter]; exact measureReal_union_le _ _
      linarith
    have hne : (ZF n ∩ Good n).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hpos_inter
      exact lt_irrefl 0 hpos_inter
    rcases hne with ⟨G, hG_ZF, hG_Good⟩
    simp only [Good, Set.mem_iInter, Finset.mem_range] at hG_Good
    have hG_reg : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) := by
      simpa using hG_Good 0 (by omega)
    have hG_rsb : Real.log (Z n G (t₁ : ℂ)).re / (n : ℝ) ≤ (φ (t₁ : ℂ)).re - ε₁ := by
      simpa using hG_Good 1 (by omega)
    have hG_rs : ∀ k ≤ m, 0 < (Z n G (ts k : ℂ)).re ∧
        |Real.log (Z n G (ts k : ℂ)).re / (n : ℝ) - (φ (ts k : ℂ)).re| <
          1 / ((m : ℝ) + 1) := fun k hk ↦ by
      have h := hG_Good (k + 2) (by omega)
      have h0 : k + 2 ≠ 0 := by omega
      have h1 : k + 2 ≠ 1 := by omega
      simpa [h0, h1] using h
    exact ⟨n, G, hadm, hG_reg, hG_ZF, hG_rsb, hG_rs⟩
  choose ns Gs hns_adm hGs_reg hGs_ZF hGs_rsb hGs_rs using hdiag
  -- Build the normalized holomorphic free-energy sequence `F : ℕ → HoloSpace D₀_open`.
  have hlog_seq : ∀ m : ℕ, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D₀ ∧
      (∀ z ∈ D₀, (f z).re ≤ C) ∧ ‖f (t₀ : ℂ)‖ ≤ C ∧
      ∀ t : ℝ, (t : ℂ) ∈ D₀ →
        f (t : ℂ) = ((Real.log (Z (ns m) (Gs m) (t : ℂ)).re / (ns m : ℝ) : ℝ) : ℂ) := by
    intro m
    have hn_pos : (0 : ℝ) < (ns m : ℝ) := by
      have := (hns_adm m).1; have := (hns_adm m).2.1
      exact Nat.cast_pos.mpr (by omega)
    have hZt₀_pos : 0 < (Z (ns m) (Gs m) (t₀ : ℂ)).re :=
      lt_of_lt_of_le (Real.exp_pos _) (hZ_t₀_lower (ns m) (Gs m) (hGs_reg m))
    obtain ⟨L, hL_diff, _, hL_re, hL_real⟩ := exists_holomorphic_log_on_ball hR ht₀
      (hZ_holo (ns m) (Gs m) (hGs_reg m)) (hGs_ZF m)
      (hZ_real (ns m) (Gs m) (hGs_reg m)) hZt₀_pos
    let f : ℂ → ℂ := fun z ↦ ((1 / (ns m : ℝ) : ℝ) : ℂ) * L z
    refine ⟨f, (differentiableOn_const _).mul hL_diff, fun z hz ↦ ?_, ?_, fun t ht ↦ ?_⟩
    · dsimp only [f]
      rw [Complex.re_ofReal_mul, hL_re z hz]
      have hlog_le : Real.log ‖Z (ns m) (Gs m) z‖ ≤ C * (ns m : ℝ) := by
        rw [← Real.log_exp (C * (ns m : ℝ))]
        exact Real.log_le_log (norm_pos_iff.mpr (hGs_ZF m z hz))
          (hZ_upper (ns m) (Gs m) (hGs_reg m) z hz)
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hn_pos]
      exact hlog_le
    · have hft₀ : f (t₀ : ℂ) =
          ((Real.log (Z (ns m) (Gs m) (t₀ : ℂ)).re / (ns m : ℝ) : ℝ) : ℂ) := by
        dsimp only [f]; rw [(hL_real t₀ ht₀).2, ← Complex.ofReal_mul, one_div_mul_eq_div]
      rw [hft₀, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hlo : -C * (ns m : ℝ) ≤ Real.log (Z (ns m) (Gs m) (t₀ : ℂ)).re := by
        rw [← Real.log_exp (-C * (ns m : ℝ))]
        exact Real.log_le_log (Real.exp_pos _) (hZ_t₀_lower (ns m) (Gs m) (hGs_reg m))
      have hhi : Real.log (Z (ns m) (Gs m) (t₀ : ℂ)).re ≤ C * (ns m : ℝ) := by
        rw [← Real.log_exp (C * (ns m : ℝ))]
        refine Real.log_le_log hZt₀_pos ?_
        have hre_le : (Z (ns m) (Gs m) (t₀ : ℂ)).re ≤ ‖Z (ns m) (Gs m) (t₀ : ℂ)‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        exact hre_le.trans (hZ_upper (ns m) (Gs m) (hGs_reg m) (t₀ : ℂ) ht₀)
      exact ⟨(le_div_iff₀ hn_pos).mpr hlo, (div_le_iff₀ hn_pos).mpr hhi⟩
    · dsimp only [f]
      rw [(hL_real t ht).2, ← Complex.ofReal_mul, one_div_mul_eq_div]
  choose fs hfs_diff hfs_re hfs_t₀ hfs_real using hlog_seq
  let F : ℕ → HoloSpace D₀_open := fun m ↦
    TauCeti.HolomorphicFunctions.of D₀_open (fs m) (hfs_diff m)
  have hF_ext : ∀ m z, z ∈ D₀ → extend (F m) z = fs m z := fun m z hz ↦
    (extend_apply (F m) ⟨z, hz⟩).trans (TauCeti.HolomorphicFunctions.of_apply _ _ ⟨z, hz⟩)
  -- Apply Borel–Carathéodory on a compact exhaustion + Montel compactness.
  obtain ⟨K, hK_comp, _, hK_sub, hK_cov, _⟩ := exists_compact_exhaustion_opens D₀_open
  have hB_ex : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, compactSupNorm (K j) (extend (F m)) ≤ B := by
    intro j
    obtain ⟨B₀, hB₀⟩ := borel_caratheodory_compact_bound hR ht₀ (hK_comp j) (hK_sub j)
    refine ⟨max 0 B₀, le_max_left _ _, fun m ↦ ?_⟩
    rw [compactSupNorm_le_iff (hK_comp j)
      ((differentiableOn_extend (F m)).continuousOn.mono (hK_sub j)) (le_max_left _ _)]
    intro z hz
    rw [hF_ext m z (hK_sub j hz)]
    exact (hB₀ (fs m) (hfs_diff m) (hfs_re m) (hfs_t₀ m) z hz).trans (le_max_right _ _)
  choose B _ hB_le using hB_ex
  let S : Set (HoloSpace D₀_open) := {g | ∀ j, compactSupNorm (K j) (extend g) ≤ B j}
  have hS_comp : IsCompact S := isCompact_of_compactSupNorm_le hK_comp hK_sub hK_cov B
  have hF_le : Filter.map F atTop ≤ Filter.principal S :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun m j ↦ hB_le j m)
  obtain ⟨F_lim, _, hclust⟩ := hS_comp hF_le
  -- Identify `extend F_lim = φ` on `D₀` via `ts k → t₀` and the identity theorem.
  have heq_ts : ∀ k : ℕ, extend F_lim (ts k : ℂ) = φ (ts k : ℂ) := fun k ↦ by
    have hclust_k : ClusterPt (extend F_lim (ts k : ℂ))
        (Filter.map (fun m ↦ fs m (ts k : ℂ)) atTop) := by
      have h1 := hclust.map (continuous_extend_eval_holo D₀_open (ts k : ℂ)).continuousAt
        tendsto_map
      rw [Filter.map_map] at h1
      have hfun : (fun m ↦ extend (F m) (ts k : ℂ)) = (fun m ↦ fs m (ts k : ℂ)) :=
        funext fun m ↦ hF_ext m (ts k : ℂ) (hts_mem k)
      rwa [Function.comp_def, hfun] at h1
    have hlim_φ : Tendsto (fun m ↦ fs m (ts k : ℂ)) atTop (𝓝 (φ (ts k : ℂ))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (max (k : ℝ) (1 / ε))
      refine ⟨M, fun m hm ↦ ?_⟩
      have hk_le : k ≤ m := by
        have : (k : ℝ) < (M : ℝ) := (le_max_left _ _).trans_lt hM
        have : k < M := by exact_mod_cast this
        omega
      have hφ_eq : φ (ts k : ℂ) = ((φ (ts k : ℂ)).re : ℂ) :=
        Complex.ext rfl (by simp [hφ_real (ts k) (hts_mem k)])
      rw [hfs_real m (ts k) (hts_mem k), hφ_eq, Complex.dist_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have hbd := (hGs_rs m k hk_le).2
      have hinv : 1 / ((m : ℝ) + 1) ≤ ε := by
        have h1 : 1 / ε < (M : ℝ) := (le_max_right _ _).trans_lt hM
        have h2 : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        rw [div_le_iff₀ (by positivity)]
        have h3 := (div_lt_iff₀ hε).mp h1
        nlinarith
      exact hbd.trans_le hinv
    exact eq_of_nhds_neBot (Filter.NeBot.mono hclust_k (inf_le_inf_left _ hlim_φ))
  have hacc : (t₀ : ℂ) ∈ closure ((Set.range fun k ↦ (ts k : ℂ)) \ {(t₀ : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have hev := (Complex.continuous_ofReal.continuousAt.tendsto.comp hts_lim).eventually
      (Metric.ball_mem_nhds (t₀ : ℂ) hδ)
    rcases Filter.eventually_atTop.mp hev with ⟨K₀, hK₀⟩
    refine ⟨(ts K₀ : ℂ), ⟨⟨K₀, rfl⟩, fun heq ↦ hts_ne K₀ (Complex.ofReal_injective heq)⟩, ?_⟩
    simpa [Metric.mem_ball, dist_comm] using hK₀ K₀ le_rfl
  have heq_D₀ : EqOn (extend F_lim) φ D₀ :=
    prop_identity Metric.isOpen_ball (convex_ball (t_star : ℂ) R).isPreconnected
      (differentiableOn_extend F_lim) hφ ht₀ hacc
      (by rintro _ ⟨k, rfl⟩; exact heq_ts k)
  -- Contradiction at the RSB point `t₁ ∈ D₀`.
  have hclust_t₁ : ClusterPt (φ (t₁ : ℂ)).re
      (Filter.map (fun m ↦ (fs m (t₁ : ℂ)).re) atTop) := by
    have hcont : Continuous (fun g : HoloSpace D₀_open ↦ (extend g (t₁ : ℂ)).re) :=
      Complex.continuous_re.comp (continuous_extend_eval_holo D₀_open (t₁ : ℂ))
    have h1 := hclust.map hcont.continuousAt tendsto_map
    rw [Filter.map_map, heq_D₀ ht₁] at h1
    have hfun : (fun m ↦ (extend (F m) (t₁ : ℂ)).re) = (fun m ↦ (fs m (t₁ : ℂ)).re) :=
      funext fun m ↦ congrArg Complex.re (hF_ext m (t₁ : ℂ) ht₁)
    rwa [Function.comp_def, hfun] at h1
  have hle_t₁ : Filter.map (fun m ↦ (fs m (t₁ : ℂ)).re) atTop ≤
      Filter.principal (Set.Iic ((φ (t₁ : ℂ)).re - ε₁)) :=
    Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun m ↦ by
      rw [Set.mem_Iic, hfs_real m t₁ ht₁, Complex.ofReal_re]
      exact hGs_rsb m)
  have hmem_Iic : (φ (t₁ : ℂ)).re ∈ Set.Iic ((φ (t₁ : ℂ)).re - ε₁) := by
    rw [← isClosed_Iic.closure_eq, mem_closure_iff_clusterPt]
    exact Filter.NeBot.mono hclust_t₁ (inf_le_inf_left _ hle_t₁)
  linarith [Set.mem_Iic.mp hmem_Iic]

end GeneralSharpness

/-! ### 3. Model Instantiations (Remark 4.4: Hardcore, Antiferromagnetic Potts, and Ising) -/

section ModelSharpness

private lemma isThermoRS_to_rrg_prob {Ω : Type*} [Fintype Ω] (bk : BetheKernel Ω) {d : ℕ}
    (hd : 3 ≤ d) {t : ℝ} {Z : ∀ n, SimpleGraph (Fin n) → ℂ → ℂ}
    (hcanon : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      Z n G (t : ℂ) = canonicalPartitionFn bk G (t : ℂ))
    (hTRS : IsThermoRS bk d t) :
    ∀ ε > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (Z n G (t : ℂ)).re ∧
        |Real.log (Z n G (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re| < ε})
      (admissibleFilter d) (𝓝 1) := by
  intro ε hε
  have hgood_can : Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
        |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re| < ε})
      (admissibleFilter d) (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 - (rrgMeasure d n).real
        {G : SimpleGraph (Fin n) | ¬ (0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
          |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re| < ε)})
        (admissibleFilter d) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hTRS ε hε)
    refine h1.congr' ?_
    filter_upwards [isProbabilityMeasure_rrgMeasure_ev' hd] with n _
    have hadd := measureReal_add_measureReal_compl (μ := rrgMeasure d n)
      (s := {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
        |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re| < ε})
      (Set.toFinite _).measurableSet
    rw [probReal_univ] at hadd
    have hceq :
        {G : SimpleGraph (Fin n) | ¬ (0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
          |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) -
            (bk.φ (t : ℂ)).re| < ε)} =
        {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
          |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) -
            (bk.φ (t : ℂ)).re| < ε}ᶜ := rfl
    rw [hceq]; linarith
  have hinter := tendsto_rrg_biInter_of_finset hd ({true, false} : Finset Bool)
    (A := fun b n ↦ if b then SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d)
      else {G : SimpleGraph (Fin n) | 0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
        |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re| < ε})
    (fun b _ ↦ by
      cases b
      · simpa using hgood_can
      · simpa using tendsto_rrg_prescribedDegreeSet hd)
  refine tendsto_rrg_of_subset hd (fun n G hG ↦ ?_) hinter
  simp only [Set.mem_iInter, Finset.mem_insert, Finset.mem_singleton] at hG
  have hGdeg : G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) :=
    by simpa using hG true (Or.inl rfl)
  have hGcan : 0 < (canonicalPartitionFn bk G (t : ℂ)).re ∧
      |Real.log (canonicalPartitionFn bk G (t : ℂ)).re / (n : ℝ) - (bk.φ (t : ℂ)).re| < ε :=
    by simpa using hG false (Or.inr rfl)
  simpa [hcanon n G hGdeg] using hGcan

/-- **Hardcore zero-free sharpness (Remark 4.4)**: for `d ≥ 3` and every `r > 0`, under
`LelargeOulamara2018Hyp` and thermodynamic replica symmetry on `(0, alphaRSB d)`, the probability
under `rrgMeasure d n` that `hardcoreZ d G` is zero-free on `Metric.ball (alphaRSB d : ℂ) r`
tends to `0` along `admissibleFilter d`. -/
theorem hardcore_zero_free_sharpness (hLO : LelargeOulamara2018Hyp) {d : ℕ} (hd : 3 ≤ d)
    (hTRS : ∀ α : ℝ, 0 < α → α < alphaRSB d → IsThermoRS (hardcoreKernel d) d α)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball (alphaRSB d : ℂ) r, hardcoreZ d G z ≠ 0})
      (admissibleFilter d) (𝓝 0) := by
  have hα_pos : 0 < alphaRSB d := alphaRSB_pos hd
  have hα_half : alphaRSB d < 1 / 2 := alphaRSB_lt_half hd
  let R : ℝ := min r ((1 / 2 - alphaRSB d) / 2)
  have hR : 0 < R := lt_min hr (by linarith)
  have hR_half : alphaRSB d + R < 1 / 2 := by
    have : R ≤ (1 / 2 - alphaRSB d) / 2 := min_le_right _ _
    linarith
  have hR_le_r : R ≤ r := min_le_left _ _
  have hre_lt_half : ∀ z ∈ Metric.ball (alphaRSB d : ℂ) R, z.re < 1 / 2 := fun z hz ↦ by
    have habs : |z.re - alphaRSB d| ≤ ‖z - (alphaRSB d : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z - (alphaRSB d : ℂ))
    have hlt : ‖z - (alphaRSB d : ℂ)‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    linarith [(abs_le.mp habs).2]
  have h1m2_ne : ∀ z ∈ Metric.ball (alphaRSB d : ℂ) R, 1 - 2 * z ≠ 0 := fun z hz h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith [hre_lt_half z hz]
  have hφ_diff : DifferentiableOn ℂ (hardcorePhi d) (Metric.ball (alphaRSB d : ℂ) R) := by
    intro z hz
    have hrz := hre_lt_half z hz
    have h1z : 1 - z ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have h2z : 1 - 2 * z ∈ Complex.slitPlane := Or.inl (by simp; linarith)
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ ((d : ℂ) - 1) * Complex.log (1 - w)) z :=
      (differentiableAt_const _).mul
        (((differentiableAt_const 1).sub differentiableAt_id).clog h1z)
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (d : ℂ) / 2 * Complex.log (1 - 2 * w)) z :=
      (differentiableAt_const _).mul
        (((differentiableAt_const 1).sub
          ((differentiableAt_const 2).mul differentiableAt_id)).clog h2z)
    exact (h1.sub h2).differentiableWithinAt
  have hφ_real : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (alphaRSB d : ℂ) R →
      (hardcorePhi d (t : ℂ)).im = 0 := fun t ht ↦ by
    have hrt : t < 1 / 2 := by simpa using hre_lt_half (t : ℂ) ht
    dsimp only [hardcorePhi]
    have h1 : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    have h2 : (1 : ℂ) - 2 * (t : ℂ) = ((1 - 2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_log (by linarith), ← Complex.ofReal_log (by linarith)]
    simp [Complex.sub_im, Complex.mul_im]
  have hlam_diff : DifferentiableOn ℂ (hardcoreFugacity d) (Metric.ball (alphaRSB d : ℂ) R) := by
    unfold hardcoreFugacity
    refine (differentiableOn_id.mul
        (((differentiableOn_const 1).sub differentiableOn_id).pow _)).div
      (((differentiableOn_const 1).sub
        ((differentiableOn_const 2).mul differentiableOn_id)).pow _)
      (fun z hz ↦ pow_ne_zero _ (h1m2_ne z hz))
  have hZ_holo : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      DifferentiableOn ℂ (hardcoreZ d G) (Metric.ball (alphaRSB d : ℂ) R) := fun n G _ ↦ by
    have hfun : hardcoreZ d G = fun z ↦ ∑ I ∈ G.indepFinsets, (hardcoreFugacity d z) ^ I.card := by
      funext z
      rw [hardcoreZ_eq_hardcoreFugacityZ, hardcoreFugacityZ, SimpleGraph.mvIndependenceEval_def]
      simp [Finset.prod_const]
    rw [hfun]
    exact DifferentiableOn.fun_sum fun I _ ↦ hlam_diff.pow I.card
  have hZ_real : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (alphaRSB d : ℂ) R →
        (hardcoreZ d G (t : ℂ)).im = 0 := fun n G _ t ht ↦ by
    rw [hardcoreZ_eq_hardcoreFugacityZ, hardcoreFugacityZ, SimpleGraph.mvIndependenceEval_def]
    simp only [Finset.prod_const, Complex.im_sum]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    have hlamR : hardcoreFugacity d (t : ℂ) =
        ((t * (1 - t) ^ (d - 1) / (1 - 2 * t) ^ d : ℝ) : ℂ) := by
      unfold hardcoreFugacity; push_cast; rfl
    rw [hlamR, ← Complex.ofReal_pow, Complex.ofReal_im]
  -- Uniform fugacity modulus bound on `Metric.ball (alphaRSB d) R`.
  let M_lam : ℝ := (1 / 2) * (3 / 2) ^ (d - 1) / (1 - 2 * (alphaRSB d + R)) ^ d
  have hden_lb : 0 < 1 - 2 * (alphaRSB d + R) := by linarith
  have hM_nn : 0 ≤ M_lam := by positivity
  let C : ℝ := Real.log (2 * max 1 M_lam)
  have hC_nn : 0 ≤ C := Real.log_nonneg (by linarith [le_max_left (1 : ℝ) M_lam])
  have hZ_upper : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      ∀ z ∈ Metric.ball (alphaRSB d : ℂ) R,
        ‖hardcoreZ d G z‖ ≤ Real.exp (C * (n : ℝ)) := fun n G _ z hz ↦ by
    have hdist : ‖z - (alphaRSB d : ℂ)‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hz_norm : ‖z‖ ≤ 1 / 2 := by
      have h1 : ‖z‖ ≤ ‖z - (alphaRSB d : ℂ)‖ + ‖(alphaRSB d : ℂ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - (alphaRSB d : ℂ)) (alphaRSB d : ℂ)
      rw [Complex.norm_of_nonneg hα_pos.le] at h1
      linarith
    have h1mz : ‖1 - z‖ ≤ 3 / 2 := by
      calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 3 / 2 := by rw [norm_one]; linarith
    have h1m2_ge : 1 - 2 * (alphaRSB d + R) ≤ ‖1 - 2 * z‖ := by
      have hre_z : z.re ≤ alphaRSB d + R := by
        have habs : |z.re - alphaRSB d| ≤ ‖z - (alphaRSB d : ℂ)‖ := by
          simpa using Complex.abs_re_le_norm (z - (alphaRSB d : ℂ))
        linarith [(abs_le.mp habs).2]
      have hre_1m2 : 1 - 2 * (alphaRSB d + R) ≤ (1 - 2 * z).re := by simp; linarith
      exact hre_1m2.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    have hlam_le : ‖hardcoreFugacity d z‖ ≤ M_lam := by
      unfold hardcoreFugacity
      rw [norm_div, norm_mul, norm_pow, norm_pow]
      have hnum : ‖z‖ * ‖1 - z‖ ^ (d - 1) ≤ (1 / 2) * (3 / 2) ^ (d - 1) :=
        mul_le_mul hz_norm (pow_le_pow_left₀ (norm_nonneg _) h1mz _) (by positivity) (by positivity)
      have hden : (1 - 2 * (alphaRSB d + R)) ^ d ≤ ‖1 - 2 * z‖ ^ d :=
        pow_le_pow_left₀ hden_lb.le h1m2_ge d
      exact div_le_div₀ (by positivity) hnum (pow_pos hden_lb d) hden
    rw [hardcoreZ_eq_hardcoreFugacityZ, hardcoreFugacityZ, SimpleGraph.mvIndependenceEval_def]
    calc ‖∑ I ∈ G.indepFinsets, ∏ _v ∈ I, hardcoreFugacity d z‖
        ≤ ∑ I ∈ G.indepFinsets, ‖hardcoreFugacity d z‖ ^ I.card := by
          simpa [Finset.prod_const, norm_pow] using norm_sum_le G.indepFinsets
            (fun I ↦ ∏ _v ∈ I, hardcoreFugacity d z)
      _ ≤ ∑ _I ∈ G.indepFinsets, (max 1 M_lam) ^ n := by
          refine Finset.sum_le_sum fun I _ ↦ ?_
          have h1 : ‖hardcoreFugacity d z‖ ^ I.card ≤ (max 1 M_lam) ^ I.card :=
            pow_le_pow_left₀ (norm_nonneg _) (hlam_le.trans (le_max_right _ _)) _
          have h2 : (max 1 M_lam) ^ I.card ≤ (max 1 M_lam) ^ n :=
            pow_le_pow_right₀ (le_max_left _ _)
              (by simpa [Fintype.card_fin] using Finset.card_le_univ I)
          exact h1.trans h2
      _ ≤ ∑ _I : Finset (Fin n), (max 1 M_lam) ^ n :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = (2 * max 1 M_lam) ^ n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      _ = Real.exp (C * (n : ℝ)) := by
          dsimp only [C]
          rw [mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by positivity)]
  -- Choose RS basepoint `t₀`, RS sequence `ts k → t₀`, and RSB point `t₁`.
  let δ : ℝ := min (R / 2) (alphaRSB d / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hR) (half_pos hα_pos)
  let t₀ : ℝ := alphaRSB d - δ
  have ht₀_pos : 0 < t₀ := by dsimp only [t₀]; linarith [min_le_right (R / 2) (alphaRSB d / 2)]
  have ht₀_lt : t₀ < alphaRSB d := by dsimp only [t₀]; linarith
  have ht₀_mem : (t₀ : ℂ) ∈ Metric.ball (alphaRSB d : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    have : δ ≤ R / 2 := min_le_left _ _
    constructor <;> dsimp only [t₀] <;> linarith
  let ts : ℕ → ℝ := fun k ↦ t₀ + δ / (2 * ((k : ℝ) + 2))
  have hts_bounds : ∀ k : ℕ, 0 < ts k ∧ ts k < alphaRSB d ∧
      (ts k : ℂ) ∈ Metric.ball (alphaRSB d : ℂ) R := fun k ↦ by
    have hk_pos : (0 : ℝ) < 2 * ((k : ℝ) + 2) := by positivity
    have hstep_pos : 0 < δ / (2 * ((k : ℝ) + 2)) := div_pos hδ_pos hk_pos
    have hstep_lt : δ / (2 * ((k : ℝ) + 2)) < δ := by
      rw [div_lt_iff₀ hk_pos]; nlinarith
    have h1 : 0 < ts k := by dsimp only [ts]; linarith
    have h2 : ts k < alphaRSB d := by dsimp only [ts, t₀]; linarith
    have h3 : (ts k : ℂ) ∈ Metric.ball (alphaRSB d : ℂ) R := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      have : δ ≤ R / 2 := min_le_left _ _
      constructor <;> dsimp only [ts, t₀] <;> linarith
    exact ⟨h1, h2, h3⟩
  have hts_ne : ∀ k, ts k ≠ t₀ := fun k heq ↦ by
    have hstep_pos : 0 < δ / (2 * ((k : ℝ) + 2)) := by positivity
    dsimp only [ts] at heq; linarith
  have hts_lim : Tendsto ts atTop (𝓝 t₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ δ / (2 * ((k : ℝ) + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two)
    simpa only [ts, add_zero] using (tendsto_const_nhds (x := t₀)).add h0
  have hZ_t₀_lower : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      Real.exp (-C * (n : ℝ)) ≤ (hardcoreZ d G (t₀ : ℂ)).re := fun n G _ ↦ by
    have h1 : (1 : ℝ) ≤ (hardcoreZ d G (t₀ : ℂ)).re := by
      rw [hardcoreZ_eq_hardcoreFugacityZ, hardcoreFugacityZ, SimpleGraph.mvIndependenceEval_def]
      have hlam_pos : 0 < t₀ * (1 - t₀) ^ (d - 1) / (1 - 2 * t₀) ^ d := by
        have h1mt : 0 < 1 - t₀ := by linarith
        have h1m2t : 0 < 1 - 2 * t₀ := by linarith
        positivity
      have hlamR : hardcoreFugacity d (t₀ : ℂ) =
          ((t₀ * (1 - t₀) ^ (d - 1) / (1 - 2 * t₀) ^ d : ℝ) : ℂ) := by
        unfold hardcoreFugacity; push_cast; rfl
      simp only [Finset.prod_const, hlamR, ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
      have hmem : (∅ : Finset (Fin n)) ∈ G.indepFinsets := by simp [SimpleGraph.mem_indepFinsets]
      simpa using Finset.single_le_sum (f := fun I : Finset (Fin n) ↦
        (t₀ * (1 - t₀) ^ (d - 1) / (1 - 2 * t₀) ^ d) ^ I.card)
        (fun I _ ↦ pow_nonneg hlam_pos.le I.card) hmem
    have hle1 : Real.exp (-C * (n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    exact hle1.trans h1
  let t₁ : ℝ := alphaRSB d + R / 2
  have ht₁_gt : alphaRSB d < t₁ := by dsimp only [t₁]; linarith
  have ht₁_half : t₁ < 1 / 2 := by dsimp only [t₁]; linarith
  have ht₁_mem : (t₁ : ℂ) ∈ Metric.ball (alphaRSB d : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> dsimp only [t₁] <;> linarith
  obtain ⟨_, _, ν, hν, hν_pos⟩ := hardcore_mem_witnessSet_of_alphaRSB_lt hd ht₁_gt ht₁_half
  obtain ⟨ε₁, hε₁, hRSB, _⟩ :=
    strict_free_energy_gap_hardcore hLO hd (hα_pos.trans ht₁_gt) ht₁_half hν hν_pos
  have hRS : ∀ k : ℕ, ∀ ε > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (hardcoreZ d G (ts k : ℂ)).re ∧
        |Real.log (hardcoreZ d G (ts k : ℂ)).re / (n : ℝ) - (hardcorePhi d (ts k : ℂ)).re| < ε})
      (admissibleFilter d) (𝓝 1) := fun k ↦ by
    have ⟨hk_pos, hk_lt, _⟩ := hts_bounds k
    exact isThermoRS_to_rrg_prob (hardcoreKernel d) hd
      (fun n G hG ↦ hardcoreZ_eq_canonical (by omega) hG
        (Complex.ofReal_ne_zero.mpr hk_pos.ne')
        (by exact_mod_cast (show (1 : ℝ) - ts k ≠ 0 by linarith))
        (by exact_mod_cast (show (1 : ℝ) - 2 * ts k ≠ 0 by linarith)))
      (hTRS (ts k) hk_pos hk_lt)
  have hsharp_R := sharpness_zero_free_disk hd hR ht₀_mem ht₁_mem hε₁ hφ_diff hφ_real
    (fun _ G z ↦ hardcoreZ d G z) hZ_holo hZ_real hZ_upper hZ_t₀_lower
    (fun k ↦ (hts_bounds k).2.2) hts_ne hts_lim hRS hRSB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsharp_R
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [isProbabilityMeasure_rrgMeasure_ev' hd] with n _
  exact measureReal_mono fun G hG z hz ↦ hG z (Metric.ball_subset_ball hR_le_r hz)

/-- **Antiferromagnetic Potts zero-free sharpness (Remark 4.4)**: for `d ≥ 3`, `q ≥ 2` with
`0 < betaRSB d q`, and every `r > 0`, under `CojaOghlanBipartitePottsHyp` and thermodynamic replica
symmetry on `(betaRSB d q, 1)`, the probability under `rrgMeasure d n` that `pottsPartitionFn G q`
is zero-free on `Metric.ball (betaRSB d q : ℂ) r` tends to `0` along `admissibleFilter d`. -/
theorem potts_zero_free_sharpness (hCKPZ : CojaOghlanBipartitePottsHyp) {d q : ℕ}
    (hd : 3 ≤ d) (hq : 2 ≤ q) (hβ_pos : 0 < betaRSB d q)
    (hTRS : ∀ β : ℝ, betaRSB d q < β → β < 1 → IsThermoRS (pottsKernel d q) d β)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) |
        ∀ z ∈ Metric.ball (betaRSB d q : ℂ) r, pottsPartitionFn G q z ≠ 0})
      (admissibleFilter d) (𝓝 0) := by
  have hβ_lt1 : betaRSB d q < 1 := betaRSB_lt_one hd hq
  let R : ℝ := min r (min (betaRSB d q / 2) ((1 - betaRSB d q) / 2))
  have hR : 0 < R := lt_min hr (lt_min (half_pos hβ_pos) (by linarith))
  have hR_le_r : R ≤ r := min_le_left _ _
  have hR_lo : 0 < betaRSB d q - R := by
    have : R ≤ betaRSB d q / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hR_hi : betaRSB d q + R < 1 := by
    have : R ≤ (1 - betaRSB d q) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hre_pos : ∀ z ∈ Metric.ball (betaRSB d q : ℂ) R, 0 < z.re := fun z hz ↦ by
    have habs : |z.re - betaRSB d q| ≤ ‖z - (betaRSB d q : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z - (betaRSB d q : ℂ))
    have hlt : ‖z - (betaRSB d q : ℂ)‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    linarith [(abs_le.mp habs).1]
  have hφ_diff : DifferentiableOn ℂ (pottsPhi d q) (Metric.ball (betaRSB d q : ℂ) R) := by
    intro z hz
    have hrz := hre_pos z hz
    have hq1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith
    have hslit : ((q : ℂ) - 1 + z) / (q : ℂ) ∈ Complex.slitPlane := by
      left
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
      have hnum : 0 < (((q : ℝ) : ℂ) - 1 + z).re := by simp; linarith
      exact div_pos hnum hqR
    have hinner : DifferentiableAt ℂ (fun w : ℂ ↦ ((q : ℂ) - 1 + w) / (q : ℂ)) z :=
      ((differentiableAt_const _).add differentiableAt_id).div_const _
    exact ((differentiableAt_const _).add
      ((differentiableAt_const _).mul (hinner.clog hslit))).differentiableWithinAt
  have hφ_real : ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (betaRSB d q : ℂ) R →
      (pottsPhi d q (t : ℂ)).im = 0 := fun t ht ↦ by
    have hrt : 0 < t := by simpa using hre_pos (t : ℂ) ht
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq
    have hnum_pos : 0 < ((q : ℝ) - 1 + t) / (q : ℝ) := div_pos (by linarith) hqR
    dsimp only [pottsPhi]
    have h1 : ((q : ℂ) - 1 + (t : ℂ)) / (q : ℂ) = ((((q : ℝ) - 1 + t) / (q : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    have hlogq : Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hqR.le]
    rw [Complex.add_im, Complex.mul_im, hlogq, h1, ← Complex.ofReal_log hnum_pos.le,
      Complex.ofReal_im, Complex.ofReal_im]
    simp
  have hZ_holo : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      DifferentiableOn ℂ (pottsPartitionFn G q) (Metric.ball (betaRSB d q : ℂ) R) := fun n G _ ↦ by
    unfold pottsPartitionFn
    exact DifferentiableOn.fun_sum fun σ _ ↦ differentiableOn_id.pow _
  have hZ_real : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      ∀ t : ℝ, (t : ℂ) ∈ Metric.ball (betaRSB d q : ℂ) R →
        (pottsPartitionFn G q (t : ℂ)).im = 0 := fun n G _ t _ ↦ by
    unfold pottsPartitionFn
    simp only [Complex.im_sum, ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]
  let t₀ : ℝ := betaRSB d q + R / 2
  have ht₀_gt : betaRSB d q < t₀ := by dsimp only [t₀]; linarith
  have ht₀_lt1 : t₀ < 1 := by dsimp only [t₀]; linarith
  have ht₀_pos : 0 < t₀ := hβ_pos.trans ht₀_gt
  have ht₀_mem : (t₀ : ℂ) ∈ Metric.ball (betaRSB d q : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> dsimp only [t₀] <;> linarith
  let C : ℝ := max (Real.log (q : ℝ)) (-(d : ℝ) * Real.log t₀)
  have hZ_upper : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      ∀ z ∈ Metric.ball (betaRSB d q : ℂ) R,
        ‖pottsPartitionFn G q z‖ ≤ Real.exp (C * (n : ℝ)) := fun n G _ z hz ↦ by
    have hz_norm : ‖z‖ ≤ 1 := by
      have h1 : ‖z‖ ≤ ‖z - (betaRSB d q : ℂ)‖ + ‖(betaRSB d q : ℂ)‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - (betaRSB d q : ℂ)) (betaRSB d q : ℂ)
      have hlt : ‖z - (betaRSB d q : ℂ)‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [Complex.norm_of_nonneg hβ_pos.le] at h1
      linarith
    have hlogq_le : Real.log (q : ℝ) ≤ C := le_max_left _ _
    unfold pottsPartitionFn
    calc ‖∑ σ : Fin n → Fin q, z ^ pottsMonoCount G σ‖
        ≤ ∑ σ : Fin n → Fin q, ‖z ^ pottsMonoCount G σ‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Fin n → Fin q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz_norm
      _ = (q : ℝ) ^ n := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_pow]
      _ = Real.exp (Real.log (q : ℝ) * (n : ℝ)) := by
          rw [mul_comm, Real.exp_nat_mul, Real.exp_log hqR]
      _ ≤ Real.exp (C * (n : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlogq_le (Nat.cast_nonneg n))
  have hZ_t₀_lower : ∀ n (G : SimpleGraph (Fin n)),
      G ∈ SimpleGraph.prescribedDegreeSet (fun _ : Fin n ↦ d) →
      Real.exp (-C * (n : ℝ)) ≤ (pottsPartitionFn G q (t₀ : ℂ)).re := fun n G hG ↦ by
    let σ₀ : Fin n → Fin q := fun _ ↦ ⟨0, by omega⟩
    have hmono_le : pottsMonoCount G σ₀ ≤ d * n := by
      let := Classical.decRel G.Adj
      have h1 : pottsMonoCount G σ₀ ≤ G.edgeFinset.card := by
        unfold pottsMonoCount
        refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℕ)) fun e _ ↦ ?_).trans_eq (by simp)
        induction e using Sym2.ind with
        | _ u v => simp only [Sym2.lift_mk]; split_ifs <;> omega
      have h2 : 2 * G.edgeFinset.card = d * n := by
        have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
        have hdeg : ∀ v : Fin n, G.degree v = d := fun v ↦ by
          have hv := SimpleGraph.mem_prescribedDegreeSet.mp hG v
          rwa [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset] at hv
        simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm n d] at hsum
        exact hsum.symm
      omega
    have hterm : t₀ ^ (d * n) ≤ (pottsPartitionFn G q (t₀ : ℂ)).re := by
      unfold pottsPartitionFn
      simp only [← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
      have hsingle := Finset.single_le_sum (f := fun σ : Fin n → Fin q ↦ t₀ ^ pottsMonoCount G σ)
        (fun σ _ ↦ pow_nonneg ht₀_pos.le _) (Finset.mem_univ σ₀)
      exact (pow_le_pow_of_le_one ht₀_pos.le ht₀_lt1.le hmono_le).trans hsingle
    have hC_ge : -(d : ℝ) * Real.log t₀ ≤ C := le_max_right _ _
    have hexp_le : Real.exp (-C * (n : ℝ)) ≤ t₀ ^ (d * n) := by
      have harg : -C * (n : ℝ) ≤ ((d * n : ℕ) : ℝ) * Real.log t₀ := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc Real.exp (-C * (n : ℝ))
          ≤ Real.exp (((d * n : ℕ) : ℝ) * Real.log t₀) := Real.exp_le_exp.mpr harg
        _ = t₀ ^ (d * n) := by rw [Real.exp_nat_mul, Real.exp_log ht₀_pos]
    exact hexp_le.trans hterm
  let ts : ℕ → ℝ := fun k ↦ t₀ - R / (4 * ((k : ℝ) + 2))
  have hts_bounds : ∀ k : ℕ, betaRSB d q < ts k ∧ ts k < 1 ∧
      (ts k : ℂ) ∈ Metric.ball (betaRSB d q : ℂ) R := fun k ↦ by
    have hk_pos : (0 : ℝ) < 4 * ((k : ℝ) + 2) := by positivity
    have hstep_pos : 0 < R / (4 * ((k : ℝ) + 2)) := div_pos hR hk_pos
    have hstep_lt : R / (4 * ((k : ℝ) + 2)) < R / 2 := by
      rw [div_lt_div_iff₀ hk_pos two_pos]; nlinarith
    have h1 : betaRSB d q < ts k := by dsimp only [ts, t₀]; linarith
    have h2 : ts k < 1 := by dsimp only [ts, t₀]; linarith
    have h3 : (ts k : ℂ) ∈ Metric.ball (betaRSB d q : ℂ) R := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> dsimp only [ts, t₀] <;> linarith
    exact ⟨h1, h2, h3⟩
  have hts_ne : ∀ k, ts k ≠ t₀ := fun k heq ↦ by
    have hstep_pos : 0 < R / (4 * ((k : ℝ) + 2)) := by positivity
    dsimp only [ts] at heq; linarith
  have hts_lim : Tendsto ts atTop (𝓝 t₀) := by
    have h0 : Tendsto (fun k : ℕ ↦ R / (4 * ((k : ℝ) + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    simpa only [ts, sub_zero] using (tendsto_const_nhds (x := t₀)).sub h0
  let t₁ : ℝ := betaRSB d q - R / 2
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith
  have ht₁_lt : t₁ < betaRSB d q := by dsimp only [t₁]; linarith
  have ht₁_mem : (t₁ : ℂ) ∈ Metric.ball (betaRSB d q : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> dsimp only [t₁] <;> linarith
  obtain ⟨_, _, ν, hν, hν_pos⟩ := potts_mem_witnessSet_of_lt_betaRSB hd hq ht₁_pos ht₁_lt
  obtain ⟨ε₁, hε₁, hRSB, _⟩ :=
    strict_free_energy_gap_potts hCKPZ hd hq ht₁_pos (ht₁_lt.trans hβ_lt1) hν hν_pos
  have hRS : ∀ k : ℕ, ∀ ε > 0, Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | 0 < (pottsPartitionFn G q (ts k : ℂ)).re ∧
        |Real.log (pottsPartitionFn G q (ts k : ℂ)).re / (n : ℝ) -
          (pottsPhi d q (ts k : ℂ)).re| < ε})
      (admissibleFilter d) (𝓝 1) := fun k ↦ by
    have ⟨hk_gt, hk_lt, _⟩ := hts_bounds k
    have hdenC : (q : ℂ) - 1 + (ts k : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < (q : ℝ) - 1 + ts k := by
        have : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq; linarith
      exact_mod_cast hpos.ne'
    exact isThermoRS_to_rrg_prob (pottsKernel d q) hd
      (fun n G hG ↦ pottsPartitionFn_eq_canonical (by omega) hG hdenC)
      (hTRS (ts k) hk_gt hk_lt)
  have hsharp_R := sharpness_zero_free_disk hd hR ht₀_mem ht₁_mem hε₁ hφ_diff hφ_real
    (fun _ G z ↦ pottsPartitionFn G q z) hZ_holo hZ_real hZ_upper hZ_t₀_lower
    (fun k ↦ (hts_bounds k).2.2) hts_ne hts_lim hRS hRSB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsharp_R
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [isProbabilityMeasure_rrgMeasure_ev' hd] with n _
  exact measureReal_mono fun G hG z hz ↦ hG z (Metric.ball_subset_ball hR_le_r hz)

/-- **Antiferromagnetic Ising zero-free sharpness (Remark 4.4 + Eq. 5)**: for `d ≥ 3` and every
`r > 0`, under `CojaOghlanBipartitePottsHyp`, `CojaOghlanLoickMezeiSorkin2022IsingHyp`, and
thermodynamic replica symmetry above the Kesten–Stigum threshold `(√(d - 1) - 1) / (√(d - 1) + 1)`,
the probability that `isingPartitionFn G` is zero-free on the disk of radius `r` around the
Kesten–Stigum threshold tends to `0`. -/
theorem ising_zero_free_sharpness (hCKPZ : CojaOghlanBipartitePottsHyp)
    (hIsing : CojaOghlanLoickMezeiSorkin2022IsingHyp) {d : ℕ} (hd : 3 ≤ d)
    (hTRS : ∀ β : ℝ,
      (Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) < β → β < 1 →
        IsThermoRS (pottsKernel d 2) d β)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (rrgMeasure d n).real
      {G : SimpleGraph (Fin n) | ∀ z ∈ Metric.ball
        (((Real.sqrt ((d : ℝ) - 1) - 1) / (Real.sqrt ((d : ℝ) - 1) + 1) : ℝ) : ℂ) r,
        isingPartitionFn G z ≠ 0})
      (admissibleFilter d) (𝓝 0) := by
  have heq := ising_betaRSB_eq hd hIsing
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have hs1 : 1 < Real.sqrt ((d : ℝ) - 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hβ_pos : 0 < betaRSB d 2 := by
    rw [heq]; exact div_pos (by linarith) (by linarith)
  have hTRS' : ∀ β : ℝ, betaRSB d 2 < β → β < 1 → IsThermoRS (pottsKernel d 2) d β := by
    rw [heq]; exact hTRS
  simpa only [heq, isingPartitionFn] using
    potts_zero_free_sharpness hCKPZ hd (le_refl 2) hβ_pos hTRS' hr

end ModelSharpness

end Papers.arxiv_2610_40510
