/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Hien Dang, Pratik Patil, and Alessandro Rinaldo, High-Dimensional Prediction with Covariate
Measurement Error: Minimax Rates and Spectral Instance Optimality (2026).
https://arxiv.org/abs/2612.42617v1 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted from the authors' Lean companion at https://pratikpatil.io/lean/measurement-error/.
-/

public import Papers.arxiv_2612_42617.EllipsoidDeviation
public import Papers.arxiv_2612_42617.GaussianCovarianceTail
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian covariance concentration at the ambient dimension scale

A maximal quarter-separated subset of the Euclidean unit ball covers the ball.
A volume comparison bounds its cardinality by 9^p. A union bound over this
finite set turns the scalar chi-square estimate into an operator norm estimate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set Metric
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace ENNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ}

private theorem quarter_separated_card_le (s : Finset (Feature p)) (hs : ∀ v ∈ s, ‖v‖ ≤ 1)
    (hsep : (s : Set (Feature p)).Pairwise (fun x y => 1 / 4 ≤ dist x y)) :
    s.card ≤ 9 ^ p := by
  let μ : Measure (Feature p) := Measure.addHaar
  let δ : ℝ := 1 / 8
  let R : ℝ := 9 / 8
  have hδ : 0 < δ := by norm_num [δ]
  have hR : 0 < R := by norm_num [R]
  have hdisj : (s : Set (Feature p)).PairwiseDisjoint (fun x => ball x δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    simpa only [show δ + δ = 1 / 4 by norm_num [δ]] using hsep hx hy hxy
  have hsub : (⋃ x ∈ s, ball x δ) ⊆ ball (0 : Feature p) R := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hs x hx, show δ + 1 = R by norm_num [δ, R]]
  have hvol : (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ p) * μ (ball 0 1) ≤
      ENNReal.ofReal (R ^ p) * μ (ball 0 1) := by
    calc _ = μ (⋃ x ∈ s, ball x δ) := by
           rw [measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)]
           simp only [μ.addHaar_ball_of_pos _ hδ, finrank_euclideanSpace, Fintype.card_fin,
             Finset.sum_const, nsmul_eq_mul, mul_assoc]
         _ ≤ μ (ball (0 : Feature p) R) := measure_mono hsub
         _ = _ := by rw [μ.addHaar_ball_of_pos _ hR, finrank_euclideanSpace, Fintype.card_fin]
  have h := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : Feature p) zero_lt_one).ne'
    measure_ball_lt_top.ne).mp hvol
  have h' := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le p) h
  have hc : (s.card : ℝ) ≤ (9 : ℝ) ^ p := by simpa [δ, R, div_eq_mul_inv, mul_pow] using h'
  exact_mod_cast hc

/-- The entire unit ball in dimension p admits an internal 1/4-net of size at most 9^p. -/
theorem exists_quarter_net (p : ℕ) :
    ∃ N : Finset (Feature p), N.card ≤ 9 ^ p ∧ (∀ v ∈ N, ‖v‖ ≤ 1) ∧
      ∀ v : Feature p, ‖v‖ ≤ 1 → ∃ w ∈ N, ‖v - w‖ ≤ 1 / 4 := by
  classical
  let G (s : Finset (Feature p)) := (∀ x ∈ s, ‖x‖ ≤ 1) ∧
    (s : Set (Feature p)).Pairwise (fun x y => 1 / 4 ≤ dist x y)
  let P (k : ℕ) := ∃ s : Finset (Feature p), G s ∧ s.card = k
  have h₀ : P 0 := ⟨∅, by simp [G], rfl⟩
  obtain ⟨N, hN, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le (9 ^ p)) h₀
  refine ⟨N, quarter_separated_card_le N hN.1 hN.2, hN.1, ?_⟩
  intro v hv
  by_contra! hfar
  have hnot : v ∉ N := fun hvN => by have := hfar v hvN; norm_num at this
  have hnew : G (insert v N) := by
    constructor
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      exacts [hv, hN.1 _ hw]
    · rw [Finset.coe_insert]
      apply hN.2.insert
      intro w hw _
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev w v]
      exact ⟨(hfar w hw).le, (hfar w hw).le⟩
  have hin := Nat.le_findGreatest (quarter_separated_card_le _ hnew.1 hnew.2)
    (show P (insert v N).card from ⟨insert v N, hnew, rfl⟩)
  rw [Finset.card_insert_of_notMem hnot, hcard] at hin
  omega

private theorem abs_quadraticLoss_le_norm (E : Covariance p) {v : Feature p} (hv : ‖v‖ ≤ 1) :
    |quadraticLoss E v| ≤ ‖E‖ := by
  let T := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) E
  rw [quadraticLoss, ← inner_toEuclideanCLM]
  change |⟪v, T v⟫| ≤ _
  calc
    _ ≤ ‖v‖ * ‖T v‖ := abs_real_inner_le_norm ..
    _ ≤ 1 * (‖T‖ * 1) := by gcongr; exact (T.le_opNorm v).trans (by gcongr)
    _ = _ := by rw [mul_one, one_mul]; rfl

private theorem abs_quadraticLoss_sub_le (E : Covariance p) {v w : Feature p}
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |quadraticLoss E v - quadraticLoss E w| ≤ 2 * ‖E‖ * ‖v - w‖ := by
  let T := toEuclideanCLM (𝕜 := ℝ) (n := Fin p) E
  simp only [quadraticLoss, ← inner_toEuclideanCLM]
  change |⟪v, T v⟫ - ⟪w, T w⟫| ≤ _
  have h : ⟪v, T v⟫ - ⟪w, T w⟫ = ⟪v - w, T v⟫ + ⟪w, T (v - w)⟫ := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [h]
  calc _ ≤ |⟪v-w, T v⟫| + |⟪w, T (v-w)⟫| := abs_add_le ..
       _ ≤ ‖v-w‖ * ‖T v‖ + ‖w‖ * ‖T (v-w)‖ := add_le_add (abs_real_inner_le_norm ..)
         (abs_real_inner_le_norm ..)
       _ ≤ ‖v-w‖ * (‖T‖ * 1) + 1 * (‖T‖ * ‖v-w‖) := by
           gcongr
           · exact (T.le_opNorm v).trans (by gcongr)
           · exact T.le_opNorm _
       _ = _ := by rw [show ‖T‖ = ‖E‖ from rfl]; ring

/-- A bound on the Rayleigh quotients of a quarter-net yields a bound on the operator norm. -/
theorem norm_le_of_quarter_net {E : Covariance p} (hE : E.IsHermitian)
    (N : Finset (Feature p)) (hN : ∀ w ∈ N, ‖w‖ ≤ 1)
    (hcover : ∀ v : Feature p, ‖v‖ ≤ 1 → ∃ w ∈ N, ‖v - w‖ ≤ 1 / 4) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ w ∈ N, |quadraticLoss E w| ≤ a) : ‖E‖ ≤ 2*a := by
  have hfull : ‖E‖ ≤ (1/2)*‖E‖ + a := by
    apply norm_le_of_quadraticLoss_bound hE (by positivity)
    intro v hv
    obtain ⟨w, hw, hdist⟩ := hcover v hv
    calc |quadraticLoss E v| ≤ |quadraticLoss E v - quadraticLoss E w| + |quadraticLoss E w| :=
           by simpa only [sub_add_cancel] using abs_add_le (quadraticLoss E v -
             quadraticLoss E w) (quadraticLoss E w)
         _ ≤ 2 * ‖E‖ * (1/4) + a :=
           add_le_add ((abs_quadraticLoss_sub_le E hv (hN w hw)).trans (by gcongr)) (h w hw)
         _ = _ := by ring
  linarith

/-- Unconditional covariance concentration for any finite positive semidefinite covariance.
The ambient dimension enters through the logarithm of the cardinality of a quarter-net. -/
theorem gaussianRows_covariance_tail_dimension {n p : ℕ} (hn : 0 < n) {B : Covariance p}
    (hB : B.PosSemidef) {u : ℝ} (hu : 1 ≤ u) :
    let z := (u + p * Real.log 9) / n
    gaussianRows n B {X | 24 * ‖B‖ * max (Real.sqrt z) z < ‖sampleCovariance X - B‖} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  classical
  let w := u + p * Real.log 9
  let z := w / n
  let m := 12 * max (Real.sqrt z) z
  have hw : 1 ≤ w := by
    have hl : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    exact hu.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hl))
  have hm : 0 ≤ m := by dsimp [m]; positivity
  obtain ⟨N, hcard, hN, hcov⟩ := exists_quarter_net p
  let bad (v : Feature p) := {X : Design n p | quadraticLoss B v * m <
    |quadraticLoss (sampleCovariance X - B) v|}
  have hsub : {X : Design n p | 24 * ‖B‖ * max (Real.sqrt z) z < ‖sampleCovariance X - B‖} ⊆
      ⋃ v ∈ N, bad v := by
    intro X hX
    by_contra hno
    have hbound (v : Feature p) (hv : v ∈ N) :
        |quadraticLoss (sampleCovariance X - B) v| ≤ ‖B‖ * m := by
      have hnot : X ∉ bad v := fun hbad => hno (mem_iUnion.2 ⟨v, mem_iUnion.2 ⟨hv, hbad⟩⟩)
      exact (le_of_not_gt hnot).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (abs_quadraticLoss_le_norm B (hN v hv))) hm)
    have hh := norm_le_of_quarter_net ((sampleCovariance_posSemidef
      X).isHermitian.sub hB.isHermitian)
      N hN hcov (mul_nonneg (norm_nonneg B) hm) hbound
    exact (not_lt_of_ge (hh.trans_eq (by dsimp [m]; ring))) hX
  calc
    _ ≤ gaussianRows n B (⋃ v ∈ N, bad v) := measure_mono hsub
    _ ≤ ∑ v ∈ N, gaussianRows n B (bad v) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ N, ENNReal.ofReal (Real.exp (-w)) :=
      Finset.sum_le_sum fun v _ => gaussianRows_directional_covariance_tail hn hB v hw
    _ = (N.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-w)) := by simp
    _ ≤ (9 : ℝ≥0∞) ^ p * ENNReal.ofReal (Real.exp (-w)) := by
      gcongr
      exact_mod_cast hcard
    _ = _ := by
      rw [show (9 : ℝ≥0∞) ^ p = ENNReal.ofReal ((9 : ℝ)^p) by simp,
        ← ENNReal.ofReal_mul (by positivity), show (9 : ℝ)^p = Real.exp ((p : ℝ) * Real.log 9) by
          rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)], ← Real.exp_add]
      congr 2
      dsimp [w]
      ring

private theorem log_nine_le_three : Real.log 9 ≤ 3 := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 9)).2
  have he : (5/2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (9 : ℝ) ≤ (5/2 : ℝ)^3 := by norm_num
       _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) he 3
       _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num

/-- The effective-rank scale follows unconditionally for covariances whose effective rank
is within a specified factor of the ambient dimension. -/
theorem gaussianRows_covariance_tail_of_dimension_le_effectiveRank {n p : ℕ} (hn : 0 < n)
    {B : Covariance p} (hB : B.PosSemidef) {κ : ℝ} (hκ : 1 ≤ κ)
    (hd : (p : ℝ) ≤ κ * (B.trace / ‖B‖)) :
    CovarianceTailBound (gaussianRows n B) (fun X => ‖sampleCovariance X - B‖)
      ((72 * κ) * ‖B‖) (B.trace / ‖B‖) n := by
  intro u hu
  let d := B.trace / ‖B‖
  let x := (d + u) / n
  let z := (u + p * Real.log 9) / n
  have hκ₀ : 0 ≤ κ := by linarith
  have hu₀ : 0 ≤ u := by linarith
  have hd₀ : 0 ≤ d := div_nonneg hB.trace_nonneg (norm_nonneg _)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hz : z ≤ (3 * κ) * x := by
    dsimp [z, x]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hp₃ := mul_le_mul_of_nonneg_left log_nine_le_three (Nat.cast_nonneg p)
    have huκ := mul_nonneg (sub_nonneg.mpr hκ) hu₀
    change (p : ℝ) ≤ κ * d at hd
    nlinarith
  have hs : Real.sqrt z ≤ (3 * κ) * Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, hz.trans ?_⟩
    rw [mul_pow, Real.sq_sqrt hx]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (3 * κ - 1)]) hx
  have hbase := gaussianRows_covariance_tail_dimension hn hB hu
  refine (measure_mono (fun X hX => ?_)).trans hbase
  change covarianceThreshold ((72 * κ) * ‖B‖) d n u < ‖sampleCovariance X - B‖ at hX
  change 24 * ‖B‖ * max (Real.sqrt z) z < ‖sampleCovariance X - B‖
  refine lt_of_le_of_lt ?_ hX
  change 24 * ‖B‖ * max (Real.sqrt z) z ≤ (72 * κ * ‖B‖) * max (Real.sqrt x) x
  calc _ ≤ (24 * ‖B‖) * max ((3*κ)*Real.sqrt x) ((3*κ)*x) := by gcongr
       _ = _ := by rw [← mul_max_of_nonneg _ _ (by positivity : 0 ≤ 3*κ)]; ring

/-- The top sample eigenvalue equals the squared rectangular operator norm divided by n. -/
theorem norm_sampleCovariance_eq_designNorm (X : Design n p) :
    ‖sampleCovariance X‖ = ‖designMatrix X‖ ^ 2 / n := by
  rw [sampleCovariance, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹),
    ← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose_mul_self,
      pow_two, div_eq_inv_mul]

/-- At confidence e⁻ⁿ, the sample covariance norm is at most a fixed aspect-ratio
multiple of the population norm. -/
theorem gaussianRows_sampleCovariance_exponential_tail {n p : ℕ} (hn : 0 < n) {B : Covariance p}
    (hB : B.PosSemidef) {φ : ℝ} (hp : (p : ℝ) / n ≤ φ) :
    gaussianRows n B {Z : Design n p | (25 + 72 * φ) * ‖B‖ < ‖sampleCovariance Z‖} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let z := ((n : ℝ) + p * Real.log 9) / n
  have hz₁ : 1 ≤ z := by
    dsimp [z]
    rw [add_div, div_self hn'.ne']
    have hlog : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
    exact le_add_of_nonneg_right (by positivity)
  have hz : z ≤ 1 + 3 * φ := by
    dsimp [z]
    rw [add_div, div_self hn'.ne', mul_comm (p : ℝ), mul_div_assoc]
    gcongr
    exact log_nine_le_three
  have htail := gaussianRows_covariance_tail_dimension hn hB (u := n) (by exact_mod_cast hn)
  refine (measure_mono (fun Z hZ => ?_)).trans htail
  change 24 * ‖B‖ * max (Real.sqrt z) z < ‖sampleCovariance Z - B‖
  rw [max_eq_right (Real.sqrt_le_self_iff.mpr (Or.inr hz₁))]
  have hb := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 24 * ‖B‖)
  have hs := norm_add_le (sampleCovariance Z - B) B
  rw [sub_add_cancel] at hs
  change (25 + 72 * φ) * ‖B‖ < ‖sampleCovariance Z‖ at hZ
  linarith

/-- An explicit cutoff for the edge-removal argument. Its failure probability is at most e⁻ⁿ
when p/n ≤ φ. The numerical cutoff is conservative. -/
theorem gaussian_standard_design_cutoff {n p : ℕ} (hn : 0 < n) {φ : ℝ} (hφ : 0 ≤ φ)
    (hp : (p : ℝ) / n ≤ φ) :
    2 * (2 + Real.sqrt φ)^2 < 52 + 144 * φ ∧
      gaussianRows n (1 : Covariance p) {Z : Design n p |
        (52 + 144 * φ) / 2 ≤ ‖designMatrix Z‖^2 / n} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  constructor
  · nlinarith [Real.sq_sqrt hφ, sq_nonneg (Real.sqrt φ - 1)]
  have hone : ‖(1 : Covariance p)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp
  have htail := gaussianRows_sampleCovariance_exponential_tail hn (Matrix.PosSemidef.one (n :=
    Fin p) (R := ℝ)) hp
  refine (measure_mono (fun Z hZ => ?_)).trans htail
  change (25 + 72 * φ) * ‖(1 : Covariance p)‖ < ‖sampleCovariance Z‖
  change (52 + 144 * φ) / 2 ≤ ‖designMatrix Z‖ ^ 2 / n at hZ
  rw [← norm_sampleCovariance_eq_designNorm] at hZ
  have hh := mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ 25 + 72 * φ)
  linarith

end Papers.arxiv_2612_42617
