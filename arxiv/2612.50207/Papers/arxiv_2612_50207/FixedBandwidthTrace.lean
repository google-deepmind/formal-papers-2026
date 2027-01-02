/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianFittedTraceFromGram
import Mathlib.Tactic

/-! # The fitted trace at a fixed positive bandwidth in Proposition C.4 -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix MeasureTheory ProbabilityTheory Set SphericalDesign
open scoped Topology BoundedContinuousFunction Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- Perturbing the spectral argument of the real resolvent kernel costs at most
the distance between the arguments divided by the squared bandwidth. -/
theorem abs_smoothedInverseWeight_sub_le {η : ℝ} (hη : 0 < η) (u v : ℝ) :
    |smoothedInverseWeight η u - smoothedInverseWeight η v| ≤ |u-v| / η^2 := by
  have hp (w : ℝ) : 0 < w^2 + η^2 := add_pos_of_nonneg_of_pos (sq_nonneg w) (sq_pos_of_pos hη)
  have alg : smoothedInverseWeight η u - smoothedInverseWeight η v =
      (u-v) * (η^2-u*v) / ((u^2+η^2)*(v^2+η^2)) := by
    unfold smoothedInverseWeight
    field_simp [(hp u).ne', (hp v).ne']
    ring
  rw [alg, abs_div, abs_mul, abs_of_pos (mul_pos (hp u) (hp v)), mul_div_assoc,
    div_eq_mul_inv |u-v|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← one_div, div_le_div_iff₀ (mul_pos (hp u) (hp v)) (sq_pos_of_pos hη), one_mul,
    ← abs_of_nonneg (sq_nonneg η), ← abs_mul]
  rw [abs_of_nonneg (sq_nonneg η), abs_le]
  constructor <;> nlinarith only [sq_nonneg (u*v),
    mul_nonneg (sq_nonneg η) (sq_nonneg (u+v)), mul_nonneg (sq_nonneg η) (sq_nonneg (u-v)),
    mul_nonneg (sq_nonneg η) (sq_nonneg u), mul_nonneg (sq_nonneg η) (sq_nonneg v), sq_nonneg (η^2)]

private noncomputable def fixedBandwidthTest (s : ℝ) {η : ℝ} (hη : 0 < η) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z ↦ smoothedInverseWeight η (s-z), by
      unfold smoothedInverseWeight
      exact (continuous_const.sub continuous_id).div
        (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        (fun z ↦ (add_pos_of_nonneg_of_pos (sq_nonneg (s-z)) (sq_pos_of_pos hη)).ne')⟩
    (1/(2*η)+1/(2*η)) (fun u v ↦ by
      change |smoothedInverseWeight η (s-u) - smoothedInverseWeight η (s-v)| ≤ _
      exact (abs_sub _ _).trans (add_le_add (abs_smoothedInverseWeight_le hη _)
        (abs_smoothedInverseWeight_le hη _)))

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "Gram" n => Matrix (Fin (p n) ⊕ Fin (q n)) (Fin (p n) ⊕ Fin (q n)) ℝ

/-- A fixed bandwidth allows weak convergence against bounded continuous functions to
be used at a random evaluation point converging in probability, even at the noise edge. -/
theorem fixedBandwidth_bulkTrace_at_random_level (P : ∀ n, Measure (Ω n))
    (S : ∀ n, Ω n → Gram n) (hS : ∀ n ω, (S n ω).PosSemidef) {x y η s B : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (hB : 0 ≤ B)
    (hdim : ∀ᶠ n in atTop, ((p n+q n:ℕ):ℝ)/n ≤ B)
    (μ : VectorMeasure ℝ Two) (hw : HasRidgeMatrixWeakLimit P S (fun _ ↦ x) (fun _ ↦ y) μ)
    (t : ∀ n, Ω n → ℝ) (ht : TendsToZeroInProbability P (fun n ω ↦ t n ω-s)) :
    TendsToZeroInProbability P (fun n ω ↦ ‖smoothedRidgeTrace n (S n ω) x y η (t n ω)
      - (-(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ))‖) := by
  let f := fixedBandwidthTest s hη
  let M := ∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ
  let T := fun n (ω : Ω n) (a : ℝ) ↦ ridgeMatrixTraceTest n (S n ω) x y
    (fun z ↦ smoothedInverseWeight η (a-z))
  have fixed : TendsToZeroInProbability P (fun n ω ↦ ‖T n ω s-M‖) := hw f
  have moving : TendsToZeroInProbability P (fun n ω ↦ ‖T n ω (t n ω)-M‖) := by
    apply randomLevelPerturbation_tendsToZero P (g := 1) (M := B/η^2) (η := fun _ ↦ 0)
      zero_lt_one (div_nonneg hB (sq_nonneg _)) tendsto_const_nhds fixed ht
    filter_upwards [hdim] with n hn
    intro ω _
    simp only [abs_of_nonneg (norm_nonneg _), zero_pow (by decide : 2 ≠ 0),
      zero_add, one_pow, div_one]
    have diff := ridgeMatrixTraceTest_norm_sub_le n (S n ω) x y (hS n ω) hx hy
      (fun z ↦ smoothedInverseWeight η (t n ω-z)) (fun z ↦ smoothedInverseWeight η (s-z))
      (|t n ω-s|/η^2) (fun i ↦ by
        simpa only [sub_sub_sub_cancel_right] using abs_smoothedInverseWeight_sub_le hη
          (t n ω-selectedRidgeRoot x y i (S n ω)) (s-selectedRidgeRoot x y i (S n ω)))
    have bd : ‖T n ω (t n ω)-T n ω s‖ ≤ B/η^2*|t n ω-s| :=
      diff.trans ((mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring))
    have triangle := dist_triangle (T n ω (t n ω)) (T n ω s) M
    simp only [dist_eq_norm] at triangle
    linarith only [triangle, bd]
  change TendsToZeroInProbability P (fun n ω ↦ ‖-(T n ω (t n ω)) - (-M)‖)
  simpa only [neg_sub_neg, norm_sub_rev M] using moving

namespace SphericalDesign
local notation "J" n => Fin (p n+1) ⊕ Fin (q n+1)

/-- The trace of the full fit converges to the smoothed integral of the same bulk spectral
measure for both centerings. The fitted root may converge to the noise edge. -/
theorem gaussian_fittedTrace_fixedBandwidth_of_weakLimit
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (m : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (m n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n+1:ℕ):ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n+1:ℕ):ℝ)/n) atTop (𝓝 k))
    {x y η : ℝ} (hx : 0 < x) (hy : 0 < y) (hη : 0 < η) (μ : VectorMeasure ℝ Two)
    (hw : ∀ c, HasRidgeMatrixWeakLimit (fun n ↦ canonicalBulkLaw n (p n) (q n))
      (fun n ↦ canonicalBulkGram n (p n) (q n) c) (fun _ ↦ x) (fun _ ↦ y) μ) :
    let s := fullRootLimit g k ρ (x,y)
    let dim := fun n ↦ (show 2 ≤ Fintype.card (J n) by simp; omega)
    ∀ δ > 0, Tendsto (fun n ↦ P n {ω | ∃ c, δ ≤ ‖smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows (R n) (m n) c ω)) (dim n) x y η -
      (-(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ))‖}) atTop (𝓝 0) := by
  intro s dim
  choose A B hA hB ha hb using fun n ↦ exists_aligned_view_frames (u n) (v n) (hu n) (hv n)
  let D (n : ℕ) (ω : Ω n) : CanonicalBulkSample n (p n) (q n) :=
    fun i ↦ reducedBulkRow (R n) (m n) (A n) (B n) i ω
  have hD (n : ℕ) : HasLaw (D n) (canonicalBulkLaw n (p n) (q n)) (P n) :=
    reducedBulkSample_hasLaw (R n) (m n) (u n) (v n) (hu n) (hv n) ρ hρ (hi n) (hl n)
      (A n) (B n) (hA n) (hB n) (ha n) (hb n)
  let Z := fun c n ↦ ccaAnalysisRows (R n) (m n) c
  let t := fun c n (ω : Ω n) ↦ selectedRidgeRoot x y ⟨0,by simp⟩ (empiricalGram (Z c n ω))
  let S := fun c n (ω : Ω n) ↦ canonicalBulkGram n (p n) (q n) c (D n ω)
  have weak (c : Bool) : HasRidgeMatrixWeakLimit P (S c) (fun _ ↦ x) (fun _ ↦ y) μ :=
    HasRidgeMatrixWeakLimitAtSize.comp_hasLaw (N := id) (hw c) hD
  have hroot := (gaussian_fittedLeadingRoot_tendsTo_fullRootLimit hFSW P R m u v hu hv hρ hi hl
    hg hk hp hq (fun _ ↦ x) (fun _ ↦ y) tendsto_const_nhds tendsto_const_nhds hx hy).2
  have hdim : ∀ᶠ n in atTop, ((p n+q n:ℕ):ℝ)/n ≤ g+k+1 := by
    filter_upwards [((bulk_aspect_of_full_aspect hg hp).1.add
      (bulk_aspect_of_full_aspect hk hq).1).eventually_lt_const (show g+k < g+k+1 by linarith)]
      with n hn
    simpa only [Nat.cast_add, add_div] using hn.le
  let M := -(∫ᵛ z, smoothedInverseWeight η (s-z) ∂•μ)
  have one (c : Bool) := fixedBandwidth_bulkTrace_at_random_level P (S c)
    (fun _ _ ↦ empiricalGram_posSemidef _) hx hy hη (by positivity : 0 ≤ g+k+1) hdim
    μ (weak c) (t c) (hroot c)
  have both (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun n ↦ P n {ω | ∃ c,
      δ ≤ ‖smoothedRidgeTrace n (S c n ω) x y η (t c n ω)-M‖}) atTop (𝓝 0) := by
    have add := (one false δ hδ).add (one true δ hδ)
    simp only [zero_add, abs_of_nonneg (norm_nonneg _)] at add
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds add (fun _ ↦ zero_le) ?_
    intro n
    apply (measure_mono ?_).trans (measure_union_le _ _)
    rintro ω ⟨c,h⟩
    cases c
    · exact Or.inl h
    · exact Or.inr h
  have same (c n ω) : S c n ω = empiricalGram (bulkRows (Z c n ω * frame (A n) (B n))) :=
    canonicalBulkGram_reducedBulkSample (R n) (m n) (A n) (B n) c ω
  simp only [same] at both
  obtain ⟨_,_,hgram⟩ := gaussian_paired_gram_norm_bound P R m u v hu hv hρ hi hl hg hk hp hq
  have decay := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const η
  exact fittedTraceMatrix_tendsTo_of_bulk P Z A B hA hB (fun _ ↦ x) (fun _ ↦ y) (fun _ ↦ η)
    (lt_min hx hy) (.of_forall fun _ ↦ ⟨min_le_left _ _,min_le_right _ _⟩)
    (.of_forall fun _ ↦ hη) (by simpa only [div_eq_mul_inv, _root_.mul_inv_rev, Function.comp_apply,
      one_mul, zero_mul, mul_comm η⁻¹] using decay) hgram M both

end SphericalDesign
end Papers.arxiv_2612_50207
