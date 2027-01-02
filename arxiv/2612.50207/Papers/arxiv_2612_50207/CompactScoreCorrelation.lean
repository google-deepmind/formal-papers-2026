/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SmoothedScoreCovariance
public import Papers.arxiv_2612_50207.ScoreCorrelationBounds
import Mathlib.Tactic

/-! # Uniform squared correlation and tuning on a compact penalty set -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator

/-- The reported squared correlation, including the zero convention for a nonpositive
leading root or either nonpositive estimated variance. -/
noncomputable def reportedCovarianceCorrSq (s : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  if 0 < s ∧ 0 < H 0 0 ∧ 0 < H 1 1 then covarianceCorrSq H else 0

/-- The smoothed squared correlation in eq:smoothed-estimator with trace divisor ν. -/
noncomputable def smoothedTraceCorrSqWithDivisor {n p q : ℕ} (ν : ℕ)
    (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) (x y η : ℝ) (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) :
    ℝ :=
  reportedCovarianceCorrSq (selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram Z))
    (smoothedTraceCovarianceWithDivisor ν dim x y η Z)

/-- The smoothed estimate is a congruence of the training score covariance. This also
covers singular trace factors, for which the estimate is zero. -/
theorem smoothedTraceCovarianceWithDivisor_posSemidef {n p q : ℕ} (ν : ℕ)
    (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) (x y η : ℝ) (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) :
    (smoothedTraceCovarianceWithDivisor ν dim x y η Z).PosSemidef := by
  let A := (smoothedRidgeTraceFactor ν (empiricalGram Z) dim x y η)⁻¹
  change (A * trainingScoreCovariance dim x y Z * Aᵀ).PosSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (trainingScoreCovariance_posSemidef dim x y Z).mul_mul_conjTranspose_same A

/-- The reported smoothed squared correlation belongs to [0,1] for every data matrix and
trace divisor, including the zero returned when a root or variance is nonpositive. -/
theorem smoothedTraceCorrSqWithDivisor_mem_Icc {n p q : ℕ} (ν : ℕ)
    (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) (x y η : ℝ) (Z : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) :
    smoothedTraceCorrSqWithDivisor ν dim x y η Z ∈ Icc 0 1 := by
  unfold smoothedTraceCorrSqWithDivisor reportedCovarianceCorrSq
  split
  · exact covarianceCorrSq_mem_Icc _ (smoothedTraceCovarianceWithDivisor_posSemidef ν dim x y η Z)
  · simp

/-- Equal Grams, trace divisors, penalties, and bandwidths give exactly the same
reported ratio, including the exceptional value. -/
theorem smoothedTraceCorrSq_eq_of_gram_eq {n m p q : ℕ} (ν : ℕ)
    (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q)) (x y η : ℝ)
    (X : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) (Y : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (h : empiricalGram X = empiricalGram Y) :
    smoothedTraceCorrSqWithDivisor ν dim x y η X = smoothedTraceCorrSqWithDivisor ν dim x y η Y := by
  simp only [smoothedTraceCorrSqWithDivisor, h, smoothedTraceCovariance_eq_of_gram_eq ν dim x y η X Y h]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {pDim qDim : ℕ → ℕ}

variable (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (pDim n) ⊕ Fin (qDim n)))
    (S : ∀ n, Matrix (Fin (pDim n) ⊕ Fin (qDim n)) (Fin (pDim n) ⊕ Fin (qDim n)) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Fin (pDim n) ⊕ Fin (qDim n))) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {σ ℓ L g D : ℝ} (hk : ∀ z ∈ K, z.1 ∈ Icc ℓ L ∧ z.2 ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ (n : ℕ) in atTop, (Fintype.card (Fin (pDim n) ⊕ Fin (qDim n)) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | ∀ z ∈ K, g ≤ leadingRidgeGap (dim n) z.1 z.2
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
    {m : ℝ} (hm : 0 < m) (hxx : ∀ n, ((S n).toBlocks₁₁ - m • 1).PosSemidef)
    (hyy : ∀ n, ((S n).toBlocks₂₂ - m • 1).PosSemidef)
include hS hi hlaw hK hk hℓ hσ hM hg hD hd hgap hm hxx hyy

local notation "rows[" n "," ω "]" => (fun i ↦ R n i ω)
local notation "target[" n "," ω "," z "]" => covarianceCorrSq (fittedScorePopulation (S n) (dim n)
  (Prod.fst z) (Prod.snd z) (rows[n, ω]))
local notation "reported[" n "," ω "," z "]" => traceCorrectedScoreCorrSq (dim n)
  (Prod.fst z) (Prod.snd z) (rows[n, ω])

local notation "root[" n "," ω "," z "]" => selectedRidgeRoot (Prod.fst z) (Prod.snd z)
  (Fin.castLE (dim n) (0 : Fin 2)) (empiricalGram (rowData (R n) ω))

private theorem correlation_control_of_covariance_tail
    (Hhat : ∀ n, Ω n → (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (hcov : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K,
      δ < ‖Hhat n ω z - fittedScorePopulation (S n) (dim n) z.1 z.2 (rows[n, ω])‖})
      atTop (𝓝 0)) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K,
      let H := Hhat n ω z
      let s := root[n, ω, z]
      ¬ (0 < s ∧ 0 < H 0 0 ∧ 0 < H 1 1 ∧
        |reportedCovarianceCorrSq s H - target[n, ω, z]| ≤ t)}) atTop (𝓝 0) := by
  intro t ht
  rcases K.eq_empty_or_nonempty with hEmpty | ⟨z₀, hz₀⟩
  · simp [hEmpty]
  obtain ⟨_, _, _, _, E, hmeas, hp, hE⟩ := gaussian_traceCorrection_uniform_controls P R S hS hi
    hlaw dim K hK hk hℓ hσ hM hg hD hd hgap
  let C := (gaussianDesignBound D (σ^2))^2
  have hC : 0 ≤ C := sq_nonneg _
  have hL : 0 < L := (hℓ.trans_le (hk z₀ hz₀).1.1).trans_le (hk z₀ hz₀).1.2
  let v := m / (2*(C+L))
  have hv : 0 < v := div_pos hm (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos hC hL))
  obtain ⟨δ, hδ, hratio⟩ := covarianceCorrSq_stability hv (σ^2/(2*ℓ)) ht
  have he : Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (𝓝 0) := by
    simp_rw [probReal_compl_eq_one_sub₀ (hmeas _)]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hp
  have hc := hcov (δ/2) (half_pos hδ)
  have hlim := he.add hc
  rw [zero_add] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ measureReal_nonneg)
  intro n
  let bad := {ω | ∃ z ∈ K, δ/2 < ‖Hhat n ω z -
    fittedScorePopulation (S n) (dim n) z.1 z.2 (rows[n, ω])‖}
  refine (measureReal_mono ?_).trans (measureReal_union_le (μ := P n) (E n)ᶜ bad)
  rintro ω ⟨z, hz, hfail⟩
  by_contra hbad
  have hw : ω ∈ E n := by simpa using (not_or.mp hbad).1
  let A := fittedScorePopulation (S n) (dim n) z.1 z.2 (rows[n, ω])
  let H := Hhat n ω z
  have hclose : ‖H-A‖ ≤ δ/2 := le_of_not_gt fun h ↦ (not_or.mp hbad).2 ⟨z, hz, h⟩
  obtain ⟨hgram, hG, _⟩ := hE n ω hw
  have hs := (half_pos (hg.trans_le (hG z hz))).trans_le
    (half_leadingRidgeGap_le_root _ (empiricalGram_posSemidef _) (dim n)
      (hℓ.trans_le (hk z hz).1.1) (hℓ.trans_le (hk z hz).2.1))
  obtain ⟨hA, hx, hy⟩ := fittedScorePopulation_bounds_of_pos_root (S n) (hS n) (dim n)
    hℓ (hk z hz).1 (hk z hz).2 hm.le (hxx n) (hyy n) (rows[n, ω]) hgram hs
  obtain ⟨hx', hy', herr⟩ := hratio A H
    (hA.trans (div_le_div_of_nonneg_right (hM n) (by positivity))) hx hy
    (hclose.trans_lt (half_lt_self hδ))
  have h₁ := (half_pos hv).trans hx'
  have h₂ := (half_pos hv).trans hy'
  have hq : reportedCovarianceCorrSq (root[n, ω, z]) H = covarianceCorrSq H := ite_eq_left ⟨hs, h₁, h₂⟩
  apply hfail
  exact ⟨hs, h₁, h₂, hq ▸ herr.le⟩

/-- With probability tending to one, every penalty has a positive root, two positive
estimated variances, and a reported squared correlation within the specified accuracy. -/
theorem gaussian_compact_correlation_uniform_control :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K,
      let H := traceCorrectedScoreCovariance (dim n) z.1 z.2 (rows[n, ω])
      let s := selectedRidgeRoot z.1 z.2 ((0 : Fin 2).castLE (dim n))
        (empiricalGram (rowData (R n) ω))
      ¬ (0 < s ∧ 0 < H 0 0 ∧ 0 < H 1 1 ∧ |reported[n, ω, z] - target[n, ω, z]| ≤ t)}) atTop (𝓝 0) := by
  exact correlation_control_of_covariance_tail P R S hS hi hlaw dim K hK hk hℓ hσ hM
    hg hD hd hgap hm hxx hyy
    (fun n ω z ↦ traceCorrectedScoreCovariance (dim n) z.1 z.2 (rows[n, ω]))
    (gaussian_compact_covariance_uniform_tail P R S hS hi hlaw dim K hK hk hℓ hσ hM hg hD hd hgap)

omit hS hi hlaw hK hk hℓ hσ hM hg hD hd hgap hm hxx hyy in
/-- Passing from the uniform positivity and accuracy event to the supremum error. -/
private theorem correlation_consistent_of_control
    (Hhat : ∀ n, Ω n → (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (hc : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K,
      let H := Hhat n ω z
      let s := root[n, ω, z]
      ¬ (0 < s ∧ 0 < H 0 0 ∧ 0 < H 1 1 ∧
        |reportedCovarianceCorrSq s H - target[n, ω, z]| ≤ t)}) atTop (𝓝 0)) :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      |reportedCovarianceCorrSq (root[n, ω, z.val]) (Hhat n ω z.val) - target[n, ω, z.val]|) := by
  let e (n : ℕ) (ω : Ω n) (z : ℝ × ℝ) :=
    |reportedCovarianceCorrSq (root[n, ω, z]) (Hhat n ω z) - target[n, ω, z]|
  apply iSup_error_tendsToZero_of_uniform_tail P K e (fun _ _ _ _ ↦ abs_nonneg _)
  intro t ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc t ht)
    (fun _ ↦ measureReal_nonneg)
  intro n
  refine measureReal_mono ?_
  rintro ω ⟨z, hz, he⟩
  exact ⟨z, hz, fun hgood ↦ he.not_ge hgood.2.2.2⟩

/-- The second conclusion of Theorem 6.1 for known means, divisor n and the ordinary correction. -/
theorem gaussian_compact_correlation_consistent :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, |reported[n, ω, z.val] - target[n, ω, z.val]|) := by
  exact correlation_consistent_of_control P R S dim K
    (fun n ω z ↦ traceCorrectedScoreCovariance (dim n) z.1 z.2 (rows[n, ω]))
    (gaussian_compact_correlation_uniform_control P R S hS hi hlaw dim K hK hk hℓ hσ hM
      hg hD hd hgap hm hxx hyy)

variable (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
local notation "smoothH[" n "," ω "," z "]" => smoothedTraceCovarianceWithDivisor n (dim n)
  (Prod.fst z) (Prod.snd z) (η n) (rowData (R n) ω)
local notation "smoothQ[" n "," ω "," z "]" => smoothedTraceCorrSqWithDivisor n (dim n)
  (Prod.fst z) (Prod.snd z) (η n) (rowData (R n) ω)

include hη in
/-- Uniform control of the reported smoothed ratio, including positivity of the root and
the two estimated variances on the same event throughout the search set. -/
theorem gaussian_smoothed_compact_correlation_uniform_control :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K,
      let H := smoothH[n,ω,z]
      ¬ (0 < root[n,ω,z] ∧ 0 < H 0 0 ∧ 0 < H 1 1 ∧
        |smoothQ[n,ω,z] - target[n,ω,z]| ≤ t)}) atTop (𝓝 0) := by
  exact correlation_control_of_covariance_tail P R S hS hi hlaw dim K hK hk hℓ hσ hM
    hg hD hd hgap hm hxx hyy (fun n ω z ↦ smoothH[n,ω,z])
    (gaussian_smoothed_compact_covariance_uniform_tail P R S hS hi hlaw dim K hK hk hℓ hσ hM
      hg hD hd hgap η hη)

include hη in
/-- The smoothed squared correlation conclusion of Theorem 6.1 for known means.
The rows are residuals after subtraction of the known population mean. -/
theorem gaussian_smoothed_compact_correlation_consistent :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      |smoothQ[n,ω,z.val] - target[n,ω,z.val]|) := by
  exact correlation_consistent_of_control P R S dim K (fun n ω z ↦ smoothH[n,ω,z])
    (gaussian_smoothed_compact_correlation_uniform_control P R S hS hi hlaw dim K hK hk hℓ
      hσ hM hg hD hd hgap hm hxx hyy η hη)

include hη in
/-- Theorem 6.1 with known means. In order, the four conclusions concern ordinary covariance,
ordinary squared correlation, smoothed covariance, and smoothed squared correlation. -/
theorem gaussian_compact_separated_consistency :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      ‖traceCorrectedScoreCovariance (dim n) z.val.1 z.val.2 (rows[n, ω]) -
        fittedScorePopulation (S n) (dim n) z.val.1 z.val.2 (rows[n, ω])‖) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, |reported[n,ω,z.val] - target[n,ω,z.val]|) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, ‖smoothH[n,ω,z.val] -
        fittedScorePopulation (S n) (dim n) z.val.1 z.val.2 (rows[n, ω])‖) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, |smoothQ[n,ω,z.val] - target[n,ω,z.val]|) :=
  ⟨gaussian_compact_covariance_consistent P R S hS hi hlaw dim K hK hk hℓ hσ hM hg hD hd hgap,
   gaussian_compact_correlation_consistent P R S hS hi hlaw dim K hK hk hℓ hσ hM hg hD hd hgap
     hm hxx hyy,
   gaussian_smoothed_compact_covariance_consistent P R S hS hi hlaw dim K hK hk hℓ hσ hM
     hg hD hd hgap η hη,
   gaussian_smoothed_compact_correlation_consistent P R S hS hi hlaw dim K hK hk hℓ hσ hM
     hg hD hd hgap hm hxx hyy η hη⟩

/-- Evaluation at any selected penalty is consistent. An approximate maximizer of the
reported squared correlation has vanishing regret relative to the best fit in K. -/
theorem gaussian_compact_correlation_tuning (chosen : ∀ n, Ω n → K) :
    let qhat := fun n (ω : Ω n) (z : K) ↦ reported[n, ω, z.val]
    let q := fun n (ω : Ω n) (z : K) ↦ target[n, ω, z.val]
    TendsToZeroInProbability P (fun n ω ↦ qhat n ω (chosen n ω) - q n ω (chosen n ω)) ∧
      ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability P ε →
        (∀ n, ∀ᵐ ω ∂P n, (⨆ z, qhat n ω z) - ε n ω ≤ qhat n ω (chosen n ω)) →
        TendsToZeroInProbability P (fun n ω ↦ tuningRegret (q n ω) (chosen n ω)) ∧
        TendsToZeroInProbability P (fun n ω ↦ 2 * uniformError (qhat n ω) (q n ω) + ε n ω) := by
  intro qhat q
  have hu := gaussian_compact_correlation_consistent P R S hS hi hlaw dim K hK hk hℓ hσ hM hg
    hD hd hgap hm hxx hyy
  obtain ⟨heval, hmax⟩ := unitInterval_criterion_tuning P qhat q chosen
    (fun n ω z ↦ traceCorrectedScoreCorrSq_mem_Icc (dim n) z.val.1 z.val.2 (rows[n, ω]))
    (fun n ω z ↦ fittedScoreCorrSq_mem_Icc (S n) (hS n) (dim n) z.val.1 z.val.2 (rows[n, ω])) hu
  exact ⟨heval, fun ε hε hc ↦ (hmax ε hε hc).2⟩

include hη in
/-- Corollary 6.2 for the smoothed criterion with known means and trace divisor n.
Every selected fit has consistent reported performance. An approximate maximizer has
vanishing regret relative to the supremum of the population scores over K. -/
theorem gaussian_smoothed_compact_correlation_tuning (chosen : ∀ n, Ω n → K) :
    let qhat := fun n (ω : Ω n) (z : K) ↦ smoothQ[n,ω,z.val]
    let q := fun n (ω : Ω n) (z : K) ↦ target[n, ω, z.val]
    TendsToZeroInProbability P (fun n ω ↦ qhat n ω (chosen n ω) - q n ω (chosen n ω)) ∧
      ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability P ε →
        (∀ n, ∀ᵐ ω ∂P n, (⨆ z, qhat n ω z) - ε n ω ≤ qhat n ω (chosen n ω)) →
        (∀ n, ∀ᵐ ω ∂P n, 0 ≤ tuningRegret (q n ω) (chosen n ω) ∧
          tuningRegret (q n ω) (chosen n ω) ≤ 2 * uniformError (qhat n ω) (q n ω) + ε n ω) ∧
        TendsToZeroInProbability P (fun n ω ↦ tuningRegret (q n ω) (chosen n ω)) ∧
        TendsToZeroInProbability P (fun n ω ↦ 2 * uniformError (qhat n ω) (q n ω) + ε n ω) := by
  intro qhat q
  have hu := gaussian_smoothed_compact_correlation_consistent P R S hS hi hlaw
    dim K hK hk hℓ hσ hM hg hD hd hgap hm hxx hyy η hη
  exact unitInterval_criterion_tuning P qhat q chosen
    (fun n ω z ↦ smoothedTraceCorrSqWithDivisor_mem_Icc n (dim n) z.val.1 z.val.2 (η n)
      (rowData (R n) ω))
    (fun n ω z ↦ fittedScoreCorrSq_mem_Icc (S n) (hS n) (dim n) z.val.1 z.val.2 (rows[n, ω])) hu

end Papers.arxiv_2612_50207
