/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SeparatedSmoothing
public import Papers.arxiv_2612_50207.CompactScoreCovariance
public import Papers.arxiv_2612_50207.CenteredTraceCorrection
import Mathlib.Tactic

/-! # Uniform covariance consistency with a vanishing smoothing bandwidth (Theorem 6.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator

variable {n m p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "N" => Fintype.card I
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

/-- The smoothed covariance estimate Aη V Aηᵀ. The Gram uses the number of rows,
and ν is the trace divisor. Matrix inversion gives zero at a singular trace factor.
Smoothing is defined even when several roots equal the leading root. -/
noncomputable def smoothedTraceCovarianceWithDivisor (ν : ℕ) (dim : 2 ≤ N)
    (x y η : ℝ) (Z : Matrix (Fin n) I ℝ) : Two :=
  let A := (smoothedRidgeTraceFactor ν (empiricalGram Z) dim x y η)⁻¹
  A * trainingScoreCovariance dim x y Z * Aᵀ

theorem smoothedTraceCovariance_eq_zero_of_singular (ν : ℕ) (dim : 2 ≤ N) (x y η : ℝ)
    (Z : Matrix (Fin n) I ℝ)
    (hs : ¬IsUnit (smoothedRidgeTraceFactor ν (empiricalGram Z) dim x y η).det) :
    smoothedTraceCovarianceWithDivisor ν dim x y η Z = 0 := by
  simp [smoothedTraceCovarianceWithDivisor, nonsing_inv_apply_not_isUnit _ hs]

/-- Equal Gram matrices and equal trace divisors give the same smoothed estimate, even
if the original data matrices have different numbers of rows. -/
theorem smoothedTraceCovariance_eq_of_gram_eq (ν : ℕ) (dim : 2 ≤ N) (x y η : ℝ)
    (X : Matrix (Fin n) I ℝ) (Y : Matrix (Fin m) I ℝ) (he : empiricalGram X = empiricalGram Y) :
    smoothedTraceCovarianceWithDivisor ν dim x y η X =
      smoothedTraceCovarianceWithDivisor ν dim x y η Y := by
  simp only [smoothedTraceCovarianceWithDivisor, trainingScoreCovariance_eq_scoreCovariance, he]

/-- At a separated fit a trace error of at most δ changes the reported covariance by
at most 16 B³ δ, provided the ordinary correction has norm at most B and 2 B δ ≤ 1/2. -/
theorem smoothedTraceCovariance_sub_opNorm_le (ν : ℕ) (dim : 2 ≤ N) (Z : Matrix (Fin n) I ℝ)
    {x y B δ : ℝ} (η : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hgap : 0 < leadingRidgeGap dim x y (empiricalGram Z))
    (hunit : IsUnit (ridgeTraceFactor ν (empiricalGram Z) dim x y))
    (hB : ‖(ridgeTraceFactor ν (empiricalGram Z) dim x y)⁻¹‖ ≤ B)
    (hδ : ‖smoothedRidgeTraceMatrix ν (empiricalGram Z) dim x y η -
      ridgeTraceMatrix ν (empiricalGram Z) dim x y‖ ≤ δ) (hsmall : B*(2*δ) ≤ 1/2) :
    ‖smoothedTraceCovarianceWithDivisor ν dim x y η Z - traceCovarianceWithDivisor ν dim x y Z‖ ≤
      16*B^3*δ := by
  let A := (ridgeTraceFactor ν (empiricalGram Z) dim x y)⁻¹
  let H := (smoothedRidgeTraceFactor ν (empiricalGram Z) dim x y η)⁻¹
  let V := trainingScoreCovariance dim x y Z
  obtain ⟨_, hH, hdiff⟩ := smoothedRidgeTraceFactor_inverse_stable ν _ (empiricalGram_posSemidef Z)
    dim η hx hy hunit hB hδ hsmall
  have hB₀ := (norm_nonneg A).trans hB
  have hv := trainingScoreCovariance_opNorm_le_one dim hx hy Z
  have hcong := covarianceCongruence_sub_opNorm_le H A V V hH (hB.trans (by linarith)) hv hv
  simp only [sub_self, norm_zero, mul_zero, add_zero] at hcong
  have heq : traceCovarianceWithDivisor ν dim x y Z = A*V*Aᵀ := ite_eq_left hgap
  rw [heq]
  exact hcong.trans ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_eq (by ring))

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {pDim qDim : ℕ → ℕ}
variable (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (pDim n) ⊕ Fin (qDim n)))
    (S : ∀ n, Matrix (Fin (pDim n) ⊕ Fin (qDim n)) (Fin (pDim n) ⊕ Fin (qDim n)) ℝ)
    (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian 0 (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Fin (pDim n) ⊕ Fin (qDim n)))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {σ ℓ L g D : ℝ} (hk : ∀ z ∈ K, z.1 ∈ Icc ℓ L ∧ z.2 ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ n in atTop, (Fintype.card (Fin (pDim n) ⊕ Fin (qDim n)) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | ∀ z ∈ K, g ≤ leadingRidgeGap (dim n) z.1 z.2
      (empiricalGram (rowData (R n) ω))}) atTop (𝓝 1))
variable (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
local notation "H[" n "," ω "," z "]" => smoothedTraceCovarianceWithDivisor n (dim n)
  (Prod.fst z) (Prod.snd z) (η n) (rowData (R n) ω)
local notation "A[" n "," ω "," z "]" => fittedScorePopulation (S n) (dim n)
  (Prod.fst z) (Prod.snd z) (fun i ↦ R n i ω)
include hS hi hlaw hK hk hℓ hσ hM hg hD hd hgap hη

/-- Known means. For every t>0, the probability of an error greater than t anywhere
in the penalty set tends to zero. The rows are residuals after subtracting the known mean. -/
theorem gaussian_smoothed_compact_covariance_uniform_tail :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K,
      t < ‖H[n,ω,z] - A[n,ω,z]‖}) atTop (𝓝 0) := by
  obtain ⟨B, _, hB, _, E, hm, hp, hE⟩ := gaussian_traceCorrection_uniform_controls P R S hS hi
    hlaw dim K hK hk hℓ hσ hM hg hD hd hgap
  let M₀ := (gaussianDesignBound D (σ^2))^2
  let δ := fun n ↦ (2*D*M₀)*((η n)^2/(ℓ*g^3))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (((hη.pow 2).div_const (ℓ*g^3)).const_mul (2*D*M₀))
  have hsmall : ∀ᶠ n in atTop, B*(2*δ n) < 1/2 := by
    have h : Tendsto (fun n ↦ B*(2*δ n)) atTop (𝓝 0) := by
      simpa using (hδ.const_mul 2).const_mul B
    exact h.eventually_lt_const (by norm_num)
  have herr : Tendsto (fun n ↦ 16*B^3*δ n) atTop (𝓝 0) := by
    simpa using hδ.const_mul (16*B^3)
  have he : Tendsto (fun n ↦ (P n).real (E n)ᶜ) atTop (𝓝 0) := by
    simp_rw [probReal_compl_eq_one_sub₀ (hm _)]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub hp
  intro t ht
  have h₀ := gaussian_compact_covariance_uniform_tail P R S hS hi hlaw dim K hK hk hℓ hσ hM
    hg hD hd hgap (t/2) (half_pos ht)
  have hlim := he.add h₀
  rw [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [hsmall, herr.eventually_lt_const (half_pos ht), hd, eventually_gt_atTop 0]
    with n hsn hen hdn hn
  let bad := {ω | ∃ z ∈ K, t/2 < ‖traceCorrectedScoreCovariance (dim n) z.1 z.2
    (fun i ↦ R n i ω) - A[n,ω,z]‖}
  refine (measureReal_mono ?_).trans (measureReal_union_le (μ := P n) (E n)ᶜ bad)
  rintro ω ⟨z, hz, hfail⟩
  by_cases hw : ω ∈ E n
  · right
    refine ⟨z, hz, ?_⟩
    let Z := rowData (R n) ω
    obtain ⟨hgram, hgapK, hA, _⟩ := hE n ω hw
    have hd' : ((pDim n:ℝ)+qDim n)/n ≤ D := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hn)).2
      simpa using hdn
    have htrace := smoothedRidgeTraceMatrix_uniform_le n (empiricalGram Z)
      (empiricalGram_posSemidef Z) (dim n) (η n) hg hℓ hd' hgram K
      (fun w hw' ↦ ⟨(hk w hw').1.1, (hk w hw').2.1, hgapK w hw'⟩) z hz
    have hclose := smoothedTraceCovariance_sub_opNorm_le n (dim n) Z (η n)
      (hℓ.trans_le (hk z hz).1.1) (hℓ.trans_le (hk z hz).2.1) (hg.trans_le (hgapK z hz))
      (hA z hz).1 (hA z hz).2 htrace hsn.le
    let H₀ := traceCovarianceWithDivisor n (dim n) z.1 z.2 Z
    have hc : ‖H[n,ω,z] - H₀‖ < t/2 := hclose.trans_lt hen
    have htri := dist_triangle H[n,ω,z] H₀ A[n,ω,z]
    simp only [dist_eq_norm] at htri
    change t/2 < ‖H₀ - A[n,ω,z]‖
    change t < ‖H[n,ω,z] - A[n,ω,z]‖ at hfail
    exact lt_of_not_ge fun h ↦ (hfail.trans_le htri).not_ge
      ((add_le_add hc.le h).trans_eq (add_halves t))
  · exact Or.inl hw

/-- The covariance conclusion of Theorem 6.1 for any deterministic bandwidth tending
to zero, using the known means and the original trace divisor n. -/
theorem gaussian_smoothed_compact_covariance_consistent :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, ‖H[n,ω,z.val] - A[n,ω,z.val]‖) := by
  exact iSup_error_tendsToZero_of_uniform_tail P K (fun n ω z ↦ ‖H[n,ω,z] - A[n,ω,z]‖)
    (fun _ _ _ _ ↦ norm_nonneg _)
    (gaussian_smoothed_compact_covariance_uniform_tail P R S hS hi hlaw dim K hK hk hℓ hσ hM
      hg hD hd hgap η hη)

end Papers.arxiv_2612_50207
