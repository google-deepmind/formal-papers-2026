/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CenteredScoreTransfer
public import Papers.arxiv_2612_50207.CompactScoreCorrelation
public import Papers.arxiv_2612_50207.SmoothedScoreCovariance
import Mathlib.Tactic

/-! # Uniform consistency after sample centering for ridge CCA (Theorem 6.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology Matrix.Norms.L2Operator

/-- There are m contrast rows for m+1 observations. At the single unused index m=0
we take the factor to be one so the auxiliary covariance retains its marginal bounds. -/
private noncomputable def contrastWeight (m : ℕ) : ℝ := if m = 0 then 1 else (m : ℝ)/(m+1)

private theorem weight_bounds (m : ℕ) : 1/2 ≤ contrastWeight m ∧ contrastWeight m ≤ 1 := by
  cases m with
  | zero => norm_num [contrastWeight]
  | succ m =>
    simp only [contrastWeight, Nat.succ_ne_zero, ite_false, Nat.cast_succ]
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith

private theorem weight_pos (m : ℕ) : 0 < contrastWeight m :=
  lt_of_lt_of_le (by norm_num) (weight_bounds m).1

private theorem weight_error (m : ℕ) (hm : 0 < m) :
    1 - contrastWeight m = 1/((m : ℝ)+1) := by
  rw [contrastWeight, ite_eq_right hm.ne']
  field_simp
  ring

private noncomputable def contrastBasis (m : ℕ) := (exists_centeringContrast m).choose

private theorem contrastBasis_spec (m : ℕ) : IsCenteringContrast (contrastBasis m) :=
  (exists_centeringContrast m).choose_spec

private noncomputable def scaledRows {m : ℕ} {J Ω : Type*}
    (R : Fin (m+1) → Ω → EuclideanSpace ℝ J) (i : Fin m) (ω : Ω) : EuclideanSpace ℝ J :=
  Real.sqrt (contrastWeight m) • toLp 2 (((contrastBasis m)ᵀ * rowData R ω) i)

private theorem scaledRows_gram {m : ℕ} {J Ω : Type*}
    (hm : 0 < m) (R : Fin (m+1) → Ω → EuclideanSpace ℝ J) (ω : Ω) :
    empiricalGram (rowData (scaledRows R) ω) =
      empiricalGram (sampleCenter (m+1) * rowData R ω) := by
  change empiricalGram (Real.sqrt (contrastWeight m) • ((contrastBasis m)ᵀ * rowData R ω)) = _
  simpa only [contrastWeight, ite_eq_right hm.ne', Nat.cast_add, Nat.cast_one] using
    (contrastBasis_spec m).empiricalGram_scaledContrast hm (rowData R ω)

private theorem scaledRows_law {m : ℕ} {J Ω : Type*} [Fintype J] [DecidableEq J]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Fin (m+1) → Ω → EuclideanSpace ℝ J) (μ : EuclideanSpace ℝ J)
    (S : Matrix J J ℝ) (hS : S.PosSemidef) (hi : iIndepFun R P)
    (hlaw : ∀ i, HasLaw (R i) (multivariateGaussian μ S) P) :
    iIndepFun (scaledRows R) P ∧ ∀ i, HasLaw (scaledRows R i)
      (multivariateGaussian 0 (contrastWeight m • S)) P := by
  have hj := (contrastBasis_spec m).hasLaw_scaledGaussianContrastRows R μ S hS hi hlaw
    (weight_pos m).le
  have hr (i : Fin m) : HasLaw (scaledRows R i) (multivariateGaussian 0 (contrastWeight m • S)) P :=
    (measurePreserving_eval (fun _ : Fin m ↦ multivariateGaussian 0 (contrastWeight m • S))
      i).fun_comp_hasLaw hj
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hr).mpr hj, hr⟩

private theorem scaled_floor {k : ℕ} (m : ℕ) (A : Matrix (Fin k) (Fin k) ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hA : (A-a • 1).PosSemidef) :
    (contrastWeight m • A - (a/2) • 1).PosSemidef := by
  let c := contrastWeight m
  have hca : 0 ≤ c*a-a/2 := by nlinarith [mul_le_mul_of_nonneg_right (weight_bounds m).1 ha]
  have h := (hA.smul (weight_pos m).le).add
    ((PosSemidef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef).smul hca)
  change (c • A - (a/2) • 1).PosSemidef
  convert h using 1
  simp only [smul_sub, smul_smul, sub_smul, c]
  abel

/-- The ordinary reported squared correlation lies in [0,1] for every trace divisor. -/
theorem traceCorrSqWithDivisor_mem_Icc {p q n : ℕ} (ν : ℕ) (dim : 2 ≤ Fintype.card (Fin p ⊕ Fin q))
    (x y : ℝ) (X : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ) :
    traceCorrSqWithDivisor ν dim x y X ∈ Icc 0 1 := by
  have hV := trainingScoreCovariance_posSemidef dim x y X
  unfold traceCorrSqWithDivisor
  dsimp only
  split
  · apply covarianceCorrSq_mem_Icc
    unfold traceCovarianceWithDivisor
    dsimp only
    split
    · simpa only [conjTranspose_eq_transpose_of_trivial] using hV.mul_mul_conjTranspose_same _
    · exact PosSemidef.zero
  · simp

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {pDim qDim : ℕ → ℕ}
local notation "Idx" n => Fin (pDim n) ⊕ Fin (qDim n)
local notation "rows[" A "]" => (fun i ↦ toLp 2 (A i))

variable (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin (pDim n) ⊕ Fin (qDim n)))
    (μ : ∀ n, EuclideanSpace ℝ (Fin (pDim n) ⊕ Fin (qDim n)))
    (S : ∀ n, Matrix (Fin (pDim n) ⊕ Fin (qDim n)) (Fin (pDim n) ⊕ Fin (qDim n)) ℝ) (hS : ∀ n, (S n).PosSemidef)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hlaw : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (S n)) (P n))
    (dim : ∀ n, 2 ≤ Fintype.card (Fin (pDim n) ⊕ Fin (qDim n))) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {σ ℓ L g D : ℝ} (hk : ∀ z ∈ K, z.1 ∈ Icc ℓ L ∧ z.2 ∈ Icc ℓ L)
    (hℓ : 0 < ℓ) (hσ : 0 < σ) (hM : ∀ n, ‖S n‖ ≤ σ^2) (hg : 0 < g) (hD : 0 ≤ D)
    (hd : ∀ᶠ (n : ℕ) in atTop, (Fintype.card (Fin (pDim n) ⊕ Fin (qDim n)) : ℝ) ≤ D*n)
    (hgap : Tendsto (fun n ↦ (P n).real {ω | ∀ z ∈ K, g ≤ leadingRidgeGap (dim n) z.1 z.2
      (empiricalGram (sampleCenter n * rowData (R n) ω))}) atTop (𝓝 1))

local notation "Z[" n "," ω "]" => (sampleCenter n * rowData (R n) ω)
local notation "Y[" m "]" => scaledRows (R (m+1))
local notation "C[" m "]" => (contrastWeight m • S (m+1))
local notation "A[" n "," ω "," z "]" => fittedScorePopulation (S n) (dim n)
  (Prod.fst z) (Prod.snd z) (rows[Z[n,ω]])
local notation "H[" n "," ω "," z "]" => traceCovarianceWithDivisor (n-1) (dim n)
  (Prod.fst z) (Prod.snd z) Z[n,ω]
local notation "Qhat[" n "," ω "," z "]" => traceCorrSqWithDivisor (n-1) (dim n)
  (Prod.fst z) (Prod.snd z) Z[n,ω]

include hd hD in
private theorem scaled_dimension :
    ∀ᶠ m in atTop, (Fintype.card (Idx (m+1)) : ℝ) ≤ (2*D)*m := by
  have ht := (tendsto_add_atTop_nat 1).eventually hd
  filter_upwards [ht, eventually_ge_atTop 1] with m hm hm1
  change (Fintype.card (Idx (m+1)) : ℝ) ≤ D*(m+1 : ℕ) at hm
  rw [Nat.cast_add, Nat.cast_one] at hm
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm1
  nlinarith [mul_le_mul_of_nonneg_left h1 hD]

omit [∀ n, IsProbabilityMeasure (P n)] in
include hgap in
private theorem scaled_gap :
    Tendsto (fun m ↦ (P (m+1)).real {ω | ∀ z ∈ K, g ≤ leadingRidgeGap (dim (m+1)) z.1 z.2
      (empiricalGram (rowData Y[m] ω))}) atTop (𝓝 1) := by
  apply ((tendsto_add_atTop_iff_nat 1).2 hgap).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  simp only [scaledRows_gram hm]

include hM in
private theorem scaled_norm (m : ℕ) : ‖C[m]‖ ≤ σ^2 := by
  rw [norm_smul, Real.norm_of_nonneg (weight_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (weight_bounds m).2).trans (hM _)

include hS hk hℓ hM in
/-- The scaled contrast sample has the original centered Gram and population covariance
cΣ. The only error in transferring a covariance estimate is the change in target
from cM to M, which is uniformly O(1/n). -/
private theorem centered_covariance_tail_of_contrast_tail
    (F : ∀ n, Ω n → (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (F' : ∀ m, Ω (m+1) → (ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (heq : ∀ m, 0 < m → ∀ ω z, F (m+1) ω z = F' m ω z)
    (ht : ∀ t : ℝ, 0 < t → Tendsto (fun m ↦ (P (m+1)).real {ω | ∃ z ∈ K,
      t < ‖F' m ω z - fittedScorePopulation C[m] (dim (m+1)) z.1 z.2
        (rows[rowData Y[m] ω])‖}) atTop (𝓝 0)) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K,
      t < ‖F n ω z - A[n,ω,z]‖}) atTop (𝓝 0) := by
  intro t htpos
  apply (tendsto_add_atTop_iff_nat 1).mp
  have herr : Tendsto (fun m : ℕ ↦ (1/((m:ℝ)+1)) * (σ^2/ℓ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (σ^2/ℓ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht (t/2) (half_pos htpos))
    (.of_forall fun _ ↦ measureReal_nonneg)
  filter_upwards [eventually_gt_atTop 0, herr.eventually_lt_const (half_pos htpos)] with m hm hb
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨z, hz, he⟩
  refine ⟨z, hz, ?_⟩
  let X := Z[m+1,ω]
  let Y := rowData Y[m] ω
  let A := A[m+1,ω,z]
  let H := F (m+1) ω z
  have hgram : empiricalGram X = empiricalGram Y := (scaledRows_gram hm _ ω).symm
  have hpop := fittedScorePopulation_smul_of_gram_eq X Y hgram (S _) (dim _) z.1 z.2 (contrastWeight m)
  change fittedScorePopulation C[m] _ _ _ _ = contrastWeight m • A at hpop
  change t/2 < ‖F' m ω z -
    fittedScorePopulation C[m] _ _ _ (rows[Y])‖
  rw [← heq m hm ω z, hpop]
  have hA : ‖A‖ ≤ σ^2/ℓ := (fittedScorePopulation_opNorm_le X (S _) (hS _) (dim _) hℓ
    (hk z hz).1.1 (hk z hz).2.1).trans (div_le_div_of_nonneg_right (hM _) hℓ.le)
  have hbias : ‖A - contrastWeight m • A‖ < t/2 := by
    rw [show A - contrastWeight m • A = (1-contrastWeight m) • A by rw [sub_smul, one_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (weight_bounds m).2),
      weight_error m hm]
    exact (mul_le_mul_of_nonneg_left hA (by positivity)).trans_lt hb
  have htri := dist_triangle H (contrastWeight m • A) A
  simp only [dist_eq_norm] at htri
  rw [norm_sub_rev (contrastWeight m • A) A] at htri
  change t < ‖H-A‖ at he
  linarith

include hS hi hlaw hK hk hℓ hσ hM hg hD hd hgap

/-- The covariance conclusion of Theorem 6.1 for the sample-centered ordinary estimator,
with divisor n in the centered Gram and n−1 in the correction. -/
theorem gaussian_centered_compact_covariance_consistent :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, ‖H[n,ω,z.val] - A[n,ω,z.val]‖) := by
  have hrow m := scaledRows_law (R (m+1)) (μ _) (S _) (hS _) (hi _) (hlaw _)
  have ht := gaussian_compact_covariance_uniform_tail (pDim := fun m ↦ pDim (m+1))
    (qDim := fun m ↦ qDim (m+1)) (fun m ↦ P (m+1)) (fun m ↦ Y[m])
    (fun m ↦ C[m]) (fun m ↦ (hS _).smul (weight_pos m).le) (fun m ↦ (hrow m).1)
    (fun m ↦ (hrow m).2) (fun m ↦ dim (m+1)) K hK hk hℓ hσ (scaled_norm S hM) hg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD) (scaled_dimension (pDim := pDim) (qDim := qDim) hD hd)
    (scaled_gap P R dim K hgap)
  apply iSup_error_tendsToZero_of_uniform_tail P K
    (fun n ω z ↦ ‖H[n,ω,z] - A[n,ω,z]‖) (fun _ _ _ _ ↦ norm_nonneg _)
  apply centered_covariance_tail_of_contrast_tail P R S hS dim K hk hℓ hM
    (fun n ω z ↦ H[n,ω,z]) _ _ ht
  intro m hm ω z
  exact (traceEstimates_eq_of_gram_eq _ _ (scaledRows_gram hm _ ω).symm (dim _) z.1 z.2).1

variable (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0))
local notation "Hη[" n "," ω "," z "]" => smoothedTraceCovarianceWithDivisor (n-1) (dim n)
  (Prod.fst z) (Prod.snd z) (η n) Z[n,ω]

include hη in
/-- Uniform tail bound for the smoothed covariance error after centering observations
with arbitrary common mean. The trace uses n−1 and the centered Gram uses n. -/
theorem gaussian_centered_smoothed_compact_covariance_uniform_tail :
    ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (P n).real {ω | ∃ z ∈ K,
      t < ‖Hη[n,ω,z] - A[n,ω,z]‖}) atTop (𝓝 0) := by
  have hrow m := scaledRows_law (R (m+1)) (μ _) (S _) (hS _) (hi _) (hlaw _)
  have ht := gaussian_smoothed_compact_covariance_uniform_tail (pDim := fun m ↦ pDim (m+1))
    (qDim := fun m ↦ qDim (m+1)) (fun m ↦ P (m+1)) (fun m ↦ Y[m])
    (fun m ↦ C[m]) (fun m ↦ (hS _).smul (weight_pos m).le) (fun m ↦ (hrow m).1)
    (fun m ↦ (hrow m).2) (fun m ↦ dim (m+1)) K hK hk hℓ hσ (scaled_norm S hM) hg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD) (scaled_dimension (pDim := pDim) (qDim := qDim) hD hd)
    (scaled_gap P R dim K hgap) (fun m ↦ η (m+1)) ((tendsto_add_atTop_iff_nat 1).2 hη)
  apply centered_covariance_tail_of_contrast_tail P R S hS dim K hk hℓ hM
    (fun n ω z ↦ Hη[n,ω,z]) _ _ ht
  intro m hm ω z
  exact smoothedTraceCovariance_eq_of_gram_eq m (dim _) z.1 z.2 (η _) _ _
    (scaledRows_gram hm _ ω).symm

include hη in
/-- The covariance conclusion of Theorem 6.1 with sample centering and a deterministic
bandwidth tending to zero, for the fitted directions at the original penalties. -/
theorem gaussian_centered_smoothed_compact_covariance_consistent :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, ‖Hη[n,ω,z.val] - A[n,ω,z.val]‖) := by
  exact iSup_error_tendsToZero_of_uniform_tail P K (fun n ω z ↦ ‖Hη[n,ω,z] - A[n,ω,z]‖)
    (fun _ _ _ _ ↦ norm_nonneg _)
    (gaussian_centered_smoothed_compact_covariance_uniform_tail P R μ S hS hi hlaw dim K hK
      hk hℓ hσ hM hg hD hd hgap η hη)

variable {a : ℝ} (ha : 0 < a) (hxx : ∀ n, ((S n).toBlocks₁₁ - a • 1).PosSemidef)
    (hyy : ∀ n, ((S n).toBlocks₂₂ - a • 1).PosSemidef)
include ha hxx hyy

omit [∀ n, IsProbabilityMeasure (P n)] hS hi hlaw hK hk hℓ hσ hM hg hD hd hgap ha hxx hyy in
/-- If the reports agree, then their errors in squared correlation agree as well.
The positive scale factor between the two population targets cancels in the ratio. -/
private theorem centered_correlation_consistent_of_contrasts
    (Q : ∀ n, Ω n → (ℝ × ℝ) → ℝ) (Q' : ∀ m, Ω (m+1) → (ℝ × ℝ) → ℝ)
    (heq : ∀ m, 0 < m → ∀ ω z, Q (m+1) ω z = Q' m ω z)
    (hc : TendsToZeroInProbability (fun m ↦ P (m+1)) (fun m ω ↦ ⨆ z : K,
      |Q' m ω z.val - covarianceCorrSq (fittedScorePopulation C[m] (dim (m+1))
        z.val.1 z.val.2 (rows[rowData Y[m] ω]))|)) :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, |Q n ω z.val - covarianceCorrSq A[n,ω,z.val]|) := by
  intro t ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply (hc t ht).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  congr 1
  ext ω
  have he (z : K) :
      Q' m ω z.val - covarianceCorrSq (fittedScorePopulation C[m] (dim (m+1)) z.val.1 z.val.2
        (rows[rowData Y[m] ω])) = Q (m+1) ω z.val - covarianceCorrSq A[m+1,ω,z.val] := by
    have hgram := (scaledRows_gram hm (R (m+1)) ω).symm
    rw [← heq m hm ω z.val, fittedScorePopulation_smul_of_gram_eq _ _ hgram,
      covarianceCorrSq_smul _ (weight_pos m).ne']
  change (t ≤ abs (⨆ z : K, abs (Q' m ω z.val - covarianceCorrSq (fittedScorePopulation
    C[m] (dim (m+1)) z.val.1 z.val.2 (rows[rowData Y[m] ω]))))) ↔ _
  simp only [he, mem_ofPred_eq]

/-- The reported squared correlation is uniformly consistent after sample centering,
under positive lower bounds for the two population marginal covariance matrices. -/
theorem gaussian_centered_compact_correlation_consistent :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      |Qhat[n,ω,z.val] - covarianceCorrSq A[n,ω,z.val]|) := by
  have hrow m := scaledRows_law (R (m+1)) (μ _) (S _) (hS _) (hi _) (hlaw _)
  have ht := gaussian_compact_correlation_consistent (pDim := fun m ↦ pDim (m+1))
    (qDim := fun m ↦ qDim (m+1)) (fun m ↦ P (m+1)) (fun m ↦ Y[m])
    (fun m ↦ C[m]) (fun m ↦ (hS _).smul (weight_pos m).le) (fun m ↦ (hrow m).1)
    (fun m ↦ (hrow m).2) (fun m ↦ dim (m+1)) K hK hk hℓ hσ (scaled_norm S hM) hg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD) (scaled_dimension (pDim := pDim) (qDim := qDim) hD hd)
    (scaled_gap P R dim K hgap)
    (half_pos ha) (fun m ↦ scaled_floor m _ ha.le (hxx _)) (fun m ↦ scaled_floor m _ ha.le (hyy _))
  apply centered_correlation_consistent_of_contrasts P R S dim K (fun n ω z ↦ Qhat[n,ω,z])
    (fun m ω z ↦ traceCorrectedScoreCorrSq (dim (m+1)) z.1 z.2 (rows[rowData Y[m] ω])) _ ht
  intro m hm ω z
  exact (traceEstimates_eq_of_gram_eq _ _ (scaledRows_gram hm _ ω).symm (dim _) z.1 z.2).2

local notation "Qη[" n "," ω "," z "]" => smoothedTraceCorrSqWithDivisor (n-1) (dim n)
  (Prod.fst z) (Prod.snd z) (η n) Z[n,ω]

include hη in
/-- The smoothed squared correlation conclusion of Theorem 6.1 after sample centering.
The fitted Gram uses divisor n and the trace uses divisor n−1. -/
theorem gaussian_centered_smoothed_compact_correlation_consistent :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      |Qη[n,ω,z.val] - covarianceCorrSq A[n,ω,z.val]|) := by
  have hrow m := scaledRows_law (R (m+1)) (μ _) (S _) (hS _) (hi _) (hlaw _)
  have ht := gaussian_smoothed_compact_correlation_consistent (pDim := fun m ↦ pDim (m+1))
    (qDim := fun m ↦ qDim (m+1)) (fun m ↦ P (m+1)) (fun m ↦ Y[m])
    (fun m ↦ C[m]) (fun m ↦ (hS _).smul (weight_pos m).le) (fun m ↦ (hrow m).1)
    (fun m ↦ (hrow m).2) (fun m ↦ dim (m+1)) K hK hk hℓ hσ (scaled_norm S hM) hg
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD) (scaled_dimension (pDim := pDim) (qDim := qDim) hD hd)
    (scaled_gap P R dim K hgap)
    (half_pos ha) (fun m ↦ scaled_floor m _ ha.le (hxx _)) (fun m ↦ scaled_floor m _ ha.le (hyy _))
    (fun m ↦ η (m+1)) ((tendsto_add_atTop_iff_nat 1).2 hη)
  apply centered_correlation_consistent_of_contrasts P R S dim K (fun n ω z ↦ Qη[n,ω,z])
    (fun m ω z ↦ smoothedTraceCorrSqWithDivisor m (dim (m+1)) z.1 z.2 (η (m+1))
      (rowData Y[m] ω)) _ ht
  intro m hm ω z
  exact smoothedTraceCorrSq_eq_of_gram_eq m (dim _) z.1 z.2 (η _) _ _ (scaledRows_gram hm _ ω).symm

include hη in
/-- The four conclusions of Theorem 6.1 on the original sample-centered fits, for an
arbitrary common mean, using divisor n for the Gram and n−1 for the trace. -/
theorem gaussian_centered_compact_separated_consistency :
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, ‖H[n,ω,z.val] - A[n,ω,z.val]‖) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      |Qhat[n,ω,z.val] - covarianceCorrSq A[n,ω,z.val]|) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K, ‖Hη[n,ω,z.val] - A[n,ω,z.val]‖) ∧
    TendsToZeroInProbability P (fun n ω ↦ ⨆ z : K,
      |Qη[n,ω,z.val] - covarianceCorrSq A[n,ω,z.val]|) :=
  ⟨gaussian_centered_compact_covariance_consistent P R μ S hS hi hlaw dim K hK hk hℓ hσ hM
     hg hD hd hgap,
   gaussian_centered_compact_correlation_consistent P R μ S hS hi hlaw dim K hK hk hℓ hσ hM
     hg hD hd hgap ha hxx hyy,
   gaussian_centered_smoothed_compact_covariance_consistent P R μ S hS hi hlaw dim K hK hk hℓ
     hσ hM hg hD hd hgap η hη,
   gaussian_centered_smoothed_compact_correlation_consistent P R μ S hS hi hlaw dim K hK hk hℓ
     hσ hM hg hD hd hgap η hη ha hxx hyy⟩

/-- Corollary 6.2 for the ordinary sample-centered estimator. A selected fit has
consistent reported performance, and approximate maximization has vanishing regret. -/
theorem gaussian_centered_compact_correlation_tuning (chosen : ∀ n, Ω n → K) :
    let qhat := fun n (ω : Ω n) (z : K) ↦ Qhat[n,ω,z.val]
    let q := fun n (ω : Ω n) (z : K) ↦ covarianceCorrSq A[n,ω,z.val]
    TendsToZeroInProbability P (fun n ω ↦ qhat n ω (chosen n ω) - q n ω (chosen n ω)) ∧
      ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability P ε →
        (∀ n, ∀ᵐ ω ∂P n, (⨆ z, qhat n ω z) - ε n ω ≤ qhat n ω (chosen n ω)) →
        TendsToZeroInProbability P (fun n ω ↦ tuningRegret (q n ω) (chosen n ω)) ∧
        TendsToZeroInProbability P (fun n ω ↦ 2 * uniformError (qhat n ω) (q n ω) + ε n ω) := by
  intro qhat q
  have hu := gaussian_centered_compact_correlation_consistent P R μ S hS hi hlaw dim K hK hk hℓ hσ hM hg
    hD hd hgap ha hxx hyy
  obtain ⟨heval, hmax⟩ := unitInterval_criterion_tuning P qhat q chosen
    (fun n ω z ↦ traceCorrSqWithDivisor_mem_Icc (n-1) (dim n) z.val.1 z.val.2 Z[n,ω])
    (fun n ω z ↦ fittedScoreCorrSq_mem_Icc (S n) (hS n) (dim n) z.val.1 z.val.2 (rows[Z[n,ω]])) hu
  exact ⟨heval, fun ε hε hc ↦ (hmax ε hε hc).2⟩

include hη in
/-- Corollary 6.2 for the smoothed criterion after sample centering, with trace divisor n−1.
Every selected fit has consistent reported performance. An approximate maximizer has
vanishing regret relative to the supremum of the population scores over K. -/
theorem gaussian_centered_smoothed_compact_correlation_tuning (chosen : ∀ n, Ω n → K) :
    let qhat := fun n (ω : Ω n) (z : K) ↦ Qη[n,ω,z.val]
    let q := fun n (ω : Ω n) (z : K) ↦ covarianceCorrSq A[n,ω,z.val]
    TendsToZeroInProbability P (fun n ω ↦ qhat n ω (chosen n ω) - q n ω (chosen n ω)) ∧
      ∀ ε : (∀ n, Ω n → ℝ), TendsToZeroInProbability P ε →
        (∀ n, ∀ᵐ ω ∂P n, (⨆ z, qhat n ω z) - ε n ω ≤ qhat n ω (chosen n ω)) →
        (∀ n, ∀ᵐ ω ∂P n, 0 ≤ tuningRegret (q n ω) (chosen n ω) ∧
          tuningRegret (q n ω) (chosen n ω) ≤ 2 * uniformError (qhat n ω) (q n ω) + ε n ω) ∧
        TendsToZeroInProbability P (fun n ω ↦ tuningRegret (q n ω) (chosen n ω)) ∧
        TendsToZeroInProbability P (fun n ω ↦ 2 * uniformError (qhat n ω) (q n ω) + ε n ω) := by
  intro qhat q
  have hu := gaussian_centered_smoothed_compact_correlation_consistent P R μ S hS hi hlaw
    dim K hK hk hℓ hσ hM hg hD hd hgap η hη ha hxx hyy
  exact unitInterval_criterion_tuning P qhat q chosen
    (fun n ω z ↦ smoothedTraceCorrSqWithDivisor_mem_Icc (n-1) (dim n) z.val.1 z.val.2 (η n)
      Z[n,ω])
    (fun n ω z ↦ fittedScoreCorrSq_mem_Icc (S n) (hS n) (dim n) z.val.1 z.val.2 (rows[Z[n,ω]])) hu

end Papers.arxiv_2612_50207
