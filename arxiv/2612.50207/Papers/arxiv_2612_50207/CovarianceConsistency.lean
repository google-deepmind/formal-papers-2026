/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.Population
public import Papers.arxiv_2612_50207.Tuning
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # From covariance consistency to correlation consistency

The ratio step of Theorems 6.1 and 7.1. Matrix distances use the Euclidean operator
norm, as in the manuscript. The population matrices alone obey the variance bounds.
-/

@[expose] public section

namespace Papers.arxiv_2612_50207

open Filter MeasureTheory Set
open scoped Topology Matrix.Norms.L2Operator

/-- A uniform perturbation of a bounded two-score covariance matrix preserves positive
variances and controls the squared correlation, even when the true covariance is zero. -/
theorem covarianceCorrSq_stability {m : ℝ} (hm : 0 < m) (B : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ δ > 0, ∀ A H : Matrix (Fin 2) (Fin 2) ℝ,
      ‖A‖ ≤ B → m ≤ A 0 0 → m ≤ A 1 1 → ‖H - A‖ < δ →
      m / 2 < H 0 0 ∧ m / 2 < H 1 1 ∧ |covarianceCorrSq H - covarianceCorrSq A| < t := by
  let S := Matrix (Fin 2) (Fin 2) ℝ
  have entry (i j : Fin 2) : Continuous (fun A : S ↦ A i j) :=
    continuous_id.matrix_elem i j
  let D : Set S := Metric.closedBall 0 B ∩ {A | m ≤ A 0 0} ∩ {A | m ≤ A 1 1}
  have hD : IsCompact D := ((isCompact_closedBall (0 : S) B).inter_right
    (isClosed_le continuous_const (entry 0 0))).inter_right
    (isClosed_le continuous_const (entry 1 1))
  let F (A : S) := (min (A 0 0) (A 1 1), covarianceCorrSq A)
  have hc (A : S) (hA : A ∈ D) : ContinuousAt F A := by
    refine ((entry 0 0).min (entry 1 1)).continuousAt.prodMk ?_
    exact ((entry 0 1).continuousAt.pow 2).div ((entry 0 0).mul (entry 1 1)).continuousAt
      (mul_ne_zero (hm.trans_le hA.1.2).ne' (hm.trans_le hA.2).ne')
  obtain ⟨δ, hδ, hall⟩ := Metric.mem_uniformity_dist.mp
    (hD.uniformContinuousAt_of_continuousAt F hc
      (Metric.dist_mem_uniformity (lt_min (half_pos hm) ht)))
  refine ⟨δ, hδ, fun A H hB hx hy hHA ↦ ?_⟩
  have hA : A ∈ D := ⟨⟨by simpa [Metric.mem_closedBall] using hB, hx⟩, hy⟩
  have hdist : dist A H < δ := by rwa [dist_comm, dist_eq_norm]
  have hF : dist (F A) (F H) < min (m / 2) t := hall hdist hA
  rw [Prod.dist_eq, max_lt_iff] at hF
  have hv : |min (A 0 0) (A 1 1) - min (H 0 0) (H 1 1)| < m / 2 := by
    simpa only [F, Real.dist_eq] using hF.1.trans_le (min_le_left _ _)
  have hmin : m / 2 < min (H 0 0) (H 1 1) := by
    linarith [(abs_lt.mp hv).2, le_min hx hy]
  refine ⟨(lt_min_iff.mp hmin).1, (lt_min_iff.mp hmin).2, ?_⟩
  simpa only [F, Real.dist_eq, abs_sub_comm (covarianceCorrSq A)] using
    hF.2.trans_le (min_le_right _ _)

variable {Ω I : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Nonempty (I n)]

private theorem ratio_consistency_of_tails
    (μ : ∀ n, Measure (Ω n)) (M H : ∀ n, Ω n → I n → Matrix (Fin 2) (Fin 2) ℝ)
    (reported : ∀ n, Ω n → I n → ℝ) (good : ∀ n, Set (Ω n))
    {m : ℝ} (hm : 0 < m) (B : ℝ)
    (hgood : Tendsto (fun n ↦ μ n (good n)ᶜ) atTop (𝓝 0))
    (hbounds : ∀ n ω, ω ∈ good n → ∀ k,
      ‖M n ω k‖ ≤ B ∧ m ≤ M n ω k 0 0 ∧ m ≤ M n ω k 1 1)
    (hratio : ∀ n ω, ω ∈ good n → ∀ k, 0 < H n ω k 0 0 → 0 < H n ω k 1 1 →
      reported n ω k = covarianceCorrSq (H n ω k))
    (htail : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ μ n {ω | ω ∈ good n ∧ ∃ k, δ ≤ ‖H n ω k - M n ω k‖}) atTop (𝓝 0)) :
    TendsToZeroInProbability μ (fun n ω ↦
      uniformError (reported n ω) (fun k ↦ covarianceCorrSq (M n ω k))) := by
  intro t ht
  obtain ⟨δ, hδ, hclose⟩ := covarianceCorrSq_stability hm B (half_pos ht)
  have hs := hgood.add (htail δ hδ)
  rw [zero_add] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ ↦ zero_le) (fun n ↦ (measure_mono ?_).trans (measure_union_le _ _))
  intro ω hω
  by_cases hg : ω ∈ good n
  · right
    refine ⟨hg, ?_⟩
    by_contra! hsmall
    have herr (k : I n) : |reported n ω k - covarianceCorrSq (M n ω k)| ≤ t / 2 := by
      obtain ⟨hB, hx, hy⟩ := hbounds n ω hg k
      obtain ⟨hx', hy', hq⟩ := hclose _ _ hB hx hy (hsmall k)
      rw [hratio n ω hg k ((half_pos hm).trans hx') ((half_pos hm).trans hy')]
      exact hq.le
    change t ≤ |(⨆ k, |reported n ω k - covarianceCorrSq (M n ω k)|)| at hω
    rw [abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at hω
    exact (not_le_of_gt (half_lt_self ht)) (hω.trans (ciSup_le herr))
  · exact Or.inl hg

/-- The operator-norm implication in Theorems 6.1 and 7.1. On the good events,
reported values follow the ratio whenever both estimated variances are positive. -/
theorem uniform_covarianceCorrSq_consistency
    (μ : ∀ n, Measure (Ω n)) (M H : ∀ n, Ω n → I n → Matrix (Fin 2) (Fin 2) ℝ)
    (reported : ∀ n, Ω n → I n → ℝ) (good : ∀ n, Set (Ω n))
    {m : ℝ} (hm : 0 < m) (B : ℝ) (hgood : Tendsto (fun n ↦ μ n (good n)ᶜ) atTop (𝓝 0))
    (hbounds : ∀ n ω, ω ∈ good n → ∀ k,
      ‖M n ω k‖ ≤ B ∧ m ≤ M n ω k 0 0 ∧ m ≤ M n ω k 1 1)
    (hfinite : ∀ n ω, ω ∈ good n → BddAbove (range fun k ↦ ‖H n ω k - M n ω k‖))
    (hratio : ∀ n ω, ω ∈ good n → ∀ k, 0 < H n ω k 0 0 → 0 < H n ω k 1 1 →
      reported n ω k = covarianceCorrSq (H n ω k))
    (hcov : TendsToZeroInProbability μ (fun n ω ↦ ⨆ k, ‖H n ω k - M n ω k‖)) :
    TendsToZeroInProbability μ (fun n ω ↦
      uniformError (reported n ω) (fun k ↦ covarianceCorrSq (M n ω k))) := by
  apply ratio_consistency_of_tails μ M H reported good hm B hgood hbounds hratio
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hcov δ hδ)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  rintro ω ⟨hg, k, hk⟩
  exact hk.trans ((le_ciSup (hfinite n ω hg) k).trans (le_abs_self _))

/-- Assemble the variance of the first score, the cross-covariance, and the variance
of the second score, in that order, into their symmetric matrix. -/
noncomputable def matrixOfScoreMoments (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x 0, x 1; x 1, x 2]

/-- Uniform consistency of the three scalar entries suffices for the ratio conclusion.
Each entry may be estimated from the same data and all suprema are over the same candidates. -/
theorem uniform_covarianceCorrSq_of_moment_errors
    (μ : ∀ n, Measure (Ω n)) (X Y : ∀ n, Ω n → I n → Fin 3 → ℝ)
    (reported : ∀ n, Ω n → I n → ℝ) (good : ∀ n, Set (Ω n))
    {m : ℝ} (hm : 0 < m) (B : ℝ) (hgood : Tendsto (fun n ↦ μ n (good n)ᶜ) atTop (𝓝 0))
    (hbounds : ∀ n ω, ω ∈ good n → ∀ k,
      (∀ j, |X n ω k j| ≤ B) ∧ m ≤ X n ω k 0 ∧ m ≤ X n ω k 2)
    (hfinite : ∀ n ω, ω ∈ good n → ∀ j, BddAbove (range fun k ↦ |Y n ω k j - X n ω k j|))
    (hratio : ∀ n ω, ω ∈ good n → ∀ k, 0 < Y n ω k 0 → 0 < Y n ω k 2 →
      reported n ω k = covarianceCorrSq (matrixOfScoreMoments (Y n ω k)))
    (hentry : ∀ j, TendsToZeroInProbability μ (fun n ω ↦
      uniformError (fun k ↦ Y n ω k j) (fun k ↦ X n ω k j))) :
    TendsToZeroInProbability μ (fun n ω ↦ uniformError (reported n ω)
      (fun k ↦ covarianceCorrSq (matrixOfScoreMoments (X n ω k)))) := by
  have hcont : Continuous matrixOfScoreMoments := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> exact continuous_apply _
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin 3 → ℝ) (max B 0)).image hcont).isBounded.exists_norm_le
  refine ratio_consistency_of_tails μ (fun n ω k ↦ matrixOfScoreMoments (X n ω k))
    (fun n ω k ↦ matrixOfScoreMoments (Y n ω k)) reported good hm C hgood ?_ hratio ?_
  · intro n ω hg k
    obtain ⟨hB, hx, hy⟩ := hbounds n ω hg k
    refine ⟨hC _ ⟨X n ω k, ?_, rfl⟩, hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun j ↦ (hB j).trans (le_max_left _ _)
  intro t ht
  obtain ⟨δ, hδ, hall⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) t ht
  let large (n : ℕ) (j : Fin 3) : Set (Ω n) :=
    {ω | δ ≤ |uniformError (fun k ↦ Y n ω k j) (fun k ↦ X n ω k j)|}
  have hs : Tendsto (fun n ↦ ∑ j, μ n (large n j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ ↦ hentry j δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
    (fun n ↦ (measure_mono ?_).trans (measure_iUnion_fintype_le (μ n) (large n)))
  rintro ω ⟨hg, k, hk⟩
  rw [mem_iUnion]
  by_contra! hn
  let z := Y n ω k - X n ω k
  have hz : ‖z‖ < δ := (pi_norm_lt_iff hδ).mpr fun j ↦ by
    have hj := selected_error_le (fun k ↦ Y n ω k j) (fun k ↦ X n ω k j) k (hfinite n ω hg j)
    exact hj.trans_lt ((le_abs_self _).trans_lt (lt_of_not_ge (hn j)))
  have hnear := hall (x := z) (by simpa using hz)
  have hzero : matrixOfScoreMoments 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hsub : matrixOfScoreMoments z =
      matrixOfScoreMoments (Y n ω k) - matrixOfScoreMoments (X n ω k) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, hzero, dist_zero_right] at hnear
  exact (not_lt_of_ge hk) hnear

end Papers.arxiv_2612_50207
