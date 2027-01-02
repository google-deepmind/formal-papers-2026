/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.AlignedExteriorSchur
public import Papers.arxiv_2612_50207.EdgeInverseTraceDecay
public import Papers.arxiv_2612_50207.EdgeProjectionProbability
public import Papers.arxiv_2612_50207.FittedSignalProjection
public import Papers.arxiv_2612_50207.GaussianFullRootAtEdge
public import Papers.arxiv_2612_50207.SchurInverseTraceProbability
import Mathlib.Tactic

/-! # Signal overlaps and fresh-score covariance at and below the detection threshold -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "I" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- At fixed positive penalties, both signed overlaps and the covariance of the fitted
scores on a fresh observation vanish in probability at and below the detection threshold.
The event includes every normalized leading direction for either centering convention. -/
theorem gaussian_paired_signal_overlaps_and_covariance_vanish_of_le_critical
    (hFSW : FanSunWangGOEPolynomialConvergence) (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (I n)) (μ : ∀ n, EuclideanSpace ℝ (I n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k x y : ℝ} (hg : 0 < g) (hk : 0 < k) (hx : 0 < x) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k))
    (hsub : ρ^2 ≤ scalarCriticalSquaredCorrelation g k x y (stationaryPoint g k (x,y))) :
    let dim := fun n : ℕ ↦ (by simp only [Fintype.card_sum, Fintype.card_fin]; omega :
      2 ≤ Fintype.card (I n))
    let S := fun c n (ω : Ω n) ↦ empiricalGram (ccaAnalysisRows (R n) (μ n) c ω)
    let a := fun n (w : (I n) → ℝ) ↦ (u n).ofLp ⬝ᵥ (w ∘ Sum.inl)
    let b := fun n (w : (I n) → ℝ) ↦ (v n).ofLp ⬝ᵥ (w ∘ Sum.inr)
    let V := fun n (w : (I n) → ℝ) ↦
      let H := covariance ρ (u n) (v n)
      scoreCovariance H.toBlocks₁₁ H.toBlocks₁₂ H.toBlocks₂₂ (w ∘ Sum.inl) (w ∘ Sum.inr)
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ∃ c w,
      IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) (x,y) w ∧
      (ε ≤ |a n w| ∨ ε ≤ |b n w| ∨ ε ≤ |V n w 0 1|)}) atTop (𝓝 0) := by
  intro dim S a b V
  let Z := fun c n ↦ ccaAnalysisRows (R n) (μ n) c
  let e := (candidateEdgeValues g k (x,y)).1
  let s := fun c n (ω : Ω n) ↦ selectedRidgeRoot x y ((0 : Fin 2).castLE (dim n)) (S c n ω)
  let fit := fun c n (ω : Ω n) w ↦ IsNormalizedLeadingRidgeDirection (S c n ω) (dim n) (x,y) w
  let energy := fun n (w : (I n) → ℝ) ↦ (a n w)^2 + (b n w)^2
  let M (t : ℝ) :=
    let z := exteriorTracePair g k x y t
    let off := -ρ * exteriorScalarInverse g k (x,y) t / (z.1*z.2)
    (!![g/z.1,off; off,k/z.2] : Matrix (Fin 2) (Fin 2) ℝ)
  have bulkRatio {d : ℕ → ℕ} {l : ℝ}
      (h : Tendsto (fun n ↦ ((d n + 1 : ℕ) : ℝ)/n) atTop (𝓝 l)) :
      Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 l) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_right, sub_zero] using
      h.sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  obtain ⟨A, B, hA, hB, hAu, hBv, hext⟩ :=
    gaussian_paired_aligned_exterior_schur_of_fanSunWang hFSW P R μ u v hu hv hρ hi hl
  let D := fun t c n (ω : Ω n) ↦
    ((signalSchurComplement (empiricalShiftedBlocks (Z c n ω) x y t
      (frame (A n) (B n)) (order (p n) (q n))))⁻¹).trace
  have hs : ∀ c, TendsToZeroInProbability P (fun n ω ↦ s c n ω - e) :=
    (gaussian_paired_full_root_tendsto_edge_of_le_critical
      hFSW P R μ u v hu hv hρ hi hl hg hk hx hy hp hq hsub).1
  have htail := projection_tail_of_exterior_bounds P e (fun t ↦ ((M t)⁻¹).trace) s D fit energy
    (exists_exterior_scaled_inverse_trace_lt hg hk hx hy hsub) hs
    (fun t ht c ↦ (hext hg hk hx hy (bulkRatio hp) (bulkRatio hq) t ht c).inverse_trace
      (exteriorSchur_posDef_of_le_critical hg hk hx hy hsub ht))
    (fun c n ω w hw t ht ↦ (empirical_signal_projection_bound
      (Z c n ω) (A n) (B n) (u n) (v n) ρ (hA n) (hB n) (hAu n) (hBv n) hx hy hw ht).2.1)
  intro ε hε
  let δ := min (ε^2) ε
  have hδ : 0 < δ := lt_min (sq_pos_of_pos hε) hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail δ hδ)
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro ω ⟨c,w,hw,ha | hb | hcov⟩
  · refine ⟨c,w,hw,(min_le_left _ _).trans ?_⟩
    have hh := pow_le_pow_left₀ hε.le ha 2
    rw [sq_abs] at hh
    exact hh.trans (le_add_of_nonneg_right (sq_nonneg _))
  · refine ⟨c,w,hw,(min_le_left _ _).trans ?_⟩
    have hh := pow_le_pow_left₀ hε.le hb 2
    rw [sq_abs] at hh
    exact hh.trans (le_add_of_nonneg_left (sq_nonneg _))
  · refine ⟨c,w,hw,(min_le_right _ _).trans (hcov.trans ?_)⟩
    have hval : V n w 0 1 = ρ * a n w * b n w :=
      (scoreCovariance_offDiagonal ρ (u n) (v n) w).1
    rw [hval, abs_mul, abs_mul]
    calc
      |ρ| * |a n w| * |b n w| ≤ 1 * |a n w| * |b n w| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hρ.le (abs_nonneg _)) (abs_nonneg _)
      _ ≤ energy n w := by
        dsimp only [energy]
        nlinarith only [sq_nonneg (|a n w| - |b n w|), sq_abs (a n w), sq_abs (b n w),
          sq_nonneg (a n w), sq_nonneg (b n w)]

end Papers.arxiv_2612_50207.SphericalDesign
