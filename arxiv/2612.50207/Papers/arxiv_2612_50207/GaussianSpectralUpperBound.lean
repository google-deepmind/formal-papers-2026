/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SeparatedScoreControls
public import Papers.arxiv_2612_50207.SpectralGramUpper
import Mathlib.Tactic

/-! # A fixed upper bound for the leading spectral eigenvalue in Corollary C.5 -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
local notation "J" n => Fin (p n + 1) ⊕ Fin (q n + 1)

/-- If the outer probability of the complement tends to zero, the event has
probability tending to one. No measurability of the events is needed. -/
theorem prob_tendsto_one_of_compl_tendsto_zero (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (G : ∀ n, Set (Ω n))
    (h : Tendsto (fun n ↦ P n (G n)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P n (G n)) atTop (𝓝 1) := by
  have hl := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ENNReal))) h
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds _ (fun _ ↦ prob_le_one)
  intro n
  apply tsub_le_iff_right.mpr
  simpa only [union_compl_self, measure_univ] using measure_union_le (μ := P n) (G n) (G n)ᶜ

/-- A fixed constant bounds the largest eigenvalue of the full spectral matrix
with probability tending to one for both centerings with divisor n. Only
positivity of the two limiting aspect ratios is required. -/
theorem gaussian_paired_spectralLeadingEigenvalue_upper_bound
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (R : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (J n)) (μ : ∀ n, EuclideanSpace ℝ (J n))
    (u : ∀ n, EuclideanSpace ℝ (Fin (p n+1))) (v : ∀ n, EuclideanSpace ℝ (Fin (q n+1)))
    (hu : ∀ n, ‖u n‖ = 1) (hv : ∀ n, ‖v n‖ = 1) {ρ : ℝ} (hρ : |ρ| < 1)
    (hi : ∀ n, iIndepFun (R n) (P n))
    (hl : ∀ n i, HasLaw (R n i) (multivariateGaussian (μ n) (covariance ρ (u n) (v n))) (P n))
    {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ ((p n + 1 : ℕ) : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ ((q n + 1 : ℕ) : ℝ)/n) atTop (𝓝 k)) :
    let gx := fun n : ℕ ↦ ((p n + 1 : ℕ) : ℝ)/n
    let gy := fun n : ℕ ↦ ((q n + 1 : ℕ) : ℝ)/n
    let a := fun n ↦ (gx n * gy n)^(1/4 : ℝ)
    let Z := fun c n ↦ ccaAnalysisRows (R n) (μ n) c
    let first := fun n : ℕ ↦ (⟨0, by simp⟩ : Fin (Fintype.card (J n)))
    let L := fun c n (ω : Ω n) ↦
      (spectralMatrix_isHermitian (Z c n ω) (a n)).eigenvalues₀ (first n)
    ∃ U : ℝ, 0 < U ∧ Tendsto (fun n ↦ P n {ω | ∀ c : Bool, L c n ω ≤ U}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P n {ω | ∃ c : Bool, U < L c n ω}) atTop (𝓝 0) := by
  intro gx gy a Z first L
  obtain ⟨D,hD,hGram⟩ := gaussian_paired_gram_norm_bound P R μ u v hu hv hρ hi hl hg hk hp hq
  let m := min g k / 2
  have hm : 0 < m := half_pos (lt_min hg hk)
  have hx : m < g := (half_lt_self (lt_min hg hk)).trans_le (min_le_left g k)
  have hy : m < k := (half_lt_self (lt_min hg hk)).trans_le (min_le_right g k)
  let U := D/m
  let G := fun n ↦ {ω : Ω n | ∀ c : Bool, L c n ω ≤ U}
  have fail : Tendsto (fun n ↦ P n {ω | ∃ c : Bool, U < L c n ω}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hGram
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hp.eventually_const_lt hx, hq.eventually_const_lt hy,
      eventually_gt_atTop (0 : ℕ)] with n hxn hyn hn
    have hx' : m < gx n := hxn
    have hy' : m < gy n := hyn
    have ha : 0 < a n := Real.rpow_pos_of_pos (mul_pos (hm.trans hx') (hm.trans hy')) _
    apply measure_mono
    rintro ω ⟨c,hc⟩
    refine ⟨c,lt_of_not_ge fun h ↦ hc.not_ge ?_⟩
    exact spectralLeadingEigenvalue_le_of_gram_norm (Z c n ω) hn (Nat.succ_pos _) (Nat.succ_pos _)
      ha hm hD hx'.le hy'.le h
  refine ⟨U, div_pos hD hm, prob_tendsto_one_of_compl_tendsto_zero P G ?_, fail⟩
  apply fail.congr' (.of_forall fun n ↦ congrArg (P n) ?_)
  ext ω
  change (∃ c : Bool, U < L c n ω) ↔ ¬∀ c : Bool, L c n ω ≤ U
  simp only [not_forall, not_le]

end Papers.arxiv_2612_50207.SphericalDesign
