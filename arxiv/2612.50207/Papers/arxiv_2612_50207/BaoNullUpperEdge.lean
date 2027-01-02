/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SampleCCASpectrum
import Mathlib.Tactic

/-! # From Bao et al.'s squared null edge to the ordinary CCA upper edge

The probabilistic input is equation (1.9) of Bao, Hu, Pan and Zhou (2019),
Theorem 1.5. Its dimensions are strictly ordered and its edge uses the actual
ratios at sample size n. The conclusion uses a fixed correlation threshold.
-/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Topology ENNReal

/-- The squared upper edge d₊ in equation (1.7), evaluated at two aspect ratios. -/
noncomputable def baoSquaredUpperEdge (x y : ℝ) : ℝ :=
  (Real.sqrt (x*(1-y)) + Real.sqrt (y*(1-x)))^2

/-- Upper tail for the largest eigenvalue of C_yx under the standard Gaussian null.
Here p and q denote the actual feature dimensions. -/
noncomputable def gaussianCCAEigenvalueTail (n p q : ℕ) (u : ℝ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin q)))
    {z | u < sSup (spectrum ℝ (ccaMatrixYX (empiricalGram (Matrix.of fun i j ↦ z i j))))}

/-- Bao et al., Theorem 1.5 (1.9), as an explicit input. For each sufficiently small
fixed positive ε, the probability above the finite-sample squared edge plus ε
is bounded by C/nˡ for each prescribed positive integer l. -/
def BaoGaussianNullUpperEdge : Prop :=
  ∀ (P Q : ℕ → ℕ) (y₁ y₂ : ℝ), 0 < y₂ → y₂ ≤ y₁ → y₁ + y₂ < 1 →
    (∀ n, 0 < Q n ∧ Q n < P n) →
    Tendsto (fun n ↦ (P n : ℝ)/n) atTop (𝓝 y₁) →
    Tendsto (fun n ↦ (Q n : ℝ)/n) atTop (𝓝 y₂) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ l : ℕ, 0 < l →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
        gaussianCCAEigenvalueTail n (P n) (Q n)
          (baoSquaredUpperEdge ((P n : ℝ)/n) ((Q n : ℝ)/n) + ε) ≤
            ENNReal.ofReal (C / (n : ℝ)^l)

/-- In the full-rank regime, squaring a fixed nonnegative threshold gives exactly
the same Gaussian exceedance probability on the eigenvalue scale. -/
theorem standardGaussianCCATail_eq_eigenvalueTail (n p q : ℕ) (hd : max p (q+1) ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    standardGaussianCCATail n p q t = gaussianCCAEigenvalueTail n p (q+1) (t^2) := by
  unfold standardGaussianCCATail gaussianCCAEigenvalueTail
  apply measure_congr
  filter_upwards [standardGaussian_marginalGrams_posDef_ae n p (q+1) hd] with z hz
  let Z := Matrix.of fun i j ↦ z i j
  change (t < ordinaryLeadingRootOfPair (Z.toCols₁, Z.toCols₂)) ↔
    (t^2 < sSup (spectrum ℝ (ccaMatrixYX (empiricalGram Z))))
  simpa only [fromCols_toCols] using
    lt_ordinaryLeadingRootOfPair_iff_sq_lt_sSup_spectrum Z.toCols₁ Z.toCols₂ hz.1 hz.2 ht

/-- A single positive ε below Bao's tolerance fits between the moving squared edge
and t² for all sufficiently large samples. -/
theorem baoSquaredUpperEdge_eventually_lt_threshold
    {x y : ℕ → ℝ} {a b t ε₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (ht : Real.sqrt (a*(1-b)) + Real.sqrt (b*(1-a)) < t) (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ ∀ᶠ n in atTop, baoSquaredUpperEdge (x n) (y n) + ε < t^2 := by
  let e := Real.sqrt (a*(1-b)) + Real.sqrt (b*(1-a))
  have he : 0 ≤ e := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hgap : 0 < t^2 - e^2 := sub_pos.mpr ((sq_lt_sq₀ he (he.trans ht.le)).2 ht)
  obtain ⟨ε, hε, hm⟩ := exists_between (lt_min hε₀ hgap)
  have hcont : Continuous (fun z : ℝ × ℝ ↦ baoSquaredUpperEdge z.1 z.2) := by
    unfold baoSquaredUpperEdge
    fun_prop
  have hlim : Tendsto (fun n ↦ baoSquaredUpperEdge (x n) (y n)) atTop (𝓝 (e^2)) :=
    (hcont.tendsto (a,b)).comp (hx.prodMk_nhds hy)
  have hmargin := hm.trans_le (min_le_right _ _)
  refine ⟨ε, hε, hm.trans_le (min_le_left _ _), ?_⟩
  filter_upwards [hlim.eventually_lt_const (show e^2 < t^2 - ε by linarith)] with n hn
  linarith

private theorem min_ratio_limit {p q : ℕ → ℕ} {a b : ℝ}
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 a))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 b)) :
    Tendsto (fun n ↦ ((min (p n) (q n) : ℕ) : ℝ)/n) atTop (𝓝 (min a b)) := by
  apply (hp.min hq).congr
  intro n
  simpa only [Nat.cast_min] using
    min_div_div_right (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (p n : ℝ) (q n : ℝ)

private theorem max_ratio_limit {p q : ℕ → ℕ} {a b : ℝ}
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 a))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 b)) :
    Tendsto (fun n ↦ ((max (p n) (q n) : ℕ) : ℝ)/n) atTop (𝓝 (max a b)) := by
  apply (hp.max hq).congr
  intro n
  simpa only [Nat.cast_max] using
    max_div_div_right (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (p n : ℝ) (q n : ℝ)

/-- The fixed-threshold correlation tail inherits the polynomial bounds of (1.9).
The relative ordering may vary with n, including infinitely many ties. -/
theorem standardGaussianCCATail_polynomial_bound_of_bao (hBao : BaoGaussianNullUpperEdge)
    {γx γy : ℝ} (hx₀ : 0 < γx) (hy₀ : 0 < γy) (hsum : γx + γy < 1)
    (p q : ℕ → ℕ) (hx : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 γx))
    (hy : Tendsto (fun n ↦ ((q n+1 : ℕ) : ℝ)/n) atTop (𝓝 γy))
    {t : ℝ} (ht : Real.sqrt (γx*(1-γy)) + Real.sqrt (γy*(1-γx)) < t) :
    ∀ l : ℕ, 0 < l → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      standardGaussianCCATail n (p n) (q n) t ≤ ENNReal.ofReal (C / (n : ℝ)^l) := by
  -- Q is the smaller view. P is the larger one, padded by one column only at equality.
  -- The floor at one only affects possible initial samples without X features.
  let Q := fun n ↦ max 1 (min (p n) (q n+1))
  let P := fun n ↦ max (max (p n) (q n+1)) (Q n+1)
  have hp : ∀ᶠ n in atTop, 0 < p n := by
    filter_upwards [hx.eventually (lt_mem_nhds hx₀)] with n hn
    by_contra! h
    have hzero : p n = 0 := by omega
    change 0 < (p n : ℝ)/n at hn
    simp [hzero] at hn
  have hQ : Tendsto (fun n ↦ (Q n : ℝ)/n) atTop (𝓝 (min γx γy)) := by
    apply (min_ratio_limit hx hy).congr'
    filter_upwards [hp] with n h
    rw [show Q n = min (p n) (q n+1) by dsimp [Q]; omega]
  have hQ' : Tendsto (fun n ↦ ((Q n+1 : ℕ) : ℝ)/n) atTop (𝓝 (min γx γy)) := by
    have h := hQ.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    rw [add_zero] at h
    apply h.congr
    intro n
    change (Q n : ℝ)/n + 1/n = _
    rw [← add_div]
    simp
  have hP : Tendsto (fun n ↦ (P n : ℝ)/n) atTop (𝓝 (max γx γy)) := by
    have h := max_ratio_limit (max_ratio_limit hx hy) hQ'
    rwa [max_eq_left (show min γx γy ≤ max γx γy from
      (min_le_left _ _).trans (le_max_left _ _))] at h
  have hstrict (n) : 0 < Q n ∧ Q n < P n := by dsimp [Q, P]; omega
  have hsum' : max γx γy + min γx γy < 1 := by
    rcases le_total γx γy with h | h
    · rwa [max_eq_right h, min_eq_left h, add_comm]
    · rwa [max_eq_left h, min_eq_right h]
  obtain ⟨ε₀, hε₀, hbound⟩ := hBao P Q _ _ (lt_min hx₀ hy₀)
    ((min_le_left _ _).trans (le_max_left _ _)) hsum' hstrict hP hQ
  have ht' : Real.sqrt (max γx γy * (1-min γx γy)) +
      Real.sqrt (min γx γy * (1-max γx γy)) < t := by
    rcases le_total γx γy with h | h
    · rwa [max_eq_right h, min_eq_left h, add_comm]
    · rwa [max_eq_left h, min_eq_right h]
  obtain ⟨ε, hε, hsmall, hthreshold⟩ :=
    baoSquaredUpperEdge_eventually_lt_threshold hP hQ ht' hε₀
  have ht₀ : 0 ≤ t := (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ht.le
  have hdim := eventual_sample_dimensions hP hQ (hx₀.trans_le (le_max_left _ _))
    (lt_min hx₀ hy₀) hsum'
  intro l hl
  obtain ⟨C, hC, hprob⟩ := hbound ε hε hsmall l hl
  refine ⟨C, hC, ?_⟩
  filter_upwards [hp, hdim, hthreshold, hprob] with n hn hd he htail
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hq : Q n = min k (q n)+1 := by dsimp [Q]; omega
  have hP' : P n = max (max k (q n)+1) (min k (q n)+2) := by dsimp [P, Q]; omega
  have hPn : P n ≤ n := by omega
  calc
    standardGaussianCCATail n (p n) (q n) t ≤
        standardGaussianCCATail n (P n) (min k (q n)) t := by
      rw [hk, hP']
      exact standardGaussianCCATail_le_strictOrder n k (q n) t (hP' ▸ hPn)
    _ = gaussianCCAEigenvalueTail n (P n) (Q n) (t^2) := by
      rw [hq]
      exact standardGaussianCCATail_eq_eigenvalueTail n (P n) _ (by omega) ht₀
    _ ≤ gaussianCCAEigenvalueTail n (P n) (Q n) _ :=
      measure_mono (fun _ hz ↦ lt_trans he hz)
    _ ≤ _ := htail

/-- The ordinary CCA upper edge at any admissible limiting aspect ratios, conditional
only on Bao et al.'s Gaussian largest-eigenvalue upper bound. -/
theorem standardGaussianCCAUpperEdge_of_bao (hBao : BaoGaussianNullUpperEdge)
    {γx γy : ℝ} (hx : 0 < γx) (hy : 0 < γy) (hs : γx + γy < 1) :
    StandardGaussianCCAUpperEdge γx γy := by
  intro p q hpx hqy t ht
  obtain ⟨C, _, hb⟩ :=
    standardGaussianCCATail_polynomial_bound_of_bao hBao hx hy hs p q hpx hqy ht 1 Nat.one_pos
  have hlim := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le)
  simpa only [pow_one] using hb

end Papers.arxiv_2612_50207
