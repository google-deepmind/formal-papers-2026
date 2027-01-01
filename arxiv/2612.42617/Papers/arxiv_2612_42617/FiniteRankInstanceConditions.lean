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

public import Papers.arxiv_2612_42617.FiniteRankMinimax

/-! # Actual rank and crossover at a fixed finite-rank spectrum -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Papers.arxiv_2612_42617

/-- The spectral and crossover hypotheses of the instance theorem and the two
exact identities that put its rate and tuning in terms of the actual rank. -/
structure FiniteRankInstanceConditions {dim : ℕ → ℕ} (d : (n : ℕ) → Fin (dim n) → ℝ)
    (c : ℕ → ℝ≥0) (σsq : ℝ≥0) (a D ν : ℝ) : Prop where
  nonnegative : ∀ᶠ n in atTop, ∀ i, 0 ≤ d n i
  bounded : ∀ᶠ n in atTop, ∀ i, d n i ≤ D
  effective : ∃ t₁ > 0, ∀ᶠ n in atTop, HasEffectiveDimensionBound {d n} 1 t₁
  regular : ∀ᶠ n in atTop, HasScaleRegularity {d n} 1 a
  positive : ∀ᶠ n in atTop, 0 < cleanCrossoverScale n {d n} 1 ν σsq
  vanishing : Tendsto (fun n => cleanCrossoverScale n {d n} 1 ν σsq) atTop (𝓝 0)
  logarithmic : Tendsto (fun n : ℕ => Real.log (cleanCrossoverScale n {d n} 1 ν σsq)⁻¹ / n)
    atTop (𝓝 0)
  tuning : ∀ᶠ n in atTop, cleanCrossoverScale n {d n} 1 ν σsq =
    ((σsq : ℝ) * (Finset.univ.filter fun i => 0 < d n i).card / n)^ν⁻¹
  structured : ∀ᶠ n in atTop, classStructuredRate n {d n} (c n) σsq ν 1 =
    (σsq : ℝ) * (Finset.univ.filter fun i => 0 < d n i).card / n

/-- At a fixed spectrum the actual positive rank is allowed to be o(n). -/
theorem growingRank_instanceConditions_of_aspect_bounds {dim : ℕ →
    ℕ} (d : (n : ℕ) → Fin (dim n) → ℝ)
    (c : ℕ → ℝ≥0) (σsq : ℝ≥0) {a D ν φlo φhi : ℝ}
    (ha : 0 < a) (haD : a ≤ D) (hν : 0 < ν) (hσ : 0 < σsq) (hφ : 0 < φlo)
    (haspect : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n ∧ (dim n : ℝ) / n ≤ φhi)
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    (hrank : Tendsto (fun n : ℕ => ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)/n)
      atTop (𝓝 0))
    (hspec : ∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧
      ∃ i, 0 < d n i) :
    FiniteRankInstanceConditions d c σsq a D ν := by
  let spectra := fun n => ({d n} : Set (Fin (dim n) → ℝ))
  have hcount : ∀ᶠ n in atTop, classEigenvalueCount (spectra n) a =
      (Finset.univ.filter fun i => 0 < d n i).card := by
    filter_upwards [hspec] with n hn
    simpa [spectra, classEigenvalueCount] using finiteRank_count_at_gap ha hn.1
  have hmodel : GrowingRankModel spectra c a D φlo φhi := by
    refine ⟨haspect, hc,
      .of_forall (fun n => Set.singleton_nonempty (d n)), ?_, ?_⟩
    · filter_upwards [hspec] with n hn e he
      exact (Set.mem_singleton_iff.mp he).symm ▸ hn
    · exact hrank.congr' (hcount.mono fun n he => by simp only [he])
  have hmain := growingRank_matchingRateConditions ha (ha.le.trans haD) zero_lt_one hν hσ
    hφ hmodel.aspectRatio hc hmodel.nonempty hmodel.rankFraction (hmodel.rankBounds ha)
  refine ⟨hmain.boundedSpectra.mono (fun n h i => (h _ (Set.mem_singleton (d n)) i).1),
    hmain.boundedSpectra.mono (fun n h i => (h _ (Set.mem_singleton (d n)) i).2),
    hmain.effectiveDimension, ?_, hmain.crossoverPositive, hmain.crossoverVanishing,
    hmain.crossoverSubexponential, ?_, ?_⟩
  · filter_upwards [hspec] with n hn e he s r hs hsr hra
    obtain rfl := Set.mem_singleton_iff.mp he
    rw [finiteRank_eigenvalueCountAt hn.1 hs (hsr.trans hra),
        finiteRank_eigenvalueCountAt hn.1 (hs.trans_le hsr) hra, one_mul]
    exact mul_le_mul_of_nonneg_right hsr (by positivity)
  · filter_upwards [growingRank_unitCrossover_eventually ha hν hσ hmodel, hcount] with n ht heq
    exact ht.trans (by rw [heq])
  · have hbudget := (hrank.const_mul (σsq : ℝ)).eventually_lt_const (show (σsq :
      ℝ)*0 < a^(ν+1)/(a+1) by
      rw [mul_zero]; positivity)
    filter_upwards [hspec, hbudget, hc.eventually_le_const zero_lt_one] with n hn hsmall hcn
    rw [← finiteRank_count_at_gap ha hn.1]
    apply finiteRank_singletonStructuredRate (c n) σsq ha hn.1
    simp only [one_pow, one_mul, finiteRank_count_at_gap ha hn.1, mul_div_assoc]
    exact hsmall.le.trans (by gcongr)

/-- Specialization to a convergent positive aspect ratio. -/
theorem growingRank_instanceConditions {dim : ℕ → ℕ} (d : (n : ℕ) → Fin (dim n) → ℝ)
    (c : ℕ → ℝ≥0) (σsq : ℝ≥0) {a D ν φ : ℝ}
    (ha : 0 < a) (haD : a ≤ D) (hν : 0 < ν) (hσ : 0 < σsq) (hφ : 0 < φ)
    (haspect : Tendsto (fun n : ℕ => (dim n : ℝ)/n) atTop (𝓝 φ))
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    (hrank : Tendsto (fun n : ℕ => ((Finset.univ.filter fun i => 0 < d n i).card : ℝ)/n)
      atTop (𝓝 0))
    (hspec : ∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧
      ∃ i, 0 < d n i) :
    FiniteRankInstanceConditions d c σsq a D ν := by
  exact growingRank_instanceConditions_of_aspect_bounds (φhi :=
    φ+1) d c σsq ha haD hν hσ (half_pos hφ)
    ((haspect.eventually_const_le (half_lt_self hφ)).and (haspect.eventually_le_const
      (by linarith))) hc hrank hspec

/-- A uniform positive gap and bounded positive rank specialize the class results
to a singleton. Regularity holds up to the fixed gap, so its constants can be
chosen before the spectrum sequence. -/
theorem finiteRank_instanceConditions {dim : ℕ → ℕ} (d : (n : ℕ) → Fin (dim n) → ℝ)
    (c : ℕ → ℝ≥0) (σsq : ℝ≥0) {a D ν φ : ℝ} {K : ℕ}
    (ha : 0 < a) (haD : a ≤ D) (hν : 0 < ν) (hσ : 0 < σsq) (hφ : 0 < φ)
    (haspect : Tendsto (fun n : ℕ => (dim n : ℝ)/n) atTop (𝓝 φ))
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    (hspec : ∀ᶠ n in atTop, (∀ i, d n i = 0 ∨ a ≤ d n i ∧ d n i ≤ D) ∧
      (∃ i, 0 < d n i) ∧ (Finset.univ.filter fun i => 0 < d n i).card ≤ K) :
    FiniteRankInstanceConditions d c σsq a D ν := by
  exact growingRank_instanceConditions d c σsq ha haD hν hσ hφ haspect hc
    (rankFraction_tendsto_zero_of_bounded (hspec.mono fun _ h => h.2.2))
    (hspec.mono fun _ h => ⟨h.1,h.2.1⟩)

end Papers.arxiv_2612_42617
