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

public import Papers.arxiv_2612_42617.MatchingMinimax

/-! # Matching-rate hypotheses for spectra of sublinear rank -/

@[expose] public section

open Filter Matrix
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

/-- Below the smallest positive eigenvalue, the threshold count equals the rank. -/
theorem finiteRank_eigenvalueCountAt {d : Fin p → ℝ} {a D s : ℝ}
    (hgap : ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) (hs : 0 < s) (hsa : s ≤ a) :
    eigenvalueCountAt d s = (Finset.univ.filter fun i => 0 < d i).card := by
  unfold eigenvalueCountAt
  congr 1
  apply Finset.filter_congr
  intro i _
  refine ⟨lt_of_lt_of_le hs, fun hi => ?_⟩
  rcases hgap i with hz | hd
  · exact False.elim ((ne_of_gt hi) hz)
  · exact hsa.trans hd.1

/-- Below the positive spectral gap, the rank bounds the effective dimension. -/
theorem finiteRank_effectiveDimension {d : Fin p → ℝ} {a D r : ℝ} (ha : 0 < a)
    (hgap : ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) (hr : 0 < r) (hra : r ≤ a) :
    effectiveDimension (diagonal d) r ≤ (eigenvalueCountAt d r : ℝ) := by
  have hd (i) : 0 ≤ d i := (hgap i).elim (fun h => h.ge) (fun h => ha.le.trans h.1)
  rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) hr,
    trace_whitenedPopulation_diagonal d hd hr, finiteRank_eigenvalueCountAt hgap hr hra]
  calc
    ∑ i, d i / (d i + r) ≤ ∑ i, (if 0 < d i then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with hi
      · exact (div_le_one (add_pos hi hr)).2 (le_add_of_nonneg_right hr.le)
      · simp [le_antisymm (le_of_not_gt hi) (hd i)]
    _ = _ := by simp [Finset.sum_boole]

private theorem classEigenvalueCount_le_of_all {spectra : Set (Fin p → ℝ)} (hne : spectra.Nonempty)
    {s : ℝ} {K : ℕ} (hle : ∀ d ∈ spectra, eigenvalueCountAt d s ≤ K) :
    classEigenvalueCount spectra s ≤ K := by
  apply csSup_le (hne.image _)
  rintro _ ⟨d, hd, rfl⟩
  exact hle d hd

/-- At every sample size where the algebraic crossover lies below the gap, it
equals the supremum defining the clean crossover. The class count at the gap
is the maximal rank. -/
theorem finiteRank_cleanCrossoverScale {spectra : Set (Fin p → ℝ)} {a D R ν σ : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σ) (hn : 0 < n)
    (hne : spectra.Nonempty) (hgap : ∀ d ∈ spectra, ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D)
    (hq : 0 < classEigenvalueCount spectra a)
    (hsmall : (σ / R ^ 2 * classEigenvalueCount spectra a / n) ^ ν⁻¹ ≤ a) :
    cleanCrossoverScale n spectra R ν σ =
      (σ / R^2 * classEigenvalueCount spectra a / n) ^ ν⁻¹ := by
  let q := classEigenvalueCount spectra a
  let x := (σ / R^2 * q / n) ^ ν⁻¹
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hbase : 0 < σ / R^2 * q / n := by positivity
  have hx : 0 < x := Real.rpow_pos_of_pos hbase _
  have hxν : R^2 * x^ν = σ*q/n := by
    dsimp only [x]
    rw [Real.rpow_inv_rpow hbase.le hν.ne']
    field_simp
  have hcount {s : ℝ} (hs : 0 < s) : classEigenvalueCount spectra s ≤ q := by
    apply classEigenvalueCount_le_of_all hne
    intro d hd
    apply le_trans _ (eigenvalueCountAt_le_class hd a)
    rcases le_total a s with has | hsa
    · exact eigenvalueCountAt_antitone d has
    · rw [finiteRank_eigenvalueCountAt (hgap d hd) hs hsa,
        finiteRank_eigenvalueCountAt (hgap d hd) ha le_rfl]
  have hqx : q ≤ classEigenvalueCount spectra x := by
    apply classEigenvalueCount_le_of_all hne
    intro d hd
    exact (eigenvalueCountAt_antitone d hsmall).trans (eigenvalueCountAt_le_class hd x)
  let S := {s : ℝ | 0 < s ∧ R^2 * s^ν ≤ σ * classEigenvalueCount spectra s / n}
  have hmem : x ∈ S := ⟨hx, hxν.trans_le (by gcongr)⟩
  have hub : ∀ s ∈ S, s ≤ x := by
    rintro s ⟨hs, hb⟩
    apply (Real.rpow_le_rpow_iff hs.le hx.le hν).mp
    apply le_of_mul_le_mul_left (a := R^2) _ (sq_pos_of_pos hR)
    rw [hxν]
    exact hb.trans (by gcongr; exact_mod_cast hcount hs)
  exact le_antisymm (csSup_le ⟨x, hmem⟩ hub) (le_csSup ⟨x, hub⟩ hmem)

private theorem finiteRank_log_scale {b ν : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => Real.log (((b / n)^ν⁻¹)⁻¹) / n) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto (fun n : ℕ => Real.log b / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply Tendsto.congr' _ (by simpa using (hlog.sub hc).const_mul ν⁻¹)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.log_inv, Real.log_rpow (div_pos hb hn'), Real.log_div hb.ne' hn'.ne']
  ring

private theorem finiteRank_classCount_bounds {spectra : Set (Fin p → ℝ)} {a D : ℝ} {K : ℕ}
    (ha : 0 < a) (hne : spectra.Nonempty)
    (hspec : ∀ d ∈ spectra, (∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) ∧
      (∃ i, 0 < d i) ∧ (Finset.univ.filter fun i => 0 < d i).card ≤ K) :
    1 ≤ classEigenvalueCount spectra a ∧ classEigenvalueCount spectra a ≤ K := by
  constructor
  · obtain ⟨d, hd⟩ := hne
    obtain ⟨i, hi⟩ := (hspec d hd).2.1
    apply le_trans _ (eigenvalueCountAt_le_class hd a)
    rw [finiteRank_eigenvalueCountAt (hspec d hd).1 ha le_rfl]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · apply classEigenvalueCount_le_of_all hne
    intro d hd
    rw [finiteRank_eigenvalueCountAt (hspec d hd).1 ha le_rfl]
    exact (hspec d hd).2.2

private theorem finiteRank_weakDirectionBound {spectra : Set (Fin p → ℝ)}
    {φlo ν R : ℝ} {K : ℕ} {c σsq : ℝ≥0} (hsize : (K : ℝ) ≤ (φlo / 2) * n)
    (hdim : φlo * n ≤ p) (hK : ∀ d ∈ spectra, (Finset.univ.filter fun i => 0 < d i).card ≤ K) :
    HasWeakDirectionBound n spectra c σsq ν R (φlo/2) := by
  intro d hd _
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => d i ≤ (c : ℝ))
  have hsub : (Finset.univ.filter fun i => ¬ d i ≤ (c : ℝ)) ⊆
      (Finset.univ.filter fun i => 0 < d i) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      c.val_nonneg.trans_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)⟩
  have hremain := (Finset.card_le_card hsub).trans (hK d hd)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hle : p ≤ (Finset.univ.filter fun i => d i ≤ (c : ℝ)).card + K := by omega
  have hle' : (p : ℝ) ≤ ((Finset.univ.filter fun i => d i ≤ (c : ℝ)).card :
    ℝ) + K := by exact_mod_cast hle
  linarith

/-- A positive gap and a uniform rank envelope of order o(n) verify the matching
rate hypotheses with the same constants for every admissible sequence. -/
theorem growingRank_matchingRateConditions {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {σsq : ℝ≥0}
    {a D φlo φ ν R : ℝ} {K : ℕ → ℕ}
    (ha : 0 < a) (hD : 0 ≤ D) (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σsq) (hφlo : 0 < φlo)
    (hratio : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n ∧ (dim n : ℝ) / n ≤ φ)
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    (hne : ∀ᶠ n in atTop, (spectra n).Nonempty)
    (hrank : Tendsto (fun n : ℕ => (K n : ℝ)/n) atTop (𝓝 0))
    (hspec : ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) ∧
      (∃ i, 0 < d i) ∧ (Finset.univ.filter fun i => 0 < d i).card ≤ K n) :
    MatchingRateConditions spectra c (fun n => cleanCrossoverScale n (spectra n) R ν σsq)
      σsq ν R D φ 1 1 (φlo/2) := by
  let b := (σsq : ℝ) / R^2
  let lo (n : ℕ) := (b/n)^ν⁻¹
  let hi (n : ℕ) := (b*K n/n)^ν⁻¹
  let t (n : ℕ) := cleanCrossoverScale n (spectra n) R ν σsq
  have hb : 0 < b := div_pos hσ (sq_pos_of_pos hR)
  have hbase : Tendsto (fun n : ℕ => b*K n/n) atTop (𝓝 0) := by
    simpa only [mul_div_assoc, mul_zero] using hrank.const_mul b
  have hhi : Tendsto hi atTop (𝓝 0) := hbase.rpow_const_nhds_zero (inv_pos.mpr hν)
  have hbnds : ∀ᶠ n in atTop, 0 < lo n ∧ lo n ≤ t n ∧ t n ≤ hi n := by
    filter_upwards [hne, hspec, hhi.eventually_lt_const ha, eventually_gt_atTop (0 : ℕ)] with
      n hne' hspec' hsmall hn
    obtain ⟨hone, hK⟩ := finiteRank_classCount_bounds ha hne' hspec'
    let q := classEigenvalueCount (spectra n) a
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast hone
    have hqK : (q : ℝ) ≤ K n := by exact_mod_cast hK
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hlow : lo n ≤ (b*q/n)^ν⁻¹ := by
      apply Real.rpow_le_rpow (div_nonneg hb.le hn'.le) _ (inv_nonneg.mpr hν.le)
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hb.le hq) hn'.le
    have hupp : (b*q/n)^ν⁻¹ ≤ hi n := by
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqK hb.le) hn'.le)
          (inv_nonneg.mpr hν.le)
    have heq : t n = (b*q/n)^ν⁻¹ := finiteRank_cleanCrossoverScale ha hR hν hσ hn hne'
      (fun d hd => (hspec' d hd).1) hone (hupp.trans hsmall.le)
    rw [heq]
    exact ⟨Real.rpow_pos_of_pos (div_pos hb hn') _, hlow, hupp⟩
  have htpos := hbnds.mono fun _ h => h.1.trans_le h.2.1
  have htlim : Tendsto t atTop (𝓝 0) :=
    squeeze_zero' (htpos.mono fun _ h => h.le) (hbnds.mono fun _ h => h.2.2) hhi
  have hsize := hrank.eventually_le_const (half_pos hφlo)
  refine ⟨?_, hratio.mono (fun _ h => h.2), hc, ⟨a, ha, ?_⟩, ⟨a, ha, ?_⟩,
    Eventually.of_forall (fun _ => rfl), htpos, htlim, ?_, ?_⟩
  · filter_upwards [hspec] with n h d hd i
    rcases (h d hd).1 i with hz | hp
    · simpa [hz] using hD
    · exact ⟨ha.le.trans hp.1, hp.2⟩
  · filter_upwards [hspec] with n h d hd r hr hra
    simpa using finiteRank_effectiveDimension ha (h d hd).1 hr hra
  · filter_upwards [hspec] with n h d hd s r hs hsr hra
    rw [finiteRank_eigenvalueCountAt (h d hd).1 hs (hsr.trans hra),
      finiteRank_eigenvalueCountAt (h d hd).1 (hs.trans_le hsr) hra, one_mul]
    exact mul_le_mul_of_nonneg_right hsr (by positivity)
  · change Tendsto (fun n : ℕ => Real.log (t n)⁻¹ / n) atTop (𝓝 0)
    apply squeeze_zero' _ _ (finiteRank_log_scale (ν := ν) hb)
    · filter_upwards [htpos, htlim.eventually_lt_const zero_lt_one] with n ht ht1
      exact div_nonneg (Real.log_nonneg ((one_le_inv₀ ht).mpr ht1.le)) (Nat.cast_nonneg _)
    · filter_upwards [hbnds] with n h
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [Real.log_inv, Real.log_inv]
      exact neg_le_neg (Real.log_le_log h.1 h.2.1)
  · filter_upwards [hspec, hsize, hratio, eventually_gt_atTop (0 : ℕ)] with n h hK hp hn
    apply finiteRank_weakDirectionBound
    · exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hK
    · exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hp.1
    · exact fun d hd => (h d hd).2.2

/-- Fixed positive spectral gap and bounded rank imply all matching-rate
hypotheses in the proportional regime. The two spectral regularity constants
are one, and the weak-coordinate fraction is half the lower aspect ratio. -/
theorem finiteRank_matchingRateConditions {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {c : ℕ → ℝ≥0} {σsq : ℝ≥0}
    {a D φlo φ ν R : ℝ} {K : ℕ}
    (ha : 0 < a) (hD : 0 ≤ D) (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σsq) (hφlo : 0 < φlo)
    (hratio : ∀ᶠ n in atTop, φlo ≤ (dim n : ℝ) / n ∧ (dim n : ℝ) / n ≤ φ)
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0))
    (hne : ∀ᶠ n in atTop, (spectra n).Nonempty)
    (hspec : ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) ∧
      (∃ i, 0 < d i) ∧ (Finset.univ.filter fun i => 0 < d i).card ≤ K) :
    MatchingRateConditions spectra c (fun n => cleanCrossoverScale n (spectra n) R ν σsq)
      σsq ν R D φ 1 1 (φlo/2) := by
  exact growingRank_matchingRateConditions (K := fun _ => K) ha hD hR hν hσ hφlo hratio hc hne
    (tendsto_const_div_atTop_nhds_zero_nat _) hspec

end Papers.arxiv_2612_42617
