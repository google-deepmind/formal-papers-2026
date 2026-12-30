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

public import Papers.arxiv_2612_42617.PolynomialCleanExcess
public import Papers.arxiv_2612_42617.TraceOptimality
public import Papers.arxiv_2612_42617.CovarianceFamilyChecks
public import Papers.arxiv_2612_42617.CrossoverLatentRate
public import Papers.arxiv_2612_42617.WeakDirectionRate

/-! # Measurement error and minimax consistency -/

@[expose] public section

open Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2612_42617

variable {p : ℕ → ℕ} {S : (n : ℕ) → Set (Fin (p n) → ℝ)}

/-- A small trace leaves many eigenvalues below the measurement variance. -/
private theorem weak_count_of_trace {n m : ℕ} {φ l : ℝ} (hl : 0 < l) (hn : 0 < n)
    (hp : φ ≤ (m : ℝ) / n) (d : Fin m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (htr : (∑ i, d i) / (n : ℝ) ≤ l * (φ / 2)) {c : ℝ≥0} (hc : l ≤ (c : ℝ)) :
    φ/2*(n : ℝ) ≤ ((Finset.univ.filter fun i => d i ≤ (c : ℝ)).card : ℝ) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hsum : l * (m : ℝ) ≤ (∑ i, d i) + l * ((Finset.univ.filter fun i =>
      d i ≤ (c : ℝ)).card : ℝ) := by
    calc
      _ = ∑ _i : Fin m, l := by simp [mul_comm]
      _ ≤ ∑ i, (d i + if d i ≤ (c : ℝ) then l else 0) := by
        apply Finset.sum_le_sum
        intro i _
        split
        · exact le_add_of_nonneg_left (hd i)
        · rename_i hi
          simpa using hc.trans (le_of_not_ge hi)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          mul_comm _ l]
  apply (mul_le_mul_iff_right₀ hl).mp
  linarith only [hsum, (div_le_iff₀ hn').mp htr,
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hn').mp hp) hl.le]

/-- A uniform lower bound over any fixed positive interval of measurement
variances. The minimax parameter set contains all orientations of each spectrum. -/
theorem constant_measurement_lower {σsq : ℝ≥0} {ν R D φ t₁ E l u : ℝ}
    (hσ : 0 < σsq) (hν : 1 ≤ ν) (hR : 0 < R) (hD : 0 ≤ D)
    (hφ : 0 < φ) (ht₁ : 0 < t₁) (hl : 0 < l) (hu : l ≤ u)
    (hd : ∀ᶠ n in atTop, ∀ d ∈ S n, ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (hnz : ∀ᶠ n in atTop, ∃ d ∈ S n, ∃ i, 0 < d i)
    (haspect : ∀ᶠ n in atTop, φ ≤ (p n : ℝ) / n)
    (he : ∀ᶠ n in atTop, HasEffectiveDimensionBound (S n) E t₁)
    (htr : HasVanishingTrace S) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ c : ℝ≥0, l ≤ (c : ℝ) → (c : ℝ) ≤ u →
      ENNReal.ofReal K ≤ minimaxLearningRisk n (S n) ν R c σsq ∧
      ENNReal.ofReal K ≤ minimaxCleanExcessRisk n (S n) ν R c σsq := by
  have hu' := hl.trans_le hu
  have hκ : 0 < φ/2 := by positivity
  have hfrac := (rotationFraction_bounds
    (show 0 < rotationKLConstant ν R u D σsq by unfold rotationKLConstant; positivity)).1
  refine ⟨rotationFraction (rotationKLConstant ν R u D σsq) / 128 *
    (min 1 (φ/2/2) * (R^2*l^2*t₁^(ν+1)/(u+D)^3)), by positivity, ?_⟩
  filter_upwards [hd, hnz, haspect, he, htr (l*(φ/2)) (by positivity),
    eventually_gt_atTop (0 : ℕ), (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (2/(φ/2)))] with n hdn hz hp heff ht hn hsize c hc hc'
  obtain ⟨d, hm, hpos⟩ := hz
  have h₀ := fun i => (hdn d hm i).1
  obtain ⟨k,hk⟩ := Finset.card_pos.mp
    (positive_count_of_effectiveDimensionBound ht₁ heff hm h₀ hpos)
  have hpiv : t₁ ≤ d k := (Finset.mem_filter.mp hk).2
  have hdk := ht₁.trans_le hpiv
  have hdk' := (hdn d hm k).2
  have hweak := weak_count_of_trace hl hn hp d h₀ (ht d hm) hc
  have hw := rotationFraction_ge_of_weak_count d c hκ
    (by simpa only [mul_comm] using (div_le_iff₀ hκ).mp hsize) hweak k
  refine (fun {x : ℝ≥0∞} (h : x ≤ minimaxLearningRisk n (S n) ν R c σsq) =>
    And.intro h (h.trans (minimaxLearningRisk_le_minimaxCleanExcessRisk _ _ _ _ _ _))) ?_
  refine le_trans ?_ (rotationRate_le_minimaxLearningRisk hm h₀ hn k hdk hσ hν hR.le hc' hdk')
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold rotationRate
  apply mul_le_mul hw _ (by positivity) (by positivity)
  have hν' : 0 ≤ ν + 1 := by linarith
  apply div_le_div₀ (by positivity) _ (by positivity) _
  · gcongr
  · gcongr

/-- Polynomial decay with a fixed lower envelope is an explicit example.
This statement does not impose the vanishing variance in PolynomialModel. -/
theorem polynomial_constant_measurement_lower {σsq : ℝ≥0} {a L U ν R φ l u : ℝ}
    (ha : 1 < a) (hL : 0 < L) (hLU : L ≤ U)
    (hσ : 0 < σsq) (hν : 1 ≤ ν) (hR : 0 < R) (hφ : 0 < φ)
    (hl : 0 < l) (hu : l ≤ u) (haspect : ∀ᶠ n in atTop, φ ≤ (p n : ℝ) / n)
    (hne : ∀ᶠ n in atTop, (S n).Nonempty)
    (hs : ∀ᶠ n in atTop, ∀ d ∈ S n, HasPolynomialSpectrum d a L U) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ c : ℝ≥0, l ≤ (c : ℝ) → (c : ℝ) ≤ u →
      ENNReal.ofReal K ≤ minimaxLearningRisk n (S n) ν R c σsq ∧
      ENNReal.ofReal K ≤ minimaxCleanExcessRisk n (S n) ν R c σsq := by
  have hU := hL.trans_le hLU
  obtain ⟨_, _, hreg⟩ := polynomial_spectralRegularity ha hL hLU
  refine constant_measurement_lower hσ hν hR hU.le hφ hL hl hu ?_ ?_ haspect
    (hs.mono fun n h => (hreg (S n) h).1) ?_
  · filter_upwards [hs] with n h d hm i
    have hi : 1 ≤ ((i.val+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    exact ⟨(show 0 ≤ L*((i.val+1 : ℕ) : ℝ)^(-a) by positivity).trans (h d hm i).1,
      (h d hm i).2.trans (mul_le_of_le_one_right hU.le
        (Real.rpow_le_one_of_one_le_of_nonpos hi (by linarith)))⟩
  · filter_upwards [haspect, hne, hs] with n hp hh h
    obtain ⟨d, hm⟩ := hh
    have hp' : 0 < p n := Nat.pos_of_ne_zero fun he => by
      simp only [he, Nat.cast_zero, zero_div] at hp
      exact hφ.not_ge hp
    let i : Fin (p n) := ⟨0,hp'⟩
    exact ⟨d, hm, i, hL.trans_le (by simpa [i] using (h d hm i).1)⟩
  · obtain ⟨B,hB⟩ := polynomial_uniform_trace
      (S := fun n => {d : Fin (p n) → ℝ | HasPolynomialSpectrum d a L U})
      ha hU.le (fun _ _ h => h)
    intro ε hε
    filter_upwards [hs, (tendsto_const_div_atTop_nhds_zero_nat B).eventually
      (gt_mem_nhds hε)] with n h hn d hm
    exact (div_le_div_of_nonneg_right (hB n d (h d hm)) (by positivity)).trans hn.le

/-- Vanishing measurement error suffices for uniform consistency under the
hypotheses of Theorem 4.2. The clean oracle includes the measurement loss. -/
theorem vanishing_measurement_consistency {σsq : ℝ≥0} {ν R D φ Φ t₁ E : ℝ}
    (hσ : 0 < σsq) (hν : 1 ≤ ν) (hR : 0 < R) (hD : 0 ≤ D)
    (hφ : 0 < φ) (hΦ : φ ≤ Φ) (ht₁ : 0 < t₁) (hE : 0 ≤ E)
    (hd : ∀ᶠ n in atTop, ∀ d ∈ S n, ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (hnz : ∀ᶠ n in atTop, ∃ d ∈ S n, ∃ i, 0 < d i)
    (haspect : ∀ᶠ n in atTop, φ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ Φ)
    (he : ∀ᶠ n in atTop, HasEffectiveDimensionBound (S n) E t₁)
    (htr : HasVanishingTrace S) {c : ℕ → ℝ≥0}
    (hc : Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) atTop (𝓝 0) ∧
    Tendsto (fun n => minimaxCleanExcessRisk n (S n) ν R (c n) σsq) atTop (𝓝 0) := by
  have hν₀ := zero_lt_one.trans_le hν
  obtain ⟨ht, hlim, _⟩ := crossover_limits_of_vanishingTrace hR hν₀
    (show (0:ℝ) < σsq from hσ) ht₁ hd hnz (haspect.mono fun _ hp => hp.2) he htr
  obtain ⟨k, hk⟩ := exists_nat_gt ν
  have hq : ν ≤ 2 * ((k+1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨A, hA⟩ := exists_gt (max 2 (Φ/biasComparisonTolerance))
  have hA₂ := (le_max_left _ _).trans hA.le
  have htol : 0 < biasComparisonTolerance := by norm_num [biasComparisonTolerance]
  have hAφ : Φ/A < biasComparisonTolerance :=
    (div_lt_iff₀ (show 0 < A by linarith)).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ htol).mp ((le_max_right _ _).trans_lt hA))
  obtain ⟨b, hb⟩ := exists_gt (2*(2+Real.sqrt Φ)^2)
  obtain ⟨_, M, _, _, hrate⟩ := thresholdTikhonov_minimax_matching_rate_of_vanishingTrace
    k σsq hσ hR hν hD hφ hΦ hE hA₂ hAφ hb hq
  have hr := hrate S c hd haspect hc ⟨t₁, ht₁, he⟩ hnz htr
  have hupper := ENNReal.tendsto_ofReal (((hlim.rpow_const_nhds_zero hν₀).const_mul (R^2)).add
    (hc.const_mul (R^2*D^(ν-1))))
  have hscaled := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hupper
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero, add_zero, ENNReal.ofReal_zero] at hscaled
  have hl : Tendsto (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hd, ht, hr] with n hdn htn hrn
    refine (hrn.2.1.trans hrn.2.2).trans (mul_le_mul_right ?_ _)
    refine iSup_le fun d => iSup_le fun hm => ENNReal.ofReal_le_ofReal (add_le_add ?_
      (sourcePerturbationRate_le_linear d (c n) hν hD (hdn d hm)))
    refine le_trans ?_ (classStructuredRate_crossover_bounds (S := S n) ⟨d,hm⟩
      (c n) σsq (zero_le_one.trans hν) htn rfl).2
    apply csSup_le
    · exact ⟨_, d, Set.mem_singleton d, 1, one_pos, rfl⟩
    · rintro _ ⟨a,ha,s,hs,rfl⟩
      rw [Set.mem_singleton_iff.mp ha]
      exact structuredRateAt_le_classStructuredRate hm (c n) σsq ν R hs
  refine ⟨hl, ?_⟩
  have htotal := (ENNReal.tendsto_ofReal (hc.const_mul (D^(ν-1)*R^2))).add hl
  simp only [mul_zero, ENNReal.ofReal_zero, zero_add] at htotal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htotal
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hd] with n hdn
  exact minimaxCleanExcessRisk_le_add_minimaxLearningRisk fun _ _ hs =>
    ENNReal.ofReal_le_ofReal (measurementLoss_le_orientedSource (c n) hν hD
      (fun d hm i => (hdn d hm i).2) hs)

/-- For bounded measurement variances, either benchmark gives the same criterion
for consistency. The variance need not have a limit a priori. -/
theorem minimax_consistency_iff {σsq : ℝ≥0} {ν R D φ Φ t₁ E u : ℝ}
    (hσ : 0 < σsq) (hν : 1 ≤ ν) (hR : 0 < R) (hD : 0 ≤ D)
    (hφ : 0 < φ) (hΦ : φ ≤ Φ) (ht₁ : 0 < t₁) (hE : 0 ≤ E)
    (hd : ∀ᶠ n in atTop, ∀ d ∈ S n, ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (hnz : ∀ᶠ n in atTop, ∃ d ∈ S n, ∃ i, 0 < d i)
    (haspect : ∀ᶠ n in atTop, φ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ Φ)
    (he : ∀ᶠ n in atTop, HasEffectiveDimensionBound (S n) E t₁)
    (htr : HasVanishingTrace S) {c : ℕ → ℝ≥0} (hu : ∀ᶠ n in atTop, (c n : ℝ) ≤ u) :
    (Tendsto (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) atTop (𝓝 0) ↔
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)) ∧
    (Tendsto (fun n => minimaxCleanExcessRisk n (S n) ν R (c n) σsq) atTop (𝓝 0) ↔
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0)) := by
  have suff := fun hc => vanishing_measurement_consistency (c := c)
    hσ hν hR hD hφ hΦ ht₁ hE hd hnz haspect he htr hc
  have nec : Tendsto (fun n => minimaxLearningRisk n (S n) ν R (c n) σsq) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) := by
    intro hr
    refine tendsto_order.mpr ⟨fun _ hl => Eventually.of_forall fun n =>
      hl.trans_le (c n).val_nonneg, ?_⟩
    intro l hl
    by_cases hlu : l ≤ u
    · obtain ⟨K,hK,hlo⟩ := constant_measurement_lower hσ hν hR hD hφ ht₁ hl hlu
        hd hnz (haspect.mono fun _ hp => hp.1) he htr
      filter_upwards [hu, hlo, hr.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hK))]
        with n hcn hb hsmall
      exact lt_of_not_ge fun h => (not_le_of_gt hsmall) (hb (c n) h hcn).1
    · exact hu.mono fun _ h => h.trans_lt (lt_of_not_ge hlu)
  refine ⟨⟨nec, fun hc => (suff hc).1⟩, ⟨fun hr => nec ?_, fun hc => (suff hc).2⟩⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
    (Eventually.of_forall fun _ => zero_le)
    (Eventually.of_forall fun n =>
      minimaxLearningRisk_le_minimaxCleanExcessRisk n (S n) ν R (c n) σsq)

end Papers.arxiv_2612_42617
