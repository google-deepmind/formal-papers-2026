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

public import Papers.arxiv_2612_42617.FiniteRankConditions

/-! # The finite-rank rate under a uniform spectral gap

Below the uniform spectral gap, the count at the gap equals the number of
positive coordinates. Once the sample size permits, the structured term is
exactly the variance times this rank divided by the sample size.
-/

@[expose] public section

open Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2612_42617

variable {p n : ℕ}

theorem finiteRank_count_at_gap {d : Fin p → ℝ} {a D : ℝ} (ha : 0 < a)
    (hd : ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) :
    eigenvalueCountAt d a = (Finset.univ.filter fun i => 0 < d i).card :=
  finiteRank_eigenvalueCountAt hd ha le_rfl

/-- The class count at the spectral gap is the actual maximal positive rank. -/
theorem finiteRank_classCount_isGreatest {S : Set (Fin p → ℝ)} {a D : ℝ}
    (ha : 0 < a) (hne : S.Nonempty) (hd : ∀ d ∈ S, ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) :
    IsGreatest ((fun d : Fin p → ℝ => (Finset.univ.filter fun i => 0 < d i).card) '' S)
      (classEigenvalueCount S a) := by
  have hb : BddAbove ((fun d => eigenvalueCountAt d a) '' S) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨d, _, rfl⟩
    exact (Finset.card_filter_le ..).trans_eq (by simp)
  obtain ⟨d, hmem, heq⟩ := Nat.sSup_mem (hne.image (fun d => eigenvalueCountAt d a)) hb
  refine ⟨⟨d, hmem, (finiteRank_count_at_gap ha (hd d hmem)).symm.trans heq⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  change (Finset.univ.filter fun i => 0 < e i).card ≤ _
  rw [← finiteRank_count_at_gap ha (hd e he)]
  exact eigenvalueCountAt_le_class he _

theorem finiteRank_singletonStructuredRate {d : Fin p → ℝ} {a D ν R : ℝ}
    (c σsq : ℝ≥0) (ha : 0 < a) (hd : ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D)
    (hbudget : (σsq : ℝ) * eigenvalueCountAt d a / n ≤ R ^ 2 * a ^ (ν + 1) / (a + c)) :
    classStructuredRate n {d} c σsq ν R = (σsq : ℝ) * eigenvalueCountAt d a / n := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, d, Set.mem_singleton d, a, ha, rfl⟩
    · rintro _ ⟨e, he, s, hs, rfl⟩
      obtain rfl : e = d := he
      apply (min_le_right _ _).trans
      change (σsq : ℝ) * (eigenvalueCountAt e s : ℝ) / n ≤ _
      have hcount : eigenvalueCountAt e s ≤ eigenvalueCountAt e a := by
        rw [finiteRank_count_at_gap ha hd]
        exact Finset.card_le_card (Finset.monotone_filter_right _ fun i _ hi => hs.trans_le hi)
      gcongr
  · have h := structuredRateAt_le_classStructuredRate (n := n) (Set.mem_singleton d) c σsq ν R ha
    change min _ ((σsq : ℝ) * eigenvalueCountAt d a / n) ≤ _ at h
    rwa [min_eq_right hbudget] at h

/-- Uniform bounds on the perturbation functional, using one positive eigenvalue
for the lower bound and the spectral gap for the upper bound. -/
theorem finiteRank_perturbation_bounds {d : Fin p → ℝ} {a D ν R : ℝ} (c : ℝ≥0)
    (ha : 0 < a) (hν : 1 ≤ ν) (hd : ∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D)
    (hne : ∃ i, 0 < d i) (hc : (c : ℝ) ≤ 1) :
    (R^2 * a^(ν+1) / (D+1)^3) * (c : ℝ)^2 ≤ sourcePerturbationRate d c ν R ∧
    sourcePerturbationRate d c ν R ≤ (R^2 * D^(ν+1) / a^3) * (c : ℝ)^2 := by
  obtain ⟨i, hi⟩ := hne
  have hpos := (hd i).resolve_left hi.ne'
  have hD := hi.trans_le hpos.2
  have hnneg (j) : 0 ≤ d j := (hd j).elim (fun h => h.ge) (fun h => ha.le.trans h.1)
  have hscore (j : Fin p) : (c : ℝ)^2 * d j^(ν+1) / (d j+c)^3 ≤
      (perturbationMaximum d c ν : ℝ) := by
    apply (Real.le_coe_toNNReal _).trans
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k => Real.toNNReal
      ((c : ℝ)^2 * d k^(ν+1) / (d k+c)^3)) (Finset.mem_univ j))
  constructor
  · calc
      _ = R^2 * ((c : ℝ)^2 * a^(ν+1) / (D+1)^3) := by ring
      _ ≤ R^2 * ((c : ℝ)^2 * d i^(ν+1) / (d i+c)^3) := by
        gcongr <;> linarith [hpos.1, hpos.2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hscore i) (sq_nonneg _)
  · by_cases h : 0 < sourcePerturbationRate d c ν R
    · obtain ⟨j, hj, hval⟩ := exists_positive_perturbation_pivot d hnneg c hν h
      have hj' := (hd j).resolve_left hj.ne'
      rw [hval]
      calc
        _ ≤ R^2 * (c : ℝ)^2 * D^(ν+1) / a^3 := by
          have hden : a ≤ (c : ℝ) + d j := hj'.1.trans (le_add_of_nonneg_left c.coe_nonneg)
          gcongr
          linarith [hj'.2]
        _ = _ := by ring
    · exact (le_of_not_gt h).trans (by positivity)

/-- Eventual two-sided comparison with the actual maximal rank over the class.
The constants are uniform over the dimension, the classes, and the noise sequences.
No condition on the ambient aspect ratio is needed for this deterministic comparison. -/
theorem growingRank_classMatchingRate {a D ν R : ℝ} (σsq : ℝ≥0)
    (ha : 0 < a) (haD : a ≤ D) (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ}
      (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) (c : ℕ → ℝ≥0) (K : ℕ → ℕ),
      Tendsto (fun n : ℕ => (K n : ℝ)/n) atTop (𝓝 0) →
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (spectra n).Nonempty) →
      (∀ᶠ n in atTop, ∀ d ∈ spectra n,
        (∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) ∧ (∃ i, 0 < d i) ∧
        (Finset.univ.filter fun i => 0 < d i).card ≤ K n) →
      ∀ᶠ n in atTop,
        let rate := ENNReal.ofReal ((classEigenvalueCount (spectra n) a : ℝ)/n + (c n : ℝ)^2)
        ENNReal.ofReal m * rate ≤ classMatchingRate n (spectra n) (c n) σsq ν R ∧
          classMatchingRate n (spectra n) (c n) σsq ν R ≤ ENNReal.ofReal M * rate := by
  have hD := ha.trans_le haD
  let l := R^2 * a^(ν+1) / (D+1)^3
  let u := R^2 * D^(ν+1) / a^3
  have hl : 0 < l := by dsimp [l]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hσ' : 0 < (σsq : ℝ) := hσ
  let m := min (σsq : ℝ) l
  let M := max (σsq : ℝ) u
  have hm : 0 < m := lt_min hσ' hl
  have hM : 0 < M := lt_max_of_lt_right hu
  refine ⟨m, M, hm, hM, ?_⟩
  intro dim spectra c K hrank hc hne hspec
  have hbudget := (hrank.const_mul (σsq : ℝ)).eventually_lt_const
    (show (σsq : ℝ)*0 < R^2*a^(ν+1)/(a+1) by rw [mul_zero]; positivity)
  filter_upwards [hne, hspec, hc.eventually_lt_const zero_lt_one, hbudget] with n hne hd hc hbudget
  intro rate
  have hstruct (d) (h : d ∈ spectra n) :=
    finiteRank_singletonStructuredRate (n := n) (ν := ν) (R := R) (c n) σsq ha (hd d h).1
      (calc
        (σsq : ℝ) * eigenvalueCountAt d a / n ≤ (σsq : ℝ) * K n / n := by
          have hcard := (finiteRank_count_at_gap ha (hd d h).1).le.trans (hd d h).2.2
          gcongr
        _ ≤ R^2*a^(ν+1)/(a+1) := (by simpa only [mul_div_assoc, mul_zero] using hbudget.le)
        _ ≤ R^2*a^(ν+1)/(a+c n) := by gcongr)
  have hpert (d) (h : d ∈ spectra n) := finiteRank_perturbation_bounds (R := R) (c n) ha hν
    (hd d h).1 (hd d h).2.1 hc.le
  have hgreat := finiteRank_classCount_isGreatest ha hne (fun d h => (hd d h).1)
  constructor
  · obtain ⟨d, h, hmax⟩ := hgreat.1
    have heq := (finiteRank_count_at_gap ha (hd d h).1).trans hmax
    refine le_trans ?_ (le_iSup_of_le d (le_iSup_of_le h le_rfl))
    change ENNReal.ofReal m * ENNReal.ofReal _ ≤ ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul hm.le, hstruct d h, heq, mul_add]
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add
    · rw [← mul_div_assoc]
      gcongr
      exact min_le_left ..
    · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans (hpert d h).1
  · apply iSup_le fun d => iSup_le fun h => ?_
    change ENNReal.ofReal _ ≤ ENNReal.ofReal M * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul hM.le, hstruct d h, mul_add, ← mul_div_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply add_le_add
    · have hcount := eigenvalueCountAt_le_class h a
      gcongr
      exact le_max_left ..
    · exact (hpert d h).2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))

/-- The uniformly bounded rank specialization. -/
theorem finiteRank_classMatchingRate {a D ν R : ℝ} (σsq : ℝ≥0) (K : ℕ)
    (ha : 0 < a) (haD : a ≤ D) (hν : 1 ≤ ν) (hR : 0 < R) (hσ : 0 < σsq) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ {dim : ℕ → ℕ}
      (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) (c : ℕ → ℝ≥0),
      Tendsto (fun n => (c n : ℝ)) atTop (𝓝 0) →
      (∀ᶠ n in atTop, (spectra n).Nonempty) →
      (∀ᶠ n in atTop, ∀ d ∈ spectra n,
        (∀ i, d i = 0 ∨ a ≤ d i ∧ d i ≤ D) ∧ (∃ i, 0 < d i) ∧
        (Finset.univ.filter fun i => 0 < d i).card ≤ K) →
      ∀ᶠ n in atTop,
        let rate := ENNReal.ofReal ((classEigenvalueCount (spectra n) a : ℝ)/n + (c n : ℝ)^2)
        ENNReal.ofReal m * rate ≤ classMatchingRate n (spectra n) (c n) σsq ν R ∧
          classMatchingRate n (spectra n) (c n) σsq ν R ≤ ENNReal.ofReal M * rate := by
  obtain ⟨m,M,hm,hM,h⟩ := growingRank_classMatchingRate σsq ha haD hν hR hσ
  exact ⟨m,M,hm,hM,fun S c => h S c (fun _ => K) (tendsto_const_div_atTop_nhds_zero_nat _)⟩

end Papers.arxiv_2612_42617
