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

public import Papers.arxiv_2612_42617.EffectiveDimension

/-! # Latent complexity and the clean crossover (Lemma E.1) -/

@[expose] public section

open Matrix Filter
open scoped Topology

namespace Papers.arxiv_2612_42617

variable {p n : ℕ} {S : Set (Fin p → ℝ)} {R ν σ D t : ℝ}

/-- Uniform convergence of normalized traces, written without a real supremum. -/
def HasVanishingTrace {dim : ℕ → ℕ} (spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∑ i, d i) / (n : ℝ) ≤ ε

theorem trace_spectral_sandwich (d : Fin p → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (ht : 0 ≤ t) :
    t * eigenvalueCountAt d t ≤ ∑ i, d i ∧
      ∑ i, d i ≤ p * t + D * eigenvalueCountAt d t := by
  have ha (x : ℝ) :
      ∑ i, (if t ≤ d i then x else 0) = x * eigenvalueCountAt d t := by
    simp [← Finset.sum_filter, eigenvalueCountAt, mul_comm]
  constructor
  · rw [← ha]
    apply Finset.sum_le_sum
    intro i _
    split
    · assumption
    · exact (hd i).1
  · rw [← ha]
    calc
      _ ≤ ∑ i, (t + if t ≤ d i then D else 0) := by
        apply Finset.sum_le_sum
        intro i _
        split
        · exact (hd i).2.trans (le_add_of_nonneg_left ht)
        · simp_all only [add_zero]; linarith
      _ = _ := by simp [Finset.sum_add_distrib]

private theorem count_witness (hne : S.Nonempty) (t : ℝ) :
    ∃ d ∈ S, eigenvalueCountAt d t = classEigenvalueCount S t := by
  apply Nat.sSup_mem (hne.image (fun d => eigenvalueCountAt d t))
  refine ⟨p, ?_⟩
  rintro _ ⟨a, _, rfl⟩
  simpa [eigenvalueCountAt] using
    (Finset.card_le_card (Finset.filter_subset (fun i => t ≤ a i) Finset.univ))

private theorem count_one_lower (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σ) (hn : 0 < n)
    (hd : ∀ d ∈ S, ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (ht : 0 < t) (hcount : ∃ d ∈ S, 0 < eigenvalueCountAt d t) :
    min t ((σ / R^2 / n)^ν⁻¹) ≤ cleanCrossoverScale n S R ν σ := by
  obtain ⟨d, hdS, hc⟩ := hcount
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hx : 0 < σ / R^2 / n := by positivity
  let q := min t ((σ / R^2 / n)^ν⁻¹)
  have hq : 0 < q := lt_min ht (Real.rpow_pos_of_pos hx _)
  have h1 : (1 : ℝ) ≤ classEigenvalueCount S q := by
    exact_mod_cast (show 1 ≤ classEigenvalueCount S q from
      hc.trans_le ((eigenvalueCountAt_antitone d (min_le_left _ _)).trans
        (eigenvalueCountAt_le_class hdS q)))
  apply le_csSup
  · refine ⟨D, ?_⟩
    rintro s ⟨hs, hle⟩
    obtain ⟨a, ha, heq⟩ := count_witness ⟨d, hdS⟩ s
    have hpos : 0 < eigenvalueCountAt a s := by
      by_contra! hz
      rw [← heq, Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero, zero_div] at hle
      exact (not_lt.mpr hle) (by positivity)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact (Finset.mem_filter.mp hi).2.trans (hd a ha i).2
  · refine ⟨hq, ?_⟩
    calc
      R^2 * q^ν ≤ R^2 * ((σ / R^2 / n)^ν⁻¹)^ν :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le (min_le_right _ _) hν.le) (sq_nonneg _)
      _ = σ * 1 / n := by rw [Real.rpow_inv_rpow hx.le hν.ne']; field_simp
      _ ≤ σ * classEigenvalueCount S q / n := by gcongr

theorem cleanCrossoverScale_positive (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σ) (hn : 0 < n)
    (hd : ∀ d ∈ S, ∀ i, 0 ≤ d i ∧ d i ≤ D) (hne : ∃ d ∈ S, ∃ i, 0 < d i) :
    0 < cleanCrossoverScale n S R ν σ := by
  obtain ⟨d, hdS, i, hi⟩ := hne
  apply lt_of_lt_of_le _ (count_one_lower hR hν hσ hn hd hi
    ⟨d, hdS, Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩⟩)
  exact lt_min hi (Real.rpow_pos_of_pos (by positivity) _)

variable {dim : ℕ → ℕ} {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)}

/-- The lower envelope in Lemma E.1 uses no trace assumption. -/
theorem cleanCrossoverScale_floor {E t₁ : ℝ} (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σ)
    (ht₁ : 0 < t₁) (hd : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (hne : ∀ᶠ n in atTop, ∃ d ∈ spectra n, ∃ i, 0 < d i)
    (heff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁) :
    ∀ᶠ n in atTop, (σ/R^2 / n)^ν⁻¹ ≤ cleanCrossoverScale n (spectra n) R ν σ := by
  have hz : Tendsto (fun n : ℕ => σ/R^2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hd,hne,heff,eventually_gt_atTop (0 : ℕ),
    (hz.rpow_const_nhds_zero (inv_pos.mpr hν)).eventually (gt_mem_nhds ht₁)]
    with n hd' hnz he hn hq
  obtain ⟨d, hmem, i, hi⟩ := hnz
  have hnd : ∀ j, 0 ≤ d j := fun j => (hd' d hmem j).1
  have hb := he d hmem t₁ ht₁ le_rfl
  rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hnd) ht₁,
    trace_whitenedPopulation_diagonal d hnd ht₁] at hb
  have hc : 0 < eigenvalueCountAt d t₁ := by
    by_contra! hz'
    rw [Nat.eq_zero_of_le_zero hz', Nat.cast_zero, mul_zero] at hb
    exact (not_lt.mpr hb) (Finset.sum_pos' (fun j _ =>
      div_nonneg (hnd j) (add_nonneg (hnd j) ht₁.le))
      ⟨i, Finset.mem_univ _, div_pos hi (add_pos hi ht₁)⟩)
  have hl := count_one_lower hR hν hσ hn hd' ht₁ ⟨d, hmem, hc⟩
  rwa [min_eq_right (le_of_lt hq)] at hl

theorem vanishingTrace_iff_cleanCrossoverScale_tendsto {φ : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σ)
    (hd : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (hne : ∀ᶠ n in atTop, ∃ d ∈ spectra n, ∃ i, 0 < d i)
    (haspect : ∀ᶠ n in atTop, (dim n : ℝ) / n ≤ φ) :
    HasVanishingTrace spectra ↔
      Tendsto (fun n => cleanCrossoverScale n (spectra n) R ν σ) atTop (𝓝 0) := by
  let t := fun n => cleanCrossoverScale n (spectra n) R ν σ
  have ht : ∀ᶠ n in atTop, 0 < t n := by
    filter_upwards [hd,hne,eventually_gt_atTop (0 : ℕ)] with n hd' hnz hn
    exact cleanCrossoverScale_positive hR hν hσ hn hd' hnz
  constructor
  · intro htr
    refine tendsto_order.2 ⟨fun _ ha => ht.mono fun _ h => ha.trans h, ?_⟩
    intro ε hε
    let a := ε/2
    have ha : 0 < a := half_pos hε
    have hδ : 0 < a * (R^2 * a^ν) / σ := by positivity
    filter_upwards [hd,hne,htr _ (half_pos hδ)] with n hd' hnz htr'
    apply lt_of_le_of_lt _ (half_lt_self hε)
    refine Real.sSup_le ?_ ha.le
    rintro s ⟨hs,hb⟩
    by_contra! hlt
    obtain ⟨d, hmem, heq⟩ := count_witness (S := spectra n) (by
      obtain ⟨e,he,_⟩ := hnz
      exact ⟨e,he⟩) s
    have hcmp : a * (R^2 * a^ν) / σ ≤ (∑ i, d i) / (n : ℝ) := by
      calc
        _ ≤ a * (σ * classEigenvalueCount (spectra n) s / n) / σ := by
          have hlt' : a ≤ s := hlt.le
          gcongr
          exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hlt' hν.le)
            (sq_nonneg R)) hb
        _ = a * eigenvalueCountAt d s / (n : ℝ) := by rw [heq]; field_simp
        _ ≤ s * eigenvalueCountAt d s / (n : ℝ) := by gcongr
        _ ≤ _ := div_le_div_of_nonneg_right (trace_spectral_sandwich d (hd' d hmem) hs.le).1
          (Nat.cast_nonneg n)
    exact (not_le.mpr (half_lt_self hδ)) (hcmp.trans (htr' d hmem))
  · intro hlim ε hε
    have hc := cleanCrossover_countRatio_tendsto_zero (spectra := spectra)
      (R := R) (Eventually.of_forall (fun _ => rfl)) ht hlim hν hσ
    have hz : Tendsto (fun n => φ * (2*t n) +
        D * ((classEigenvalueCount (spectra n) (2*t n) : ℝ)/n)) atTop (𝓝 0) := by
      simpa using (((hlim.const_mul 2).const_mul φ).add (hc.const_mul D))
    filter_upwards [hd,hne,ht,haspect,hz.eventually (gt_mem_nhds hε)]
      with n hd' hnz ht' hp hε' d hmem
    obtain ⟨e,he,i,hi⟩ := hnz
    have hD := (hi.trans_le (hd' e he i).2).le
    calc
      _ ≤ ((dim n : ℝ)*(2*t n)+ D * eigenvalueCountAt d (2*t n)) / n :=
        div_le_div_of_nonneg_right (trace_spectral_sandwich d (hd' d hmem) (by positivity)).2
          (Nat.cast_nonneg _)
      _ = (dim n : ℝ)/n * (2*t n) + D * ((eigenvalueCountAt d (2*t n) : ℝ)/n) := by ring
      _ ≤ φ * (2*t n) + D * ((classEigenvalueCount (spectra n) (2*t n) : ℝ)/n) := by
        gcongr
        exact eigenvalueCountAt_le_class hmem _
      _ ≤ ε := le_of_lt hε'

/-- The two manuscript assumptions supply all auxiliary scale hypotheses
used by the risk estimates. -/
theorem crossover_limits_of_vanishingTrace {φ E t₁ : ℝ}
    (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σ) (ht₁ : 0 < t₁)
    (hd : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (hne : ∀ᶠ n in atTop, ∃ d ∈ spectra n, ∃ i, 0 < d i)
    (haspect : ∀ᶠ n in atTop, (dim n : ℝ) / n ≤ φ)
    (heff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁)
    (htr : HasVanishingTrace spectra) :
    let t := fun n => cleanCrossoverScale n (spectra n) R ν σ
    (∀ᶠ n in atTop, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Real.log ((t n)⁻¹)/n) atTop (𝓝 0) := by
  have hlim := (vanishingTrace_iff_cleanCrossoverScale_tendsto hR hν hσ hd hne haspect).mp htr
  have ht : ∀ᶠ n in atTop, 0 < cleanCrossoverScale n (spectra n) R ν σ := by
    filter_upwards [hd,hne,eventually_gt_atTop (0 : ℕ)] with n hd' hnz hn
    exact cleanCrossoverScale_positive hR hν hσ hn hd' hnz
  refine ⟨ht,hlim,?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto (fun n : ℕ => Real.log (σ/R^2) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (g := fun n : ℕ => ν⁻¹ * (Real.log n/n - Real.log (σ/R^2)/n)) ?_ ?_
    (by simpa using (hlog.sub hc).const_mul ν⁻¹)
  · filter_upwards [ht, hlim.eventually (gt_mem_nhds zero_lt_one)] with n hn hlt
    rw [Real.log_inv]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hn.le (le_of_lt hlt))) (Nat.cast_nonneg _)
  · filter_upwards [cleanCrossoverScale_floor hR hν hσ ht₁ hd hne heff,
      eventually_gt_atTop (0 : ℕ)] with n hlow hn
    have hn' : 0 < (n : ℝ) := by positivity
    have hb : 0 < σ/R^2 := by positivity
    have h := Real.log_le_log (Real.rpow_pos_of_pos (div_pos hb hn') _) hlow
    rw [Real.log_rpow (div_pos hb hn'),Real.log_div hb.ne' hn'.ne'] at h
    rw [Real.log_inv]
    exact le_trans (div_le_div_of_nonneg_right (neg_le_neg h) hn'.le) (by apply le_of_eq; ring)

end Papers.arxiv_2612_42617
