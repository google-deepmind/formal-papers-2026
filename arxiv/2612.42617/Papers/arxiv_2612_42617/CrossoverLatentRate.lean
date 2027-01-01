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

public import Papers.arxiv_2612_42617.MeasurementScaleComparison
public import Papers.arxiv_2612_42617.ExpectedVarianceRate
import Mathlib.Topology.Order.Monotone

/-!
# Crossover scale and latent functional (Lemma E.2)

We approach the clean crossover from its defining set for the lower bound
and from above for the upper bound. Neither argument requires the class
count to be continuous or the defining supremum to be attained.
-/

@[expose] public section

open Filter Matrix
open scoped Topology NNReal

namespace Papers.arxiv_2612_42617

variable {n p : ℕ} {S : Set (Fin p → ℝ)} {d : Fin p → ℝ} {R ν t : ℝ}

private theorem source_at_threshold_le_clean {s : ℝ} (hs : 0 < s) (c : ℝ≥0) :
    R^2 * s^(ν+1) / (s+c) ≤ R^2 * s^ν := by
  rw [Real.rpow_add_one hs.ne', div_le_iff₀ (by positivity : 0 < s + (c : ℝ)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right c.val_nonneg) (by positivity)

/-- A finite sample bound valid at every measurement variance. At a fixed
threshold the class count attains its supremum because it is integer valued
and bounded by the dimension. The maximizing spectrum may vary with the threshold. -/
theorem classStructuredRate_crossover_bounds (hne : S.Nonempty)
    (c σsq : ℝ≥0) (hν : 0 ≤ ν) (ht : 0 < t)
    (htdef : t = cleanCrossoverScale n S R ν σsq) :
    R^2 * t^(ν+1) / (t+c) ≤ classStructuredRate n S c σsq ν R ∧
      classStructuredRate n S c σsq ν R ≤ R^2 * t^ν := by
  let T := {s : ℝ | 0 < s ∧ R^2 * s^ν ≤ (σsq : ℝ) * classEigenvalueCount S s / n}
  change t = sSup T at htdef
  have hT : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at htdef
    exact ht.ne' htdef
  have hb : BddAbove T := by
    by_contra h
    rw [csSup_of_not_bddAbove h, Real.sSup_empty] at htdef
    exact ht.ne' htdef
  constructor
  · have : (𝓝[T] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (htdef.symm ▸ csSup_mem_closure hT hb)
    have hid : Tendsto (fun s : ℝ => s) (𝓝[T] t) (𝓝 t) := nhdsWithin_le_nhds
    have hlim : Tendsto (fun s : ℝ => R^2 * s^(ν+1) / (s+c)) (𝓝[T] t)
        (𝓝 (R^2 * t^(ν+1) / (t+c))) :=
      ((hid.rpow_const (Or.inl ht.ne')).const_mul (R^2)).div (hid.add_const (c : ℝ))
        (by positivity)
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨hs, hs'⟩ := hs
    have hcount : BddAbove ((fun a => eigenvalueCountAt a s) '' S) := by
      refine ⟨p, ?_⟩
      rintro _ ⟨a, _, rfl⟩
      exact (Finset.card_filter_le ..).trans_eq (by simp)
    obtain ⟨a, ha, he⟩ := Nat.sSup_mem (hne.image (fun a => eigenvalueCountAt a s)) hcount
    change eigenvalueCountAt a s = classEigenvalueCount S s at he
    refine le_trans ?_ (structuredRateAt_le_classStructuredRate ha c σsq ν R hs)
    apply le_min le_rfl
    change _ ≤ (σsq : ℝ) * eigenvalueCountAt a s / n
    rw [he]
    exact (source_at_threshold_le_clean hs c).trans hs'
  · have hid : Tendsto (fun u : ℝ => u) (𝓝[>] t) (𝓝 t) := nhdsWithin_le_nhds
    apply ge_of_tendsto ((hid.rpow_const (p := ν) (Or.inl ht.ne')).const_mul (R^2))
    filter_upwards [self_mem_nhdsWithin] with u hu
    change t < u at hu
    have hu₀ := ht.trans hu
    have hbudget : (σsq : ℝ) * classEigenvalueCount S u / n < R^2 * u^ν := by
      by_contra! h
      exact hu.not_ge (htdef.symm ▸ le_csSup hb (show u ∈ T from ⟨hu₀, h⟩))
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨a, ha, s, hs, rfl⟩
    rcases le_total s u with hsu | hus
    · exact (min_le_left _ _).trans ((source_at_threshold_le_clean hs c).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hsu hν) (sq_nonneg R)))
    · have hc := (eigenvalueCountAt_antitone a hus).trans (eigenvalueCountAt_le_class ha u)
      apply (min_le_right _ _).trans
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hc) σsq.val_nonneg)
        (Nat.cast_nonneg n)).trans hbudget.le

/-- The clean latent functional is exactly the source budget at the crossover. -/
theorem classStructuredRate_zero_eq_crossover (hne : S.Nonempty)
    (σsq : ℝ≥0) (hν : 0 ≤ ν) (ht : 0 < t)
    (htdef : t = cleanCrossoverScale n S R ν σsq) :
    classStructuredRate n S 0 σsq ν R = R^2 * t^ν := by
  obtain ⟨hl,hu⟩ := classStructuredRate_crossover_bounds hne 0 σsq hν ht htdef
  rw [NNReal.coe_zero, add_zero, Real.rpow_add_one ht.ne', ← mul_assoc,
    mul_div_cancel_right₀ _ ht.ne'] at hl
  exact le_antisymm hu hl

/-- Lemma E.2, first regime. The factor two includes equality at the crossover. -/
theorem classStructuredRate_below_crossover (hne : S.Nonempty)
    (c σsq : ℝ≥0) (hν : 0 ≤ ν) (ht : 0 < t)
    (htdef : t = cleanCrossoverScale n S R ν σsq) (hc : (c : ℝ) ≤ t) :
    R^2 * t^ν / 2 ≤ classStructuredRate n S c σsq ν R ∧
      classStructuredRate n S c σsq ν R ≤ R^2 * t^ν := by
  obtain ⟨hl,hu⟩ := classStructuredRate_crossover_bounds hne c σsq hν ht htdef
  refine ⟨le_trans ?_ hl, hu⟩
  rw [Real.rpow_add_one ht.ne', le_div_iff₀ (by positivity : 0 < t + (c : ℝ))]
  calc
    _ ≤ R^2 * t^ν / 2 * (t+t) := mul_le_mul_of_nonneg_left
      (add_le_add_right hc _) (by positivity)
    _ = _ := by ring

/-- Lemma E.2, second regime. The crossover belongs to the whole class,
while the latent functional on the right uses only the selected spectrum. -/
theorem count_le_individualRate_above_crossover (hd : d ∈ S)
    (c σsq : ℝ≥0) (hσ : 0 < σsq) (ht : 0 < t)
    (htdef : t = cleanCrossoverScale n S R ν σsq) (hc : t < (c : ℝ)) :
    (eigenvalueCountAt d c : ℝ) / n ≤
      (2 / (σsq : ℝ)) * classStructuredRate n {d} c σsq ν R := by
  exact (eigenvalueCount_div_le_structuredRateAt hd c σsq hσ ht htdef hc le_rfl).trans
    (mul_le_mul_of_nonneg_left
      (structuredRateAt_le_classStructuredRate (Set.mem_singleton d) c σsq ν R (ht.trans hc))
      (by positivity))

/-- Effective dimension regularity at the fixed scale forces at least one
active coordinate for each nonzero nonnegative spectrum. -/
theorem positive_count_of_effectiveDimensionBound {E t₁ : ℝ} (ht₁ : 0 < t₁)
    (heff : HasEffectiveDimensionBound S E t₁) (hmem : d ∈ S)
    (hd : ∀ i, 0 ≤ d i) (hpos : ∃ i, 0 < d i) :
    0 < eigenvalueCountAt d t₁ := by
  have hb := heff d hmem t₁ ht₁ le_rfl
  rw [effectiveDimension_eq_trace_whitened (posSemidef_diagonal_iff.mpr hd) ht₁,
    trace_whitenedPopulation_diagonal d hd ht₁] at hb
  obtain ⟨i,hi⟩ := hpos
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hb
  exact (not_lt.mpr hb) (Finset.sum_pos' (fun j _ =>
    div_nonneg (hd j) (add_nonneg (hd j) ht₁.le))
    ⟨i, Finset.mem_univ _, div_pos hi (add_pos hi ht₁)⟩)

/-- A single threshold gives a lower bound uniform over all admissible
spectra and all measurement variances below the same cap. -/
theorem classStructuredRate_fixed_threshold {t₁ cMax : ℝ}
    (hmem : d ∈ S) (ht₁ : 0 < t₁) (hcount : 0 < eigenvalueCountAt d t₁)
    (c σsq : ℝ≥0) (hc : (c : ℝ) ≤ cMax) (n : ℕ) (ν R : ℝ) :
    min (R^2 * t₁^(ν+1) / (t₁+cMax)) ((σsq : ℝ)/n) ≤
      classStructuredRate n S c σsq ν R := by
  apply le_trans _ (structuredRateAt_le_classStructuredRate hmem c σsq ν R ht₁)
  apply min_le_min
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  · have h1 : (1 : ℝ) ≤ eigenvalueCountAt d t₁ := by exact_mod_cast hcount
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right σsq.val_nonneg h1) (Nat.cast_nonneg _)

/-- Lemma E.2 with explicit constants. The sample size threshold works for
every measurement variance in the bounded interval and every class member.
The first two comparisons also hold above the cap. -/
theorem crossover_latent_functional {dim : ℕ → ℕ}
    {spectra : (n : ℕ) → Set (Fin (dim n) → ℝ)} {D φ E t₁ cMax : ℝ} {σsq : ℝ≥0}
    (hR : 0 < R) (hν : 0 < ν) (hσ : 0 < σsq) (hφ : 0 < φ)
    (ht₁ : 0 < t₁) (hcMax : 0 ≤ cMax)
    (hp : ∀ᶠ n in atTop, (dim n : ℝ) / n ≤ φ)
    (hne : ∀ᶠ n in atTop, (spectra n).Nonempty)
    (hd : ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∀ i, 0 ≤ d i ∧ d i ≤ D) ∧ ∃ i, 0 < d i)
    (htr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d ∈ spectra n, (∑ i, d i) / (dim n : ℝ) ≤ ε)
    (heff : ∀ᶠ n in atTop, HasEffectiveDimensionBound (spectra n) E t₁) :
    let t := fun n => cleanCrossoverScale n (spectra n) R ν σsq
    let η := fun n => (classEigenvalueCount (spectra n) (2 * t n) : ℝ) / n
    Tendsto (fun n => t n ^ ν) atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 < t n ∧ η n < (R^2 * (2:ℝ)^ν / σsq) * t n ^ ν ∧
      ∀ c : ℝ≥0,
        ((c : ℝ) ≤ t n →
          R^2 * t n ^ ν / 2 ≤ classStructuredRate n (spectra n) c σsq ν R ∧
          classStructuredRate n (spectra n) c σsq ν R ≤ R^2 * t n ^ ν) ∧
        (t n < (c : ℝ) → ∀ d ∈ spectra n,
          (eigenvalueCountAt d c : ℝ) / n ≤
            (2 / (σsq : ℝ)) * classStructuredRate n {d} c σsq ν R) ∧
        ((c : ℝ) ≤ cMax →
          (σsq : ℝ) / n ≤ classStructuredRate n (spectra n) c σsq ν R ∧
          ∀ d ∈ spectra n, (σsq : ℝ) / n ≤ classStructuredRate n {d} c σsq ν R) := by
  intro t η
  have hs : 0 < (σsq : ℝ) := hσ
  have hbound : ∀ᶠ n in atTop, ∀ d ∈ spectra n, ∀ i, 0 ≤ d i ∧ d i ≤ D :=
    hd.mono fun _ h d hm => (h d hm).1
  have hex : ∀ᶠ n in atTop, ∃ d ∈ spectra n, ∃ i, 0 < d i := by
    filter_upwards [hne,hd] with n h h'
    obtain ⟨d,hm⟩ := h
    exact ⟨d,hm,(h' d hm).2⟩
  have ht : ∀ᶠ n in atTop, 0 < t n := by
    filter_upwards [hbound,hex,eventually_gt_atTop (0:ℕ)] with n hb he hn
    exact cleanCrossoverScale_positive hR hν hs hn hb he
  have hlim : Tendsto t atTop (𝓝 0) :=
    (vanishingTrace_iff_cleanCrossoverScale_tendsto hR hν hs hbound hex hp).mp
      (hasVanishingTrace_of_trace_div_dimension hφ hp htr)
  refine ⟨hlim.rpow_const_nhds_zero hν, cleanCrossover_countRatio_tendsto_zero
    (R := R) (spectra := spectra) (Eventually.of_forall fun _ => rfl) ht hlim hν hs, ?_⟩
  have hdec : Tendsto (fun n : ℕ => (σsq : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb : 0 < R^2 * t₁^(ν+1) / (t₁+cMax) := by positivity
  filter_upwards [hne, hd, ht, heff, hdec.eventually_le_const hb] with n hS hd' ht' he hsmall
  refine ⟨ht', cleanCrossover_countRatio_lt (n := n) (spectra := spectra n) (R := R)
    (ν := ν) rfl ht' hs, ?_⟩
  intro c
  refine ⟨classStructuredRate_below_crossover hS c σsq hν.le ht' rfl,
    fun hc d hm => count_le_individualRate_above_crossover hm c σsq hσ ht' rfl hc, ?_⟩
  intro hc
  have hcount (d) (hm : d ∈ spectra n) := positive_count_of_effectiveDimensionBound ht₁ he hm
    (fun i => ((hd' d hm).1 i).1) (hd' d hm).2
  obtain ⟨a,ha⟩ := hS
  constructor
  · exact (le_min hsmall le_rfl).trans
      (classStructuredRate_fixed_threshold ha ht₁ (hcount a ha) c σsq hc n ν R)
  · intro d hm
    exact (le_min hsmall le_rfl).trans
      (classStructuredRate_fixed_threshold (Set.mem_singleton d) ht₁ (hcount d hm) c σsq hc n ν R)

end Papers.arxiv_2612_42617
