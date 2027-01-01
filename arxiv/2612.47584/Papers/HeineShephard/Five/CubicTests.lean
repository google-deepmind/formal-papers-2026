/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.HeineShephard.Five.PlanarProjection
public import Papers.HeineShephard.Five.Stability
public import Papers.HeineShephard.Four.LocalObstruction

/-!
# Uniform comparison for the cubic tests of §5.6

The estimate is stated for any level between the two outer sets.
In particular both endpoints have the same constants and threshold.
Nonemptiness and boundedness are included before taking suprema.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open Filter VolumePolynomials VolumePolynomials.SectionFour
open scoped Topology

/-- Admissible increases under the test `U`, with both Lorentzian inequalities. -/
def testedIncrements (U : Set (Coefficients 3 3)) (ε : ℝ) : Set ℝ :=
  {w | 0 ≤ w ∧ ∃ b, 1 - ε ≤ b ∧ b ≤ 1 ∧ 2 + w + b ≤ 3 ∧ cubicPoint (2 + w) b ∈ U}

/-- The supremum `M_s(2,ε)` for a level such as `level 3 3 hs` or `matrixLevel 3 3 s`. -/
def testedM (U : Set (Coefficients 3 3)) (ε : ℝ) : ℝ := sSup (testedIncrements U ε)

variable {s : ℕ} {U : Set (Coefficients 3 3)} {ε u b e : ℝ}

theorem tested_bounded (U : Set (Coefficients 3 3)) (ε : ℝ) :
    BddAbove (testedIncrements U ε) := by
  refine ⟨ε, ?_⟩
  rintro w ⟨_, b, hb, _, hs, _⟩
  linarith

theorem normalized_cubic (hu : 2 ≤ u) (hb : 1 / 2 ≤ b)
    (h : family 2 u b ∈ VolumeLocus 3 3) : cubicPoint u b ∈ Normalized 3 3 := by
  have hm : 0 < ∑ α, family 2 u b α := by rw [cubic_mass]; linarith
  refine ⟨smul_mem_volumeLocus (by decide) h (inv_pos.mpr hm).le, ?_⟩
  simp only [cubicPoint, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hm.ne']

theorem eventually_subset : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (s : ℕ) (hs : 0 < s),
    ∀ U : Set (Coefficients 3 3), level 3 3 hs ⊆ U →
      increments 0 2 ε ⊆ testedIncrements U ε := by
  obtain ⟨_, ht⟩ := upper_triangle 0 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [ht, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 2))] with ε h hε
  intro s hs U hsU
  rintro w ⟨hw, b, hb, hv⟩
  have he := (h w b hw hb hv).1
  rw [lifted_zero] at hv
  refine ⟨hw, b, hb, by linarith, by linarith, hsU
    (normalized_subset_level (by decide) hs (normalized_cubic (by linarith) ?_ hv))⟩
  change ε < 1 / 2 at hε
  linarith

private theorem tested_upper {b' : ℝ}
    (hne : (increments 0 2 (ε + e)).Nonempty) (hbd : BddAbove (increments 0 2 (ε + e)))
    {w : ℝ} (h : family 2 u b' ∈ VolumeLocus 3 3)
    (hu : 2 + w - e ≤ u) (hb' : 1 - ε - e ≤ b') :
    w ≤ M 2 (ε + e) + e := by
  rcases le_total 2 u with hle | hle
  · have hmem : (u - 2) ∈ increments 0 2 (ε + e) := by
      refine ⟨by linarith, b', by linarith, ?_⟩
      rwa [lifted_zero, add_sub_cancel]
    have hsup : u - 2 ≤ M 2 (ε + e) := le_csSup hbd hmem
    linarith
  · obtain ⟨v, hv⟩ := hne
    have hsup : v ≤ M 2 (ε + e) := le_csSup hbd hv
    linarith [hv.1]

/-- Every approximate cubic satisfying the two extra inequalities can be repaired,
uniformly for `0 ≤ ε ≤ 1/2`. -/
theorem repair_level : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ {ε : ℝ}, ε ≤ 1 / 2 →
    ∀ w ∈ testedIncrements (matrixLevel 3 3 s) ε, ∃ u' b',
      family 2 u' b' ∈ VolumeLocus 3 3 ∧ 2 + w - C / s ≤ u' ∧ 1 - ε - C / s ≤ b' := by
  obtain ⟨C, hc, N, h⟩ := planar_approximation
  refine ⟨58032 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, (tendsto_const_div_atTop_nhds_zero_nat C).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000))] with s hN hsmall
  rintro ε he w ⟨hw, b, hb, hb', hsum, hm⟩
  have hu : 2 ≤ 2 + w := by linarith
  have hlo : 1 / 2 ≤ b := by linarith
  have hv := h hN hu hlo hb' hsum hm
  obtain ⟨u', b', hr, hx, hy⟩ := planar_stability hu hlo hb' hsum (by positivity) hsmall.le hv
  rw [mul_div_assoc]
  exact ⟨u', b', hr, by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hy).1]⟩

/-- The two-sided estimate in §5.6. The thresholds are uniform in both variables. -/
theorem cubic_comparison :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∃ N : ℕ, ∀ {s : ℕ}, N ≤ s → ∀ hs : 0 < s,
      ∀ {ε : ℝ}, 0 < ε → ε < δ → ∀ U : Set (Coefficients 3 3),
        level 3 3 hs ⊆ U → U ⊆ matrixLevel 3 3 s →
        (testedIncrements U ε).Nonempty ∧ BddAbove (testedIncrements U ε) ∧
        M 2 ε ≤ testedM U ε ∧ testedM U ε ≤ M 2 (ε + C / s) + C / s := by
  obtain ⟨C, hc, hr⟩ := repair_level
  obtain ⟨_, _, d, _, _, hd, hv⟩ := logarithmic_bounds (by norm_num : (1 : ℝ) < 2)
  obtain ⟨r, hr', hx⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp eventually_subset
  have he := (tendsto_const_div_atTop_nhds_zero_nat C).eventually
    (gt_mem_nhds (by linarith : 0 < d / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.and he)
  refine ⟨C, min (min r (1/2)) (d/2), hc, by positivity, N, ?_⟩
  intro s hNs hs ε hε hsmall U hU hU'
  obtain ⟨⟨he₁, he₂⟩, he₃⟩ := by simpa only [lt_min_iff] using hsmall
  have hsub := hx ⟨hε, he₁⟩ s hs U hU
  obtain ⟨h₁, h₂⟩ := hN s hNs
  have h₃ : ε + C / s < d := by linarith
  obtain ⟨hn, _, _, _⟩ := hv ε hε (by linarith) 0
  obtain ⟨hn', hb', _, _⟩ := hv (ε + C / s) (by positivity) h₃ 0
  have hne := hn.mono hsub
  refine ⟨hne, tested_bounded _ _, csSup_le_csSup (tested_bounded _ _) hn hsub,
    csSup_le hne ?_⟩
  rintro w ⟨hw, b, hb, hb₁, hs', hmem⟩
  obtain ⟨_, _, hreal, hu, hb''⟩ := h₁ he₂.le w ⟨hw, b, hb, hb₁, hs', hU' hmem⟩
  exact tested_upper hn' hb' hreal hu hb''

end Comparison

end

end

end Papers.HeineShephard
