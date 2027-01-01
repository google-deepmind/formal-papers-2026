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

public import Papers.HeineShephard.Five.CubicTests
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Logarithmic order detected by both finite tests

If the inverse grid scale is at most `ε² log(1/ε)`, the perturbation
of the argument in §5.6 is at most `ε` for sufficiently small `ε`.
The conclusion is uniform over all sufficiently fine grids.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace Comparison

open Filter VolumePolynomials VolumePolynomials.SectionFour
open scoped Topology

private theorem log_small (C : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * (ε * Real.log (1 / ε)) ≤ 1 := by
  have ht : Tendsto (fun ε : ℝ => C * (ε * Real.log (1 / ε))) (𝓝[>] 0) (𝓝 0) := by
    simpa [one_div, Real.log_inv] using
      (((Real.continuous_mul_log.tendsto 0).neg.const_mul C).mono_left nhdsWithin_le_nhds)
  exact ht.eventually (ge_mem_nhds zero_lt_one)

private theorem compare_log {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2 * x)
    (hx' : x < 1) :
    y ^ 2 * Real.log (1 / y) ≤ 4 * (x ^ 2 * Real.log (1 / x)) := by
  have hp := Real.log_pos ((one_lt_div hx).mpr hx')
  have hy' := hx.trans_le hxy
  have h := Real.log_le_log (by positivity) (one_div_le_one_div_of_le hx hxy)
  calc
    _ ≤ y^2 * Real.log (1 / x) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ (2 * x)^2 * Real.log (1 / x) := by gcongr
    _ = _ := by ring

/-- Last assertion of §5.6, for either of the two systems of tests. -/
theorem cubic_test_order :
    ∃ c D δ : ℝ, 0 < c ∧ 0 < D ∧ 0 < δ ∧ ∃ N : ℕ,
      ∀ {s : ℕ}, N ≤ s → ∀ hs : 0 < s, ∀ {ε : ℝ}, 0 < ε → ε < δ →
        1 / (s : ℝ) ≤ ε ^ 2 * Real.log (1 / ε) →
        ∀ U : Set (Coefficients 3 3), (U = level 3 3 hs ∨ U = matrixLevel 3 3 s) →
          c * ε ^ 2 * Real.log (1 / ε) ≤ testedM U ε ∧
          testedM U ε ≤ D * ε ^ 2 * Real.log (1 / ε) := by
  obtain ⟨C, d, hc, hd, N, hm⟩ := cubic_comparison
  obtain ⟨c, L, r, hc', hl, hr, h⟩ := theorem_4_1 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨a, ha, ha'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (log_small C)
  refine ⟨c, 4 * L + C, min (min a d) (min (r/2) 1), hc', by positivity,
    by positivity, N, ?_⟩
  intro s hn hs ε he hsmall hgrid U hu
  simp only [lt_min_iff] at hsmall
  obtain ⟨⟨he₁, he₂⟩, he₃, he₄⟩ := hsmall
  have hsub := level_subset_matrixLevel (by decide : 0 < 3) (by decide : 0 < 3) hs
  have hi : level 3 3 hs ⊆ U ∧ U ⊆ matrixLevel 3 3 s := by
    rcases hu with rfl | rfl
    · exact ⟨Subset.rfl, hsub⟩
    · exact ⟨hsub, Subset.rfl⟩
  obtain ⟨_, _, h₁, h₂⟩ := hm hn hs he he₂ U hi.1 hi.2
  have hx : C / s ≤ C * (ε^2 * Real.log (1 / ε)) := by
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hgrid hc.le
  have hy : ε + C / s ≤ 2 * ε := by
    linarith [mul_le_mul_of_nonneg_left (ha' ⟨he, he₁⟩) he.le]
  have hz : ε ≤ ε + C / s := le_add_of_nonneg_right (by positivity)
  have hlo := (h ε he (by linarith)).1
  have hhi := (h (ε + C / s) (he.trans_le hz) (by linarith)).2
  have hlog := mul_le_mul_of_nonneg_left (compare_log he hz hy he₄) hl.le
  exact ⟨hlo.trans h₁, by linarith⟩

end Comparison

end

end

end Papers.HeineShephard
