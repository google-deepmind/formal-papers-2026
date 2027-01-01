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

public import Papers.HeineShephard.Four.LiftedSup
public import Papers.HeineShephard.Four.UpperSlice
public import Papers.HeineShephard.Four.LowerSlice

/-!
# Theorem 4.1

The feasible sets are nonempty and bounded above in the stated range.
We also compare their suprema after multiplying by powers of x with the
correction of Lemma 4.3.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials.SectionFour

noncomputable section

open Set Filter PlanarInteraction
open scoped Topology Pointwise

/-- Equation (4.2) with the cubic replaced by the lifted form as in the
proof of Theorem 1. The equality follows from the two geometric comparisons. -/
theorem lifted_supremum (k : ℕ) {R ε : ℝ} (hR : 1 < R) (hε : ε < 1) :
    sSup (increments k R ε) = M R ε := by
  let s := R⁻¹
  have hs : 0 < s := inv_pos.mpr (zero_lt_one.trans hR)
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hR
  have hi : s⁻¹ = R := inv_inv R
  rw [← hi, M]
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro w ⟨hw, b, hb, hv⟩
    obtain ⟨v, hle, hv'⟩ := cubic_above_lift hs hs1 ((sub_pos.mpr hε).trans_le hb) hw hv
    exact ⟨v, ⟨hw.trans hle, b, hb, hv'⟩, hle⟩
  · exact fun w hw => ⟨w, cubic_subset_lift k hs hε hw, le_rfl⟩

/-- On the reciprocal slice the lower bound is attained as an inequality
by one explicit feasible pair. -/
theorem feasible_increase {s ε : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 2) :
    ∃ w ∈ increments 0 s⁻¹ ε, (3 / 50) * gainFactor s * ε ^ 2 * Real.log (1 / ε) ≤ w := by
  obtain ⟨w, b, hv, hw, hb, hc⟩ := lower_increment hs hs1 hε hsmall
  have hbp : 0 < b := by linarith
  refine ⟨w, ⟨hw, b, hb, (normalized_iff 0 hs hbp w).mpr ?_⟩, hv⟩
  rwa [HigherLift.coefficients_zero]

/-- Every lifted feasible pair satisfies `u + b ≤ R + 1` and the logarithmic bound. -/
theorem feasible_upper {k : ℕ} {s ε w b : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hε : 0 < ε) (hsmall : lossFactor s * ε ≤ 1 / 64)
    (hexp : lossFactor s * ε ≤ Real.exp (-1))
    (hw : 0 ≤ w) (hb : 1 - ε ≤ b)
    (hv : lifted k s⁻¹ (s⁻¹ + w) b ∈ VolumeLocus 3 (3 + k)) :
    w + b ≤ 1 ∧ w ≤ (17408 * (lossFactor s) ^ 2) * ε ^ 2 * Real.log (1 / ε) := by
  have he := le_mul_of_one_le_left hε.le (one_le_lossFactor hs)
  obtain ⟨D⟩ := normalized_data hs hs1 (by linarith : 0 < b) hw hv
  exact upper_increment hs hs1 hε hsmall hexp hw hb D

/-- Theorem 4.1, with nonemptiness and boundedness made explicit.
The same two constants and threshold work for every lift. -/
theorem logarithmic_bounds {R : ℝ} (hR : 1 < R) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ → ∀ k : ℕ,
        (increments k R ε).Nonempty ∧ BddAbove (increments k R ε) ∧
        c * ε ^ 2 * Real.log (1 / ε) ≤ sSup (increments k R ε) ∧
        sSup (increments k R ε) ≤ C * ε ^ 2 * Real.log (1 / ε) := by
  let s := R⁻¹
  have hs : 0 < s := inv_pos.mpr (zero_lt_one.trans hR)
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hR
  have hi : s⁻¹ = R := inv_inv R
  have hp := gainFactor_pos hs hs1
  have hL := zero_lt_one.trans_le (one_le_lossFactor hs)
  refine ⟨3 / 50 * gainFactor s, 17408 * lossFactor s ^ 2,
    min (1 / 64) (Real.exp (-1)) / lossFactor s, by positivity, by positivity,
    by positivity, ?_⟩
  intro ε hε hδ k
  have ht := (lt_div_iff₀ hL).mp hδ
  rw [mul_comm] at ht
  obtain ⟨hsmall, hexp⟩ := lt_min_iff.mp ht
  have he := le_mul_of_one_le_left hε.le (one_le_lossFactor hs)
  obtain ⟨w, hw, hlow⟩ := feasible_increase hs hs1 hε (by linarith)
  have hlift := cubic_subset_lift k hs (by linarith : ε < 1) hw
  have hbound : 17408 * lossFactor s ^ 2 * ε ^ 2 * Real.log (1 / ε) ∈
      upperBounds (increments k s⁻¹ ε) := by
    rintro v ⟨hv, b, hb, hm⟩
    exact (feasible_upper hs hs1 hε hsmall.le hexp.le hv hb hm).2
  rw [← hi]
  have hb : BddAbove (increments k s⁻¹ ε) := ⟨_, hbound⟩
  have hn : (increments k s⁻¹ ε).Nonempty := ⟨w, hlift⟩
  exact ⟨hn, hb, hlow.trans (le_csSup hb hlift), csSup_le hn fun _ hx => hbound hx⟩

/-- Theorem 4.1 as stated for the original cubics in three variables. -/
theorem theorem_4_1 {R : ℝ} (hR : 1 < R) :
    ∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        c * ε ^ 2 * Real.log (1 / ε) ≤ M R ε ∧
        M R ε ≤ C * ε ^ 2 * Real.log (1 / ε) := by
  obtain ⟨c, C, δ, hc, hC, hδ, h⟩ := logarithmic_bounds hR
  exact ⟨c, C, δ, hc, hC, hδ, fun ε he ht => (h ε he ht 0).2.2⟩

end

end Papers.HeineShephard.VolumePolynomials.SectionFour
