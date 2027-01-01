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

public import Papers.HeineShephard.Four.LogFrontier

/-!
# Nonsemialgebraicity at the rectangular example

The upper bound is inherited by every subclass of the full volume locus.
For the lower bound it suffices to realize one sufficiently large increase
for each small loss. This form will apply to the two symmetric subclasses.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open Filter PlanarInteraction
open scoped Topology

variable {k : ℕ} {R c : ℝ} {S : Set (Coefficients 3 (3 + k))}

/-- Local semialgebraicity means agreement with a semialgebraic set on
some neighbourhood, without requiring the given neighbourhood to be tame. -/
def SemialgebraicAt {ι : Type*} (U : Set (ι → ℝ)) (x : ι → ℝ) : Prop :=
  ∃ T : Set (ι → ℝ), TauCeti.IsSemialgebraic T ∧ ∀ᶠ y in 𝓝 x, y ∈ U ↔ y ∈ T

theorem upper_triangle (k : ℕ) (hR : 1 < R) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w b : ℝ,
      0 ≤ w → 1 - ε ≤ b → lifted k R (R + w) b ∈ VolumeLocus 3 (3 + k) →
        w + b ≤ 1 ∧ w ≤ C * ε ^ 2 * Real.log (1 / ε) := by
  let s := R⁻¹
  have hs : 0 < s := inv_pos.mpr (zero_lt_one.trans hR)
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hR
  have hL := zero_lt_one.trans_le (one_le_lossFactor hs)
  let δ := min (1 / 64) (Real.exp (-1)) / lossFactor s
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨17408 * lossFactor s ^ 2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with ε hε he
  intro w b hw hb hv
  have ht := (lt_div_iff₀ hL).mp he
  rw [mul_comm] at ht
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp ht
  apply feasible_upper hs hs1 hε h₁.le h₂.le hw hb
  simpa only [s, inv_inv] using hv

/-- An asymptotically sharp subclass gives the same local obstruction. -/
theorem local_obstruction (hR : 1 < R) (hS : S ⊆ VolumeLocus 3 (3 + k)) (hc : 0 < c)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ w b : ℝ, 0 ≤ w ∧ 1 - ε ≤ b ∧
      lifted k R (R + w) b ∈ S ∧ c * ε ^ 2 * Real.log (1 / ε) ≤ w) :
    ¬ SemialgebraicAt S (lifted k R R 1) := by
  rintro ⟨T, ht, he⟩
  obtain ⟨δ, hδ, heq⟩ := region_local he
  obtain ⟨C, hu⟩ := upper_triangle k hR
  apply logarithmic_obstruction (C := C) hc _ (region_semialgebraic (R := R) ht)
  filter_upwards [h, hu, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with ε hl hupper hε
  have hsect : sectionAt (region k R T) ε = sectionAt (region k R S) ε := by
    ext x
    exact (heq ε hε x).symm
  rw [hsect]
  obtain ⟨w, b, hw, hb, hv, hl⟩ := hl
  have hwb := (hupper w b hw hb (hS hv)).1
  have hm : w ∈ sectionAt (region k R S) ε := by
    change 0 ≤ w ∧ w ≤ ε ∧ ∃ a : ℝ, 1 - ε ≤ a ∧ a ≤ 1 ∧ lifted k R (R + w) a ∈ S
    exact ⟨hw, by linarith, b, hb, by linarith, hv⟩
  have hn : (sectionAt (region k R S) ε).Nonempty := ⟨w, hm⟩
  have hub : C * ε ^ 2 * Real.log (1 / ε) ∈ upperBounds (sectionAt (region k R S) ε) := by
    rintro u ⟨hu, _, a, ha, _, ht'⟩
    exact (hupper u a hu ha (hS ht')).2
  have hbd : BddAbove (sectionAt (region k R S) ε) := ⟨_, hub⟩
  exact ⟨hn, hbd, hl.trans (le_csSup hbd hm), csSup_le hn (fun _ hx => hub hx)⟩

/-- Theorem 1, local form in every degree at least three. In particular
one can take `R = 2` as in the paper. -/
theorem not_semialgebraic_at_lifted (k : ℕ) (hR : 1 < R) :
    ¬ SemialgebraicAt (VolumeLocus 3 (3 + k)) (lifted k R R 1) := by
  let s := R⁻¹
  have hs : 0 < s := inv_pos.mpr (zero_lt_one.trans hR)
  have hs1 : s < 1 := inv_lt_one_of_one_lt₀ hR
  have hc : 0 < 3 / 50 * gainFactor s := mul_pos (by norm_num) (gainFactor_pos hs hs1)
  apply local_obstruction hR (Subset.refl _) hc
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with ε hε hsmall
  have hε' : ε < 1 / 2 := hsmall
  obtain ⟨w, hw, hl⟩ := feasible_increase hs hs1 hε hε'.le
  have hi := cubic_subset_lift k hs (by linarith : ε < 1) hw
  rw [show s⁻¹ = R from inv_inv R] at hi
  obtain ⟨hw₀, b, hb, hv⟩ := hi
  exact ⟨w, b, hw₀, hb, hv, hl⟩

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
