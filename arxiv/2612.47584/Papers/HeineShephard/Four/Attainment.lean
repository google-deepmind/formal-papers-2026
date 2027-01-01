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

public import Papers.HeineShephard.Four.LocalObstruction
public import Papers.HeineShephard.Four.Lorentzian
public import Papers.HeineShephard.Four.Rectangles
public import Papers.HeineShephard.Lorentzian.Closure

/-!
# Attainment in (4.2)

The Lorentzian tests bound the two parameters of each feasible pair.
The same bounds hold after lifting, by passing to a cubic with the same b
and at least as large a gain. Closedness then makes the supremum a maximum.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

variable {R ε : ℝ}

/-- The feasible pairs in every degree lie in the same shrinking triangle. -/
theorem parameter_bounds {k : ℕ} (hR : 1 < R) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b)
    (hv : lifted k R (R + w) b ∈ VolumeLocus 3 (3 + k)) : w + b ≤ 1 := by
  have hs : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans hR)
  have he : (R⁻¹)⁻¹ = R := inv_inv R
  rw [← he] at hv
  obtain ⟨v, hle, h⟩ := cubic_above_lift hs (inv_lt_one_of_one_lt₀ hR) hb hw hv
  rw [he, lifted_zero] at h
  have hc := Lorentzian.volume_subset 3 3 (by decide) h
  change (coefficientPolynomial (family R (R + v) b)).IsLorentzian 3 at hc
  rw [family, coefficientPolynomial_coefficientsOfPolynomial _ (homogeneous _ _ _)] at hc
  have := ((lorentzian_iff hR (by linarith) hb).mp hc).2
  linarith

theorem increments_compact (k : ℕ) (hR : 1 < R) (he : ε < 1) :
    IsCompact (increments k R ε) := by
  let D := (Icc 0 ε ×ˢ Icc (1 - ε) 1) ∩
    (fun p : ℝ × ℝ => lifted k R (R + p.1) p.2) ⁻¹' VolumeLocus 3 (3 + k)
  have hc : IsCompact D :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_volumeLocus _ _ (by omega)).preimage (continuous_lifted k R))
  have hi : increments k R ε = Prod.fst '' D := by
    ext w
    constructor
    · rintro ⟨hw, b, hb, hv⟩
      have := parameter_bounds hR hw ((sub_pos.mpr he).trans_le hb) hv
      exact ⟨(w, b), ⟨⟨⟨hw, by change w ≤ ε; linarith⟩, ⟨hb, by change b ≤ 1; linarith⟩⟩,
        hv⟩, rfl⟩
    · rintro ⟨⟨w, b⟩, ⟨⟨hw, hb⟩, hv⟩, rfl⟩
      exact ⟨hw.1, b, hb.1, hv⟩
  rw [hi]
  exact hc.image continuous_fst

/-- The rectangle example supplies a feasible point even at zero loss.
Every lift has the same largest possible increase as the original cubic. -/
theorem maximum_increase (k : ℕ) (hR : 1 < R) (h₀ : 0 ≤ ε) (h₁ : ε < 1) :
    IsGreatest (increments k R ε) (M R ε) := by
  have hn : (increments k R ε).Nonempty := by
    have h : (0 : ℝ) ∈ increments 0 R ε := by
      refine ⟨le_rfl, 1, sub_le_self _ h₀, ?_⟩
      rw [add_zero R, lifted_zero]
      exact ⟨_, PlanarInteraction.reference_rectangles (by linarith)⟩
    have hs : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans hR)
    have hu := cubic_subset_lift k hs h₁
    rw [inv_inv] at hu
    exact ⟨0, hu h⟩
  rw [← lifted_supremum k hR h₁]
  have hc := increments_compact k hR h₁
  exact ⟨hc.sSup_mem hn, fun _ hw => le_csSup hc.bddAbove hw⟩

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
