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

public import Papers.HeineShephard.Four.LocalSlice

/-!
# Logarithmic growth at an upper endpoint

Attainment is unnecessary. The supremum of a nonempty bounded vertical
section is a frontier point. This also applies to the nonclosed locus of
zonotope realizations.
-/

namespace Papers.HeineShephard

@[expose] public section

noncomputable section

open Set MeasureTheory Module
open scoped Pointwise

namespace VolumePolynomials.SectionFour

open Filter Polynomial
open scoped Topology Polynomial.Bivariate

/-- Vertical section at abscissa `x`. -/
def sectionAt (U : Set (Fin 2 → ℝ)) (x : ℝ) : Set ℝ :=
  {y | ![x, y] ∈ U}

theorem supremum_frontier {U : Set (Fin 2 → ℝ)} {x : ℝ}
    (hne : (sectionAt U x).Nonempty) (hb : BddAbove (sectionAt U x)) :
    ![x, sSup (sectionAt U x)] ∈ frontier U := by
  let f := fun y : ℝ => ![x, y]
  have hc : Continuous f := by unfold f; fun_prop
  constructor
  · have hpre : sectionAt U x ⊆ f ⁻¹' closure U := fun _ h => subset_closure h
    exact closure_minimal hpre (isClosed_closure.preimage hc) (csSup_mem_closure hne hb)
  · intro hi
    have hpre : sSup (sectionAt U x) ∈ interior (f ⁻¹' U) :=
      preimage_interior_subset_interior_preimage hc hi
    have hu : f ⁻¹' U ⊆ Iic (sSup (sectionAt U x)) := fun _ h => le_csSup hb h
    have hbad := interior_mono hu hpre
    simp only [interior_Iic, mem_Iio, lt_self_iff_false] at hbad

private theorem frontier_relation {U : Set (Fin 2 → ℝ)}
    (hU : TauCeti.IsSemialgebraic U) {f : ℝ → ℝ}
    (hf : ∀ᶠ t : ℝ in atTop, ![t⁻¹, f t] ∈ frontier U) :
    HasPolynomialRelation atTop (fun t : ℝ => t⁻¹) f := by
  obtain ⟨p, hp, hfront⟩ := frontier_polynomial_relation hU
  let q : ℝ[X][Y] := Polynomial.Bivariate.swap (twoVariableEquiv p)
  have hq : q ≠ 0 := by
    intro hqzero
    apply hp
    apply twoVariableEquiv.injective
    apply Polynomial.Bivariate.swap.injective
    simpa only [map_zero] using hqzero
  refine ⟨q, hq, ?_⟩
  filter_upwards [hf] with t ht
  change (Polynomial.Bivariate.swap (twoVariableEquiv p)).evalEval t⁻¹ (f t) = 0
  rw [bivariate_eval_swap, twoVariableEquiv_eval]
  exact hfront _ ht

theorem logarithmic_obstruction {U : Set (Fin 2 → ℝ)} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (sectionAt U ε).Nonempty ∧ BddAbove (sectionAt U ε) ∧
        c * ε ^ 2 * Real.log (1 / ε) ≤ sSup (sectionAt U ε) ∧
        sSup (sectionAt U ε) ≤ C * ε ^ 2 * Real.log (1 / ε)) :
    ¬ TauCeti.IsSemialgebraic U := by
  intro hu
  let f := fun t : ℝ => sSup (sectionAt U t⁻¹)
  have ht := tendsto_inv_atTop_nhdsGT_zero.eventually h
  have hf : HasPolynomialRelation atTop (fun t : ℝ => t⁻¹) f := by
    apply frontier_relation hu
    filter_upwards [ht] with t h₁
    exact supremum_frontier h₁.1 h₁.2.1
  have hne : ∀ᶠ t : ℝ in atTop, t⁻¹ ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ ht' => (inv_pos.mpr ht').ne'
  let g := fun t : ℝ => f t * ((t⁻¹)⁻¹) ^ 2
  have hg : HasPolynomialRelation atTop (fun t : ℝ => t⁻¹) g :=
    hf.mul ((hasPolynomialRelation_inv hne).pow 2)
  have hb : ∀ᶠ t : ℝ in atTop, c * Real.log t ≤ g t ∧ g t ≤ C * Real.log t := by
    filter_upwards [ht, hne] with t ht' ht0
    obtain ⟨_, _, hl, hr⟩ := ht'
    rw [one_div, inv_inv] at hl hr
    have hp : 0 < (t⁻¹) ^ 2 := sq_pos_of_ne_zero ht0
    rw [show g t = f t / (t⁻¹) ^ 2 by simp only [g, div_eq_mul_inv, inv_pow]]
    exact ⟨(le_div_iff₀ hp).mpr (by rw [mul_right_comm]; exact hl),
      (div_le_iff₀ hp).mpr (by rw [mul_right_comm]; exact hr)⟩
  obtain ⟨hlim, hlog⟩ := growth_of_two_sided_log_bounds hc hb
  exact no_polynomialRelation_of_logBound hlim hlog hg

end VolumePolynomials.SectionFour

end

end

end Papers.HeineShephard
