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

public import Papers.HeineShephard.VolumePolynomial.PolygonCornerMeasures

/-!
# Small deficits in the cubic slice

When a unit projection has area near one, the second moment is small.
Apply the logarithmic mass estimate to each of the four positive measures.
A bound for the trace, uniform in the frequency, then controls the fourth moment.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open MeasureTheory Set Matrix Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

theorem entry_mass_bound (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hn : slopeExponentialMoment μ (-1 / 2) ≤ 1) (hp : slopeExponentialMoment μ (1 / 2) ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 64) (hexp : ε ≤ Real.exp (-1))
    (hE : ‖cornerMean μ‖ ^ 2 ≤ 2 * ε) :
    (μ.real univ) ^ 2 ≤ 2176 * ε * Real.log (1 / ε) := by
  have hm : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (|x| / 2))
      ∂μ.toSignedMeasure.totalVariation) ≤ 4 := by
    rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]
    calc
      _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp ((-1 / 2) * x)) +
          ENNReal.ofReal (Real.exp ((1 / 2) * x)) ∂μ := by
        apply lintegral_mono
        intro x
        dsimp only
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
        apply ENNReal.ofReal_mono
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx, show (1 / 2 : ℝ) * x = x / 2 by ring]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
        · rw [abs_of_nonpos hx, show (-1 / 2 : ℝ) * x = -x / 2 by ring]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
      _ = slopeExponentialMoment μ (-1 / 2) + slopeExponentialMoment μ (1 / 2) := by
        exact lintegral_add_left (by fun_prop) _
      _ ≤ 1 + 1 := add_le_add hn hp
      _ ≤ 4 := by norm_num
  have he : cornerSignedEnergy μ.toSignedMeasure = ‖cornerMean μ‖ ^ 2 := by
    rw [cornerSignedEnergy_eq_double_vectorIntegral]
    simp only [VectorMeasure.integral_toSignedMeasure]
    rw [← inner_cornerMean_mean, real_inner_self_eq_norm_sq]
  have h := logarithmic_mass_bound μ.toSignedMeasure hm
  rw [he, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at h
  have hl := log_inverse_ge_one hε hexp
  rcases (sq_nonneg ‖cornerMean μ‖).eq_or_lt with hz | hz
  · rw [h.1 hz.symm, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (by linarith)
  · have hb := h.2 hz (by linarith)
    rw [sq_abs] at hb
    have hc := logarithmic_energy_scale_bound hz hε (by linarith) hsmall hl
    linarith only [hb, hc]

/-- Fourth moment estimate in the small second moment regime of §4. -/
theorem small_fourth_moment (ρ : Matrix (Fin 2) (Fin 2) (Measure ℝ))
    [∀ i j, IsFiniteMeasure (ρ i j)] (hρ : IsAdmissibleSlopeMatrix ρ) {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 64) (hexp : ε ≤ Real.exp (-1))
    (hsecond : slopeSecondMoment ρ ≤ 2 * ε) :
    slopeFourthMoment ρ ≤ 17408 * ε ^ 2 * Real.log (1 / ε) := by
  have hentry (i j : Fin 2) : ‖cornerMean (ρ i j)‖ ^ 2 ≤ 2 * ε := by
    apply le_trans _ hsecond
    rw [slopeSecondMoment_eq_entry_energies]
    exact (Finset.single_le_sum (f := fun k => ‖cornerMean (ρ i k)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k => ∑ l, ‖cornerMean (ρ k l)‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ i))
  have htrace (ξ : ℝ) : matrixSecondTrace (slopeFourierMatrix ρ ξ) ≤
      8704 * ε * Real.log (1 / ε) := by
    rw [matrixSecondTrace_eq_sum]
    calc
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, 2176 * ε * Real.log (1 / ε) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        exact (normSq_slopeFourier_le_mass ρ ξ i j).trans
          (entry_mass_bound _ (admissible_entry_negative_moment hρ i j)
            (admissible_entry_positive_moment hρ i j) hε hsmall hexp (hentry i j))
      _ = _ := by simp only [Fin.sum_univ_two]; ring
  let c := 8704 * ε * Real.log (1 / ε)
  have hc : 0 ≤ c := mul_nonneg (by positivity) (zero_le_one.trans (log_inverse_ge_one hε hexp))
  calc
    _ ≤ ∫ ξ : ℝ, c * matrixSecondTrace (slopeFourierMatrix ρ ξ) ∂cornerSpectralMeasure := by
      refine integral_mono (integrable_slopeFourthTrace ρ hρ)
        ((integrable_slopeSecondTrace ρ).const_mul _) fun ξ => ?_
      dsimp only
      rw [matrixFourthTrace_eq, sq]
      exact (sub_le_self _ (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (htrace ξ) (matrixSecondTrace_nonneg _))
    _ = c * slopeSecondMoment ρ := integral_const_mul _ _
    _ ≤ c * (2 * ε) := mul_le_mul_of_nonneg_left hsecond hc
    _ = _ := by unfold c; ring

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction
