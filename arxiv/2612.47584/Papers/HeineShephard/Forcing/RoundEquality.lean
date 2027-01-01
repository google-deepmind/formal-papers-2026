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

public import Papers.HeineShephard.Forcing.RoundMass
public import Papers.HeineShephard.Forcing.RoundAverage

/-!
# Equality at every rounding phase

Fubini gives equality for almost every phase. Right continuity of the
floor function and dominated convergence then include *all* phases, in
particular those with atoms on a grid boundary.
-/

@[expose] public section

noncomputable section

namespace Papers.HeineShephard.Arithmetic.Forcing

open VolumePolynomials VolumePolynomials.BodySupport Shear PolytopeGeometry
open scoped Pointwise

open MeasureTheory Filter _root_.Set
open scoped ENNReal Topology

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {l : ℝ}

theorem equality_ae (hl : 0 < l) (hμ : Integrable (fun x => x) μ)
    (he : lawCost l μ = 2 * g l) (r : ℝ) :
    ∀ᵐ t ∂unitInterval, roundedValue μ l (r + t) = 2 * g l := by
  let f := fun t => roundedValue μ l (r + t) - 2 * g l
  have hf : 0 ≤ f := by
    intro t
    apply sub_nonneg.mpr
    linarith [(discrete_value hμ l (r + t)).lower hl]
  have hi : Integrable (fun t => roundedValue μ l (r + t)) unitInterval :=
    (jointly_integrable hμ l r).integral_prod_left
  have hz : ∫ t, f t ∂unitInterval = 0 := by
    rw [show f = _ from rfl, integral_sub hi (integrable_const _), global_mean hμ, he]
    simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg hf (hi.sub (integrable_const _))).mp hz]
    with t ht
  exact sub_eq_zero.mp ht

theorem good_sequence {p : ℝ → Prop} (hp : ∀ᵐ x ∂unitInterval, p x) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ (∀ n, 0 < t n) ∧ ∀ n, p (t n) := by
  have h (n : ℕ) : ∃ t, t ∈ Ioc (0 : ℝ) (1 / (n + 1)) ∧ p t := by
    apply Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume)
    · rw [Real.volume_Ioc, sub_zero]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    apply ae_restrict_of_ae_restrict_of_subset _ hp
    exact Ioc_subset_Ioc le_rfl (div_le_self zero_le_one (by simp))
  choose t ht hp' using h
  refine ⟨t, ?_, fun n => (ht n).1, hp'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (ht n).1.le) (fun n => (ht n).2)

theorem stable_floor {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ n, 0 < t n)
    (r x : ℝ) : ∀ᶠ n in atTop, rounded x (r + t n) = rounded x r := by
  have h := ht.eventually (gt_mem_nhds
    (sub_pos.mpr (Int.lt_floor_add_one (x + r))))
  filter_upwards [h] with n hn
  change t n < _ at hn
  unfold rounded
  apply congrArg Int.cast
  exact Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le (x + r), hp n], by linarith⟩

theorem equality_all (hl : 0 < l) (hμ : Integrable (fun x => x) μ)
    (he : lawCost l μ = 2 * g l) (r : ℝ) : IntegerValue l (mass μ r) (g l) := by
  obtain ⟨t, ht, hp, h⟩ := good_sequence (equality_ae hl hμ he r)
  have hc : Tendsto (fun n => roundedValue μ l (r + t n)) atTop (𝓝 (roundedValue μ l r)) := by
    apply tendsto_integral_of_dominated_convergence (majorant l)
      (fun _ => (roundedCost_measurable _ _).aestronglyMeasurable) (majorant_integrable hμ l)
      (fun _ => Eventually.of_forall (roundedCost_bound _ _))
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [stable_floor ht hp r x.1, stable_floor ht hp r x.2] with n h₁ h₂
    exact (by simp only [roundedCost, h₁, h₂])
  have he' : roundedValue μ l r = 2 * g l :=
    tendsto_nhds_unique hc (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (h i).symm))
  simpa only [he', mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using discrete_value hμ l r

end Papers.HeineShephard.Arithmetic.Forcing
