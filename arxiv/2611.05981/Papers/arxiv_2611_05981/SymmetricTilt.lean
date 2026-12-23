module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.SymmetricMarginal
public import Papers.arxiv_2611_05981.PlantedRecRestricted

/-!
# Transforming a reference clause into a pair of tilted jumps
-/

namespace Papers.arxiv_2611_05981.Symmetric

public section

noncomputable section

open Real Filter MeasureTheory SoftField
open scoped Topology ENNReal

open Weak PlantedRec
variable {μ : Measure ℝ} {f : Score} {g : ℝ → ℝ} {r C : ℝ} {ψ : BitProb → ℝ}

theorem Admissible.reference_step (hm : Admissible μ) (hf : Measurable f) (hr : 0 < r)
    (t : ℝ) (hg : Measurable g) (hi : Integrable g (both μ))
    (he : ∀ x y, 0 < x → f (weights x (t + y)) = x * g y) :
    refOp (posterior μ) f (weights r t) = r * ∫ y, g y ∂both μ := by
  rw [both] at hi
  have hp := (intensity_integrable μ hg).mp hi.left_of_add_measure
  have hn : Integrable (fun z ↦ w z * g (-a z)) μ := by
    refine (intensity_integrable μ (hg.comp measurable_neg)).mp ?_
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_neg.aemeasurable).mp
      hi.right_of_add_measure
  rw [refOp, hm.posterior_flip (move_at hf _), both,
    integral_add_measure hi.left_of_add_measure hi.right_of_add_measure, mirror_integral _ hg,
    intensity_integral _ hg, intensity_integral _ (f := fun x ↦ g (-x)) (hg.comp measurable_neg),
    ← integral_add hp hn, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [move, weights_plus, weights_minus]
  rw [sub_eq_add_neg, he _ _ (mul_pos hr (exp_pos _)),
    he _ _ (mul_pos hr (exp_pos _)), w_eq, exp_neg_a]
  ring

/-- A score in field coordinates with the hyperbolic cosine tilt included. -/
@[expose] def lifted (ψ : BitProb → ℝ) (t : ℝ) := cosh t * ψ (marginal t)

theorem lifted_measurable (hψ : Measurable ψ) : Measurable (lifted ψ) :=
  continuous_cosh.measurable.mul (hψ.comp marginal_cont.measurable)

theorem lifted_integrable (μ : Measure ℝ) (hμ : Integrable cosh μ) (hψ : Measurable ψ)
    (hc : ∀ x, |ψ x| ≤ C) : Integrable (lifted ψ) μ := by
  refine (hμ.mul_const C).mono' (lifted_measurable hψ).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  rw [norm_eq_abs, lifted, abs_mul, abs_of_pos (cosh_pos _)]
  exact mul_le_mul_of_nonneg_left (hc _) (cosh_pos _).le

theorem Admissible.opposite (hm : Admissible μ) :
    Integrable (fun x ↦ exp (-x)) (both μ) := by
  apply (integrable_map_measure Character.pos.meas.aestronglyMeasurable
      measurable_neg.aemeasurable).mp
  change Integrable exp (mirror (both μ))
  rw [both_symm]
  exact hm.exponential.1

theorem Admissible.series_moment (hm : Admissible μ) :
    Integrable cosh (series (both μ)) := by
  have := hm.both_finite
  have hp := (Character.pos.exponential hm.exponential.1).1
  have hn := (Character.neg.exponential hm.opposite).1
  simpa only [funext cosh_eq, Pi.add_apply] using (hp.add hn).div_const 2

theorem Admissible.shifted (hm : Admissible μ) (hψ : Measurable ψ)
    (hc : ∀ x, |ψ x| ≤ C) (t : ℝ) (n : ℕ) :
    Integrable (fun z ↦ lifted ψ (t + z)) (power (both μ) n) := by
  have := hm.both_finite
  have hp := (Character.pos.powers hm.exponential.1 n).1
  have hn := (Character.neg.powers hm.opposite n).1
  have hg : Integrable (fun z ↦ cosh (t + z)) (power (both μ) n) := by
    simp only [cosh_eq, neg_add, exp_add]
    exact ((hp.const_mul _).add (hn.const_mul _)).div_const 2
  refine (hg.mul_const C).mono' ((lifted_measurable hψ).comp
    (measurable_const.add measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
  rw [norm_eq_abs, lifted, abs_mul, abs_of_pos (cosh_pos _)]
  exact mul_le_mul_of_nonneg_left (hc _) (cosh_pos _).le

end

end

end Papers.arxiv_2611_05981.Symmetric
