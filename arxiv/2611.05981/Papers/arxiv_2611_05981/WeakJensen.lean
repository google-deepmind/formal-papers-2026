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

public import Papers.arxiv_2611_05981.WeakDiscrete
public import Papers.arxiv_2611_05981.WeakPoisson

/-!
# Preservation of inverse moments and the variance floor
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary

variable {μ : ProbabilityMeasure Observation} {C : ℝ}

theorem prior_cost (h : InteriorBound (firstLaw μ) C) :
    Integrable (fun x ↦ G (pre x)) (μ : Measure Observation) ∧
      mean μ (fun x ↦ G (pre x)) ≤ C := by
  have hi := h.finite
  rw [firstLaw, ProbabilityMeasure.toMeasure_map] at hi
  refine ⟨hi.comp_measurable measurable_fst, ?_⟩
  have hb := h.bound
  rw [mean_first μ (by unfold G; fun_prop)] at hb
  exact hb

theorem tangent_inv {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    2 / a + (-(a ^ 2)⁻¹) * x ≤ x⁻¹ := by
  field_simp
  nlinarith only [sq_nonneg (a - x)]

theorem tangent_G {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ u v : ℝ, u + v * a = G a ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, u + v * x ≤ G x := by
  rcases le_total a (1 - a) with hl|hr
  · refine ⟨2 / a, -(a ^ 2)⁻¹, ?_, fun x hx ↦ ?_⟩
    · rw [G, min_eq_left hl]
      have := ha.1
      field_simp
      ring
    refine (tangent_inv hx.1 ha.1).trans ?_
    rw [G, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le (lt_min hx.1 (sub_pos.mpr hx.2)) (min_le_left _ _)
  have hp := sub_pos.mpr ha.2
  refine ⟨2 / (1 - a) - ((1 - a) ^ 2)⁻¹, ((1 - a) ^ 2)⁻¹, ?_, fun x hx ↦ ?_⟩
  · rw [G, min_eq_right hr]
    field_simp
    ring
  refine le_trans (b := (1 - x)⁻¹) ?_ ?_
  · convert tangent_inv (sub_pos.mpr hx.2) hp using 1
    ring
  rw [G, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (lt_min hx.1 (sub_pos.mpr hx.2)) (min_le_right _ _)

theorem Cell.cost (c : Cell) (h : InteriorBound (firstLaw μ) C) :
    c.size μ * G (c.average μ pre) ≤ c.sum μ (fun x ↦ G (pre x)) := by
  obtain ⟨u, v, he, ht⟩ := tangent_G (c.interior μ (interior_prior h))
  rw [← he, mul_add, mul_left_comm _ v, c.size_average, ← c.sum_linear μ continuous_pre]
  refine integral_mono_ae (integrable μ (c.cont.mul
    (continuous_const.add (continuous_const.mul continuous_pre))))
    (c.sum_finite μ (prior_cost h).1) ?_
  filter_upwards [interior_prior h] with x hx
  exact mul_le_mul_of_nonneg_left (ht _ hx) (c.pos x)

variable {δ : ℝ} (g : Grid δ)

theorem Grid.cost (h : InteriorBound (firstLaw μ) C) :
    E (g.law μ) (fun a ↦ G (g.p μ a)) ≤ C := by
  rw [E, Fintype.sum_prod_type]
  simp only [law, p, ← Finset.sum_mul, g.row_size]
  apply le_trans (Finset.sum_le_sum fun i _ ↦ (g.row i).cost h)
  rw [g.sum_rows μ (prior_cost h).1]
  exact (prior_cost h).2

/-- Variance of the bit with the observed posterior. -/
@[expose] def uncertainty (x : Observation) := post x * (1 - post x)

theorem continuous_uncertainty : Continuous uncertainty :=
  continuous_post.mul (continuous_const.sub continuous_post)

theorem Cell.variance (c : Cell) (μ : ProbabilityMeasure Observation) :
    c.sum μ uncertainty ≤ c.size μ * (c.average μ post * (1 - c.average μ post)) := by
  let t := c.average μ post
  refine (c.sum_mono μ continuous_uncertainty
    (show Continuous (fun x ↦ t ^ 2 + (1 - 2 * t) * post x) from
      continuous_const.add (continuous_const.mul continuous_post)) (fun x _ ↦ ?_)).trans_eq ?_
  · unfold uncertainty
    nlinarith only [sq_nonneg (t - post x)]
  rw [c.sum_linear μ continuous_post, ← c.size_average μ post]
  unfold t
  ring

theorem Grid.variance (μ : ProbabilityMeasure Observation) :
    mean μ uncertainty ≤ E (g.law μ) (fun a ↦ g.q μ a * (1 - g.q μ a)) := by
  rw [← g.sum_cells μ (integrable μ continuous_uncertainty)]
  exact Finset.sum_le_sum fun a _ ↦ (g.cell a.1 a.2).variance μ

end

end

end Papers.arxiv_2611_05981.Weak
