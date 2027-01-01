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

public import Papers.arxiv_2611_05981.WeakCell

/-!
# Barycentric discretization respecting the order of information
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary

namespace Grid

variable {δ : ℝ} (g : Grid δ) (μ : ProbabilityMeasure Observation)

theorem sum_cells {f : Observation → ℝ} (hf : Integrable f (μ : Measure Observation)) :
    ∑ a : g.Label × g.Label, (g.cell a.1 a.2).sum μ f = mean μ f := by
  unfold Cell.sum mean
  rw [← integral_finsetSum _ (f := fun a : g.Label × g.Label ↦
    fun x ↦ (g.cell a.1 a.2).weight x * f x) (fun a _ ↦ (g.cell a.1 a.2).sum_finite μ hf)]
  simp only [← Finset.sum_mul, total_sum, one_mul]

theorem sum_row (i : g.Label) {f : Observation → ℝ}
    (hf : Integrable f (μ : Measure Observation)) :
    ∑ j, (g.cell i j).sum μ f = (g.row i).sum μ f := by
  unfold Cell.sum mean
  rw [← integral_finsetSum _ (f := fun j ↦ fun x ↦ (g.cell i j).weight x * f x)
    (fun j _ ↦ (g.cell i j).sum_finite μ hf)]
  simp only [← Finset.sum_mul, row_sum]

theorem row_size (i : g.Label) : ∑ j, (g.cell i j).size μ = (g.row i).size μ := by
  simpa only [Cell.sum_const, mul_one] using g.sum_row μ i (integrable_const (1 : ℝ))

theorem sum_rows {f : Observation → ℝ} (hf : Integrable f (μ : Measure Observation)) :
    ∑ i, (g.row i).sum μ f = mean μ f := by
  have he := g.sum_cells μ hf
  rw [Fintype.sum_prod_type] at he
  simpa only [g.sum_row μ _ hf] using he

/-- Joint probabilities of a prior label and its posterior refinement. -/
@[expose] def law : CoreLaw.Dist (g.Label × g.Label) where
  wt a := (g.cell a.1 a.2).size μ
  pos a := (g.cell a.1 a.2).size_nonneg μ
  total := by
    simpa only [Cell.sum_const, mul_one, mean_const] using g.sum_cells μ (integrable_const (1 : ℝ))

/-- Prior averaged over the coarser partition. -/
@[expose] def p (a : g.Label × g.Label) := (g.row a.1).average μ pre

/-- Posterior averaged over the refined partition. -/
@[expose] def q (a : g.Label × g.Label) := (g.cell a.1 a.2).average μ post

theorem p_unit (a : g.Label × g.Label) : g.p μ a ∈ Set.Icc (0 : ℝ) 1 :=
  (g.row a.1).unit μ continuous_pre (fun x ↦ x.1.property)

theorem q_unit (a : g.Label × g.Label) : g.q μ a ∈ Set.Icc (0 : ℝ) 1 :=
  (g.cell a.1 a.2).unit μ continuous_post (fun x ↦ x.2.property)

theorem p_open (hp : ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1)
    (a : g.Label × g.Label) : g.p μ a ∈ Set.Ioo (0 : ℝ) 1 :=
  (g.row a.1).interior μ hp

/-- The pair of conditional averages. -/
@[expose] def point (a : g.Label × g.Label) : Observation :=
  (⟨g.p μ a, g.p_unit μ a⟩, ⟨g.q μ a, g.q_unit μ a⟩)

/-- Approximating measure with finite support. -/
@[expose] def approx := pack (g.law μ) (g.point μ)

theorem same (h : Calibrated μ) : Same (g.law μ) (g.p μ) (g.q μ) (g.p μ) := by
  intro φ
  rw [E, E, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [law, p, q, mul_left_comm _ (φ _), Cell.size_average, ← Finset.mul_sum,
    ← Finset.sum_mul, g.row_size, g.sum_row μ _ (integrable μ continuous_post)]
  exact congrArg (φ ((g.row i).average μ pre) * ·) (h (g.weight i) (g.cont i))

/-- Finite calibrated experiment obtained by grouping the prior and refining
each prior group using the posterior. -/
@[expose] def signal (hp : ∀ᵐ x ∂(μ : Measure Observation), pre x ∈ Set.Ioo (0 : ℝ) 1)
    (h : Calibrated μ) : Signal where
  Sample := g.Label × g.Label
  law := g.law μ
  prior := g.p μ
  post := g.q μ
  interior := g.p_open μ hp
  unit := g.q_unit μ
  same := g.same μ h

end Grid

end

end

end Papers.arxiv_2611_05981.Weak
