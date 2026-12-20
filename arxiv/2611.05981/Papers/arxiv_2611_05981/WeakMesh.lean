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

/-!
# Uniform control of the error on a finite partition
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open scoped NNReal

variable {δ : ℝ} (g : Grid δ) (μ : ProbabilityMeasure Observation)

theorem Cell.near (c : Cell) (hs : 0 < c.size μ) {f : Observation → BitProb}
    (hf : Continuous f) {p : BitProb} (h : ∀ x, 0 < c.weight x → dist (f x) p < δ) :
    |c.average μ (fun x ↦ f x) - (p : ℝ)| ≤ δ := by
  have hb (x : Observation) (hx : 0 < c.weight x) :
      (f x : ℝ) ∈ Set.Icc ((p : ℝ) - δ) ((p : ℝ) + δ) := by
    have hh := h x hx
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hh
    constructor <;> linarith
  have he := c.range μ hs (continuous_subtype_val.comp hf) hb
  change c.average μ (fun x ↦ f x) ∈ Set.Icc ((p : ℝ) - δ) ((p : ℝ) + δ) at he
  rw [abs_le]
  exact ⟨by linarith only [he.1], by linarith only [he.2]⟩

theorem Grid.dist_cell (a : g.Label × g.Label) (hs : 0 < (g.cell a.1 a.2).size μ)
    (x : Observation) (hx : 0 < (g.cell a.1 a.2).weight x) :
    dist (g.point μ a) x ≤ 2 * δ := by
  have hp (y : Observation) (hy : 0 < (g.cell a.1 a.2).weight y) :
      0 < g.weight a.1 y.1 ∧ 0 < g.weight a.2 y.2 :=
    ⟨pos_of_mul_pos_left hy (g.pos _ _), pos_of_mul_pos_right hy (g.pos _ _)⟩
  have hr : 0 < (g.row a.1).size μ := by
    rw [← g.row_size]
    exact hs.trans_le (Finset.single_le_sum (f := fun j ↦ (g.cell a.1 j).size μ)
      (fun j _ ↦ (g.cell a.1 j).size_nonneg μ) (Finset.mem_univ _))
  refine (dist_triangle _ (g.center a.1, g.center a.2) _).trans ?_
  rw [two_mul, Prod.dist_eq, dist_comm _ x, Prod.dist_eq]
  refine add_le_add (max_le ?_ ?_) (max_le (g.close _ _ (hp x hx).1).le
    (g.close _ _ (hp x hx).2).le)
  · rw [Subtype.dist_eq, Real.dist_eq]
    exact Cell.near μ (g.row a.1) hr continuous_fst fun y hy ↦ g.close a.1 _ hy
  rw [Subtype.dist_eq, Real.dist_eq]
  exact Cell.near μ (g.cell a.1 a.2) hs continuous_snd fun y hy ↦ g.close a.2 _ (hp y hy).2

theorem Cell.error (c : Cell) (x : Observation) {f : Observation → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 < c.size μ → ∀ y, 0 < c.weight y → |f x - f y| ≤ t) :
    |c.size μ * f x - c.sum μ f| ≤ c.size μ * t := by
  rcases (c.size_nonneg μ).eq_or_lt with he|hs
  · simp [c.sum_zero μ he.symm, ← he]
  have h₁ := c.sum_mono μ (f := fun _ ↦ f x - t) continuous_const hf
    (fun y hy ↦ by linarith only [(abs_le.mp (ht hs y hy)).2])
  have h₂ := c.sum_mono μ hf (g := fun _ ↦ f x + t) continuous_const
    (fun y hy ↦ by linarith only [(abs_le.mp (ht hs y hy)).1])
  rw [sum_const, mul_sub] at h₁
  rw [sum_const, mul_add] at h₂
  rw [abs_le]
  constructor <;> linarith

theorem Grid.error {f : Observation → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    |mean (g.approx μ) f - mean μ f| ≤ K * (2 * δ) := by
  rw [approx, mean_pack, E, ← g.sum_cells μ (integrable μ hf.continuous),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (a : g.Label × g.Label) :=
    Cell.error μ (g.cell a.1 a.2) (g.point μ a) hf.continuous
      (t := K * (2 * δ)) fun hs y hy ↦ by
        rw [← Real.dist_eq]
        exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          (g.dist_cell μ a hs y hy) K.coe_nonneg)
  refine (Finset.sum_le_sum fun a _ ↦ hb a).trans_eq ?_
  rw [← Finset.sum_mul, show ∑ a : g.Label × g.Label, (g.cell a.1 a.2).size μ = 1 from
    (g.law μ).total, one_mul]

theorem grid_limit :
    Tendsto (fun n ↦ (grid n).approx μ) atTop (𝓝 μ) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro f _ ⟨K, hf⟩
  have ht := (mesh_zero.const_mul 2).const_mul (K : ℝ)
  rw [mul_zero, mul_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε he ↦ ?_
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq]
  exact ((grid n).error μ hf).trans_lt hn

end

end

end Papers.arxiv_2611_05981.Weak
