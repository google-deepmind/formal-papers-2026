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

public import Papers.arxiv_2611_05981.WeakSignal

/-!
# Finite randomized partitions of the bit interval
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

/-- Finite continuous partition of unity supported near the prescribed centers. -/
structure Grid (δ : ℝ) where
  /-- Labels of the partition. -/
  Label : Type
  [finite : Fintype Label]
  /-- Center of each interval. -/
  center : Label → BitProb
  /-- Probability of choosing a label at a given value of the input. -/
  weight : Label → BitProb → ℝ
  cont : ∀ i, Continuous (weight i)
  pos : ∀ i x, 0 ≤ weight i x
  total : ∀ x, ∑ i, weight i x = 1
  close : ∀ i x, 0 < weight i x → dist x (center i) < δ

attribute [instance] Grid.finite

theorem grid_exists {δ : ℝ} (hδ : 0 < δ) : Nonempty (Grid δ) := by
  classical
  have hc : (Set.univ : Set BitProb) ⊆ ⋃ i : BitProb, Metric.ball i δ :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i ↦ Metric.ball i δ) (fun _ ↦ Metric.isOpen_ball) hc
  let w (i : s) (x : BitProb) := max 0 (δ - dist x i.val)
  have hw (i : s) : Continuous (w i) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hp (i : s) (x : BitProb) : 0 ≤ w i x := le_max_left _ _
  have ht (x : BitProb) : 0 < ∑ i, w i x := by
    obtain ⟨i, hi, hh⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Finset.sum_pos' (fun i _ ↦ hp i x)
      ⟨⟨i, hi⟩, Finset.mem_univ _, lt_max_of_lt_right (sub_pos.mpr (Metric.mem_ball.mp hh))⟩
  refine ⟨⟨s, Subtype.val, fun i x ↦ w i x / ∑ j, w j x,
    fun i ↦ (hw i).div (continuous_finsetSum _ fun j _ ↦ hw j) fun x ↦ (ht x).ne',
    fun i x ↦ div_nonneg (hp i x) (ht x).le, fun x ↦ ?_, fun i x hx ↦ ?_⟩⟩
  · rw [← Finset.sum_div, div_self (ht x).ne']
  have hh := (div_pos_iff_of_pos_right (ht x)).mp hx
  exact sub_pos.mp ((lt_max_iff.mp hh).resolve_left (lt_irrefl _))

/-- Mesh size of a sequence of finite partitions. -/
@[expose] def mesh (n : ℕ) := 1 / ((n : ℝ) + 1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_zero : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Choose partitions of vanishing mesh. -/
@[expose] def grid (n : ℕ) := Classical.choice (grid_exists (mesh_pos n))

/-- A nonnegative continuous function used to assign random observations to a cell. -/
structure Cell where
  /-- Probability weight of the cell at the given point. -/
  weight : Observation → ℝ
  cont : Continuous weight
  pos : ∀ x, 0 ≤ weight x

variable {δ : ℝ}

/-- The prior is grouped before the posterior is observed. -/
@[expose] def Grid.row (g : Grid δ) (i : g.Label) : Cell where
  weight x := g.weight i x.1
  cont := (g.cont i).comp continuous_fst
  pos x := g.pos i x.1

/-- The posterior is grouped within each prior cell. -/
@[expose] def Grid.cell (g : Grid δ) (i j : g.Label) : Cell where
  weight x := g.weight i x.1 * g.weight j x.2
  cont := ((g.cont i).comp continuous_fst).mul ((g.cont j).comp continuous_snd)
  pos x := mul_nonneg (g.pos i x.1) (g.pos j x.2)

theorem Grid.row_sum (g : Grid δ) (i : g.Label) (x : Observation) :
    ∑ j, (g.cell i j).weight x = (g.row i).weight x := by
  simp only [cell, row, ← Finset.mul_sum, g.total, mul_one]

theorem Grid.total_sum (g : Grid δ) (x : Observation) :
    ∑ a : g.Label × g.Label, (g.cell a.1 a.2).weight x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [g.row_sum, row, g.total]

end

end

end Papers.arxiv_2611_05981.Weak
