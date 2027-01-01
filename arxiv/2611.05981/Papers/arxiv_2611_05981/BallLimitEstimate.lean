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

public import Papers.arxiv_2611_05981.BallLimitDegree
public import Papers.arxiv_2611_05981.BallLimitSpins

/-!
# Uniform error for a pending list of rooted balls
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw Augmentation Filter
open scoped Topology

variable {d r k : ℕ} {P : Policy d} {α C : ℝ} {rs : List ℕ}

/-- A common error bound for all tests on forests and all lists of distinct labels.
The `k` reserved labels have already been used as boundary variables. -/
structure Estimate (P : Policy d) (α C : ℝ) (rs : List ℕ) (k : ℕ) where
  /-- Error at a finite index. -/
  err : Index → ℝ
  pos : ∀ i, 0 ≤ err i
  small : Tendsto err (density α) (𝓝 0)
  compare : ∀ (i : Index) (I B : List (Vertex d i))
    (f : Graph d i → Assignment (size d i.1) → ℝ) (g : List (Tree d) → ℝ),
    B.length = k → Ready rs I B → Uniform C f → Bdd C g → Compatible rs I B f g →
    |finite P i f - forest P (rate d α) rs g| ≤ err i

/-- Empty list of pending labels. -/
@[expose] def empty (P : Policy d) (α C : ℝ) (k : ℕ) : Estimate P α C [] k where
  err _ := 0
  pos _ := le_rfl
  small := tendsto_const_nhds
  compare i I B f g _ h _ _ he := by
    have hi : I = [] := List.eq_nil_of_length_eq_zero h.1
    subst I
    have hf : f = (fun _ _ ↦ g []) := funext fun F ↦ funext fun x ↦ he F x _ (.nil B F x)
    simp only [hf, finite, formula, E_const, forest, sub_self, abs_zero, le_refl]

/-- Exposing a terminal variable costs no variation. -/
@[expose] def terminal (h : Estimate P α C rs (k + 1)) : Estimate P α C (0 :: rs) k where
  err := h.err
  pos := h.pos
  small := h.small
  compare i I B f g hk hr hf hg he := by
    cases I with
    | nil => simp [Ready] at hr
    | cons v I =>
      rw [finite_leaf P i v, forest, tree, ← E_sub]
      refine (abs_E _ _).trans (E_le fun b _ ↦ ?_)
      refine h.compare i I (v :: B) _ _ (by simp [hk]) (ready_leaf hr)
        (fun _ _ ↦ hf _ _) (fun _ ↦ hg _) ?_
      exact fun F x ts ht ↦ he _ _ _ (.leaf b hr ht)

/-- Remaining depth list after a degree-`N` exposure. -/
@[expose] def pending (d r : ℕ) (rs : List ℕ) (N : ℕ) := List.replicate (N * d) r ++ rs

/-- The tree expectation for a specified first degree. -/
@[expose] def targeted (P : Policy d) (α : ℝ) (r : ℕ) (rs : List ℕ)
    (g : List (Tree d) → ℝ) (N : ℕ) :=
  BallLimit.labels P N (fun b s ↦
    forest P (rate d α) (pending d r rs N) (g ∘ graft b s))

theorem targeted_bound (P : Policy d) (hα : 0 ≤ α) (r : ℕ) (rs : List ℕ)
    {g : List (Tree d) → ℝ} (hg : Bdd C g) : Bdd C (targeted P α r rs g) :=
  by
    intro N
    unfold targeted BallLimit.labels
    refine finite_contracts _ fun _ ↦ finite_contracts _ fun _ ↦ ?_
    exact forest_contracts P (rate_nonneg d hα) _ (fun _ ↦ hg _)

/-- Error at a fixed degree, capped by the trivial bound. -/
@[expose] def starError (h : ∀ N, Estimate P α C (pending d r rs N) k) (i : Index) (N : ℕ) :=
  min (2 * C) ((h N).err (fewer 0 N i) +
    2 * C * collision (size d i.1) d N (rs.length + k))

theorem collision_nonneg (n d N b : ℕ) : 0 ≤ collision n d N b := by
  unfold collision
  exact mul_nonneg (ratio_nonneg _ _ _) (by positivity)

theorem starError_nonneg (h : ∀ N, Estimate P α C (pending d r rs N) k) (hC : 0 ≤ C)
    (i : Index) (N : ℕ) : 0 ≤ starError h i N :=
  le_min (by positivity) (add_nonneg ((h N).pos _)
    (mul_nonneg (by positivity) (collision_nonneg _ _ _ _)))

theorem starError_limit (h : ∀ N, Estimate P α C (pending d r rs N) k) (hC : 0 ≤ C) (N : ℕ) :
    Tendsto (fun i ↦ starError h i N) (density α) (𝓝 0) := by
  have hs := ((h N).small.comp (density_fewer α 0 N)).add
    (((collision_limit d N (rs.length + k)).comp (size_limit d α)).const_mul (2 * C))
  rw [mul_zero, add_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun i ↦ starError_nonneg h hC i _) (fun _ ↦ min_le_right _ _)

end

end

end Papers.arxiv_2611_05981.BallLimit
