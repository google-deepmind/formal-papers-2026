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

public import Papers.arxiv_2611_05981.LocalBase
public import Papers.arxiv_2611_05981.LocalCompare

/-!
# Starting the cavity induction at fully revealed tuples
-/

namespace Papers.arxiv_2611_05981.LocalLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary GraphLaw

open Filter
open scoped Topology

variable {d r l b : ℕ} {α C : ℝ}

theorem start_error (h : Regime d α) {f : Test l} (hf : Controls C f)
    (j : Params) (i : Index) :
    |graph d 0 0 f i - target h 0 0 f j| ≤
      3 * C * tupleGraph h.dpos j.2 j.1 l i + C * random d i (shortage (log (d + 1))) +
        l * (meanVariation d j.2 j.1 (free h.dpos h.window.rate j.2 j.1) i * C) := by
  rw [target, tuple_zero, model, Ordinary.boundary, tree]
  unfold graph tupleGraph meanVariation random
  rw [← E_const (formulaLaw (fits d i.1) i.2) (copies _ _), ← E_sub, ← E_mul, ← E_mul,
    ← E_add, ← E_scale, ← E_mul, ← E_add]
  exact (abs_E _ _).trans (E_mono fun y _ ↦ (abs_sub_le _ (empirical _ _ _ _ f) _).trans
    (add_le_add (view_empirical h.dpos _ _ _ _ _ hf) (empirical_free _ _ _ _ _ _ hf)))

theorem start (h : Regime d α) : Agreement h 0 0 := by
  rintro l _ f ⟨C, hf⟩
  have ht := ((h.tuple_limit l).const_mul (3 * C)).add
    ((h.many.comp (graph_projection α)).const_mul C)
  have hv := ht.add ((h.variation_limit.mul_const C).const_mul (l : ℝ))
  rw [mul_zero, mul_zero, zero_mul, mul_zero, add_zero, add_zero] at hv
  exact tendsto_abs_zero (UpperLimit.of_le_of_tendsto hv fun z ↦ start_error h hf z.1 z.2)

theorem reset (h : Regime d α) (r : ℕ) (ih : ∀ b, Agreement h r b) :
    Agreement h (r + 1) 0 := by
  intro l _ f hf
  have hr : radii l r l = radii l (r + 1) 0 := by
    funext i
    simp [radii, i.isLt]
  have hg : graph d r l f = graph d (r + 1) 0 f := by
    funext i
    simp only [graph, view, concealed, hr]
  have ht : target h r l f = target h (r + 1) 0 f := by
    funext j
    rw [target, tuple_all, target, tuple_zero]
  rw [← hg, ← ht]
  exact ih l le_rfl f hf

theorem comparison (h : Regime d α) (r b : ℕ) : Agreement h r b := by
  induction r generalizing b with
  | zero =>
    induction b with
    | zero => exact start h
    | succ b ih => exact ih.succ
  | succ r ih =>
    induction b with
    | zero => exact reset h r ih
    | succ b hb => exact hb.succ

end

end

end Papers.arxiv_2611_05981.LocalLaw
