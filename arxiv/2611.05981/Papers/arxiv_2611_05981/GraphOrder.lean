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

public import Papers.arxiv_2611_05981.GraphTuple
public import Mathlib.Order.Filter.Curry

/-!
# Comparison of graph observables with finite trees in successive limits
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter
open scoped Topology

/-- The free depth and the degree cutoff, respectively. -/
abbrev Params := ℕ × ℕ

/-- First take the cutoff large at fixed depth, then take depth large. -/
@[expose] def treeFilter : Filter Params := atTop.curry atTop

/-- First send the graph size to infinity at the given density. -/
@[expose] def jointFilter (α : ℝ) : Filter (Params × Index) := treeFilter.curry (density α)

/-- A finite-tree approximation to a graph observable, in the required order. -/
@[expose] def Matches (α : ℝ) (f : Index → ℝ) (g : Params → ℝ) : Prop :=
  Tendsto (fun z ↦ f z.2 - g z.1) (jointFilter α) (𝓝 0)

variable {α : ℝ} {d : ℕ} {f f' : Index → ℝ} {g g' : Params → ℝ}

theorem joint_eventually {p : Params × Index → Prop} :
    (∀ᶠ z in jointFilter α, p z) ↔
      ∀ᶠ t : ℕ in atTop, ∀ᶠ K : ℕ in atTop, ∀ᶠ i in density α, p ((t, K), i) := Iff.rfl

theorem graph_projection (α : ℝ) : Tendsto Prod.snd (jointFilter α) (density α) :=
  tendsto_snd.mono_left curry_le_prod

theorem tree_projection (α : ℝ) : Tendsto Prod.fst (jointFilter α) treeFilter :=
  tendsto_fst.mono_left curry_le_prod

theorem cutoff_projection (α : ℝ) :
    Tendsto (fun z ↦ z.1.2) (jointFilter α) atTop :=
  (tendsto_snd.mono_left curry_le_prod).comp (tree_projection α)

theorem Matches.const (α c : ℝ) : Matches α (fun _ ↦ c) (fun _ ↦ c) := by
  simp only [Matches, sub_self]
  exact tendsto_const_nhds

theorem Matches.add (h : Matches α f g) (h' : Matches α f' g') :
    Matches α (fun i ↦ f i + f' i) (fun j ↦ g j + g' j) := by
  unfold Matches at *
  simpa only [add_zero, add_sub_add_comm] using h.add h'

theorem Matches.sum {A : Type} (s : Finset A) {a : A → Index → ℝ} {b : A → Params → ℝ}
    (h : ∀ i ∈ s, Matches α (a i) (b i)) :
    Matches α (fun j ↦ ∑ i ∈ s, a i j) (fun j ↦ ∑ i ∈ s, b i j) := by
  unfold Matches at *
  simpa only [sum_sub_distrib, sum_const_zero] using tendsto_finsetSum s h

theorem Matches.fewer (h : Matches α f g) (N : ℕ) :
    Matches α (fun i ↦ f (GraphLaw.fewer 0 N i)) g := by
  intro s hs
  exact (joint_eventually.mp (h.eventually hs)).mono fun _ ht ↦
    ht.mono fun _ hK ↦ (density_fewer α 0 N).eventually hK

theorem Matches.shift (h : Matches α (fun i ↦ f (more 1 i)) g) : Matches α f g := by
  intro s hs
  have h' := joint_eventually.mp (h.eventually hs)
  refine h'.mono fun t ht ↦ ht.mono fun K hK ↦ ?_
  change ∀ᶠ i in density α, f i - g (t, K) ∈ s
  rw [← map_more α 1, eventually_map]
  exact hK

theorem Matches.of_error (h : Matches α f g) {e : Index → ℝ}
    (he : Tendsto e (density α) (𝓝 0)) (hf : ∀ i, |f' i - f i| ≤ e i) :
    Matches α f' g := by
  refine close_tendsto h (he.comp (graph_projection α)) fun z ↦ ?_
  rw [sub_sub_sub_cancel_right]
  exact hf _

theorem Regime.tuple_limit (h : Regime d α) (l : ℕ) :
    Tendsto (fun z ↦ tupleGraph h.dpos z.1.2 z.1.1 l z.2) (jointFilter α) (𝓝 0) := by
  refine UpperLimit.zero ?_ (fun _ ↦ E_nonneg fun _ _ ↦ tupleCost_pos _ _ _ _ _ _)
  intro c hc
  obtain ⟨b, hb, hbc⟩ := exists_between hc
  refine joint_eventually.mpr ?_
  filter_upwards [tupleGraph_vanish h l hb] with t ht
  filter_upwards [ht] with K hK
  exact hK c hbc

theorem Regime.variation_limit (h : Regime d α) :
    Tendsto (fun z ↦ meanVariation d z.1.2 z.1.1
      (free h.dpos h.window.rate z.1.2 z.1.1) z.2) (jointFilter α) (𝓝 0) := by
  intro s hs
  refine joint_eventually.mpr ?_
  exact Eventually.of_forall fun t ↦ Eventually.of_forall fun K ↦
    meanVariation_zero h.dpos h.window.rate K t hs

end

end

end Papers.arxiv_2611_05981.GraphLaw
