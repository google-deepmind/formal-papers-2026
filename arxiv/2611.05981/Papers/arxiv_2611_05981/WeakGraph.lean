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
public import Papers.arxiv_2611_05981.LocalApprox

/-!
# The graph experiment as a probability measure
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary GraphLaw LocalLaw Augmentation
open scoped NNReal

variable {d n k : ℕ} {α : ℝ}

theorem bounded {A : Type} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    {f : A → ℝ} (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a, |f a| ≤ C := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.abs.continuousOn
  exact ⟨_, abs_nonneg (f x), fun a ↦ hx (Set.mem_univ a)⟩

theorem marg_dist (p q : Law n) (i : Fin n) :
    dist (clamp (marg p i)) (clamp (marg q i)) ≤ tv p q := by
  rw [Subtype.dist_eq, Real.dist_eq, clamp_mem (marg_mem p i), clamp_mem (marg_mem q i)]
  exact marg_lip p q i

/-- Extend a continuous test on the square by clamping each coordinate. -/
@[expose] def unpack (f : Observation → ℝ) (p q : ℝ) := f (clamp p, clamp q)

theorem regular_unpack {f : Observation → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    Regular (readBit (unpack f)) := by
  obtain ⟨C, hC, hc⟩ := bounded hf.continuous
  refine ⟨max C K, hC.trans (le_max_left _ _), fun _ _ ↦ (hc _).trans (le_max_left _ _),
    fun p p' q ↦ ?_, fun p q q' ↦ ?_⟩
  · unfold readBit unpack
    rw [← Real.dist_eq]
    refine (hf.dist_le_mul _ _).trans (mul_le_mul (le_max_right _ _) ?_
      dist_nonneg (hC.trans (le_max_left _ _)))
    rw [Prod.dist_eq, dist_self]
    exact max_le (marg_dist _ _ _) (tv_nonneg _ _)
  unfold readBit unpack
  rw [← Real.dist_eq]
  refine (hf.dist_le_mul _ _).trans (mul_le_mul (le_max_right _ _) ?_
    dist_nonneg (hC.trans (le_max_left _ _)))
  rw [Prod.dist_eq, dist_self]
  exact max_le (tv_nonneg _ _) (marg_dist _ _ _)

theorem mean_unpack (X : Signal) (f : Observation → ℝ) :
    mean (experiment X) f = X.test (unpack f) := by
  rw [mean_experiment, Signal.test]
  refine E_congr fun x _ ↦ ?_
  change f (observe X x) = f (clamp (observe X x).1, clamp (observe X x).2)
  rw [clamp_val, clamp_val]

/-- Actual prior and posterior on a formula, both zero on unsatisfiable formulas. -/
@[expose] def pairAt (F : Instance n k) (r : ℕ) (v : Fin n) (x : Assignment n) :
    Observation := (clamp (priorBit F v), clamp (postBit F r v x))

/-- Sample a random formula, site and solution, in this order. -/
@[expose] def graphPair (d r : ℕ) (i : Index) :=
  pack (mixture (formulaLaw (fits d i.1) i.2) fun y ↦
    mixture (uniformIdx (positive d i.1)) fun _ ↦ uniformSet (models (bag y)))
    (fun z ↦ pairAt (bag z.1) r z.2.1 z.2.2)

theorem mean_graph (d r : ℕ) (i : Index) (f : Observation → ℝ) :
    mean (graphPair d r i) f = rooted d i fun F v ↦
      E (uniformSet (models F)) (fun x ↦ f (pairAt F r v x)) := by
  simp only [graphPair, mean_pack, E_mixture, rooted, random]

theorem graph_error (d r : ℕ) (i : Index) {f : Observation → ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ a, |f a| ≤ C) (L : ℝ) :
    |mean (graphPair d r i) f - rooted d i (fun F v ↦ solutionTest F r v (unpack f))| ≤
      C * random d i (shortage L) := by
  rw [mean_graph, rooted, rooted, random, random, random, ← E_sub, ← E_mul]
  refine (abs_E _ _).trans (E_mono fun y _ ↦ ?_)
  rw [← E_sub]
  refine (abs_E _ _).trans (E_le fun v _ ↦ ?_)
  by_cases ht : (models (bag y)).Nonempty
  · rw [uniform_E ht]
    unfold solutionTest unpack pairAt
    rw [sub_self, abs_zero]
    exact mul_nonneg hC (shortage_nonneg _ _)
  have he := Finset.not_nonempty_iff_eq_empty.mp ht
  have hs : shortage L (bag y) = 1 := by
    simp [shortage, he, not_le.mpr (exp_pos _)]
  rw [hs, mul_one, solutionTest, he, Finset.sum_empty, zero_div, sub_zero]
  exact (abs_E _ _).trans (E_le fun _ _ ↦ hc _)



theorem graph_link (h : Regime d α) (r : ℕ) :
    Linked (density α) treeFilter (graphPair d r) (fun j ↦ experiment (model h r j)) := by
  intro f K hf ε hε
  obtain ⟨C, hC, hc⟩ := bounded hf.continuous
  have he : Tendsto (fun i ↦ C * random d i (shortage (log (d + 1)))) (density α) (𝓝 0) := by
    simpa only [mul_zero] using h.many.const_mul C
  have hm := (root_comparison h r (unpack f) (regular_unpack hf)).of_error he
    (f' := fun i ↦ mean (graphPair d r i) f) (fun i ↦ graph_error d r i hC hc _)
  simp only [mean_unpack]
  exact comparison_close hm hε

theorem graph_first (d r : ℕ) (i : Index) :
    firstLaw (graphPair d r i) = firstLaw (graphPair d 0 i) := by
  refine measure_eq fun f _ hf ↦ ?_
  rw [mean_first _ hf.continuous.measurable, mean_first _ hf.continuous.measurable,
    mean_graph, mean_graph]
  rfl


end

end

end Papers.arxiv_2611_05981.Weak
