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

public import Papers.arxiv_2611_05981.WeakLimit

/-!
# Concentration of each Lipschitz test of the empirical prior
-/

namespace Papers.arxiv_2611_05981.Weak

public section

noncomputable section

open Real Filter MeasureTheory Pinning
open scoped Topology ENNReal

open Ordinary GraphLaw LocalLaw Augmentation
open scoped NNReal

variable {d n k : ℕ} {α : ℝ} {f : BitProb → ℝ} {K : ℝ≥0}

/-- The empirical measure of the single-site marginals, with the zero convention. -/
@[expose] def empiricalLaw (hn : 0 < n) (F : Instance n k) :=
  pack (uniformIdx hn) (fun i ↦ clamp (priorBit F i))

theorem first_moment (h : Regime d α) (hf : Continuous f) :
    Tendsto (fun i ↦ random d i fun F ↦ mean (empiricalLaw (positive d i.1) F) f)
      (density α) (𝓝 (mean (marginalLaw h) f)) := by
  refine (mean_tendsto (first_limit (graph_limit h 0)) hf).congr'
    (Eventually.of_forall fun i ↦ ?_)
  rw [mean_first _ hf.measurable, mean_graph]
  simp only [rooted, pairAt, E_const, empiricalLaw, mean_pack]

theorem regular_bit (hf : LipschitzWith K f) (i : Fin n) :
    Regular (fun p _ ↦ f (clamp (marg p i))) := by
  obtain ⟨C, hC, hc⟩ := bounded hf.continuous
  refine ⟨max C K, hC.trans (le_max_left _ _), fun _ _ ↦ (hc _).trans (le_max_left _ _),
    fun p p' _ ↦ ?_, fun _ q q' ↦ ?_⟩
  · rw [← Real.dist_eq]
    exact (hf.dist_le_mul _ _).trans (mul_le_mul (le_max_right _ _) (marg_dist _ _ _)
      dist_nonneg (hC.trans (le_max_left _ _)))
  rw [sub_self, abs_zero]
  exact mul_nonneg (hC.trans (le_max_left _ _)) (tv_nonneg _ _)

/-- The two-coordinate test measuring the second moment. -/
@[expose] def twoSites (f : BitProb → ℝ) : Test 2 :=
  fun p _ ↦ f (clamp (marg p 0)) * f (clamp (marg p 1))

theorem iid_square {A : Type} [Fintype A] (p : CoreLaw.Dist A) (g : A → ℝ) :
    E (iid p 2) (fun x ↦ g (x 0) * g (x 1)) = E p g * E p g := by
  simpa only [Fin.prod_univ_two, sq] using E_product p g 2

theorem copies_two (X : Signal) (hf : Continuous f) :
    copies X (twoSites f) =
      mean (firstLaw (experiment X)) f * mean (firstLaw (experiment X)) f := by
  rw [mean_first _ hf.measurable, mean_experiment, copies]
  have he (x : Fin 2 → X.Sample) (i : Fin 2) :
      clamp (marg (independentBits (X.prior ∘ x)) i) = (observe X (x i)).1 := by
    rw [marg_independent (X.prior ∘ x) (fun _ ↦ X.closed _)]
    exact clamp_val (observe X (x i)).1
  simp only [twoSites, he]
  exact iid_square _ (fun x ↦ f (observe X x).1)

theorem view_two (hn : 0 < n) (F : Instance n (d + 1)) (hs : (models F).Nonempty)
    (f : BitProb → ℝ) :
    E (sites hn 2) (fun I ↦ view F 0 0 I (twoSites f)) =
      mean (empiricalLaw hn F) f * mean (empiricalLaw hn F) f := by
  rw [empiricalLaw, mean_pack, ← iid_square]
  refine E_congr fun I _ ↦ ?_
  rw [view_zero hs, full]
  simp only [twoSites, marg_restrict, E_const, priorBit, frequency_eq hs]

theorem graph_two (d : ℕ) (i : Index) {C : ℝ} (hc : ∀ a, |f a| ≤ C) (L : ℝ) :
    |random d i (fun F ↦ mean (empiricalLaw (positive d i.1) F) f *
      mean (empiricalLaw (positive d i.1) F) f) - graph d 0 0 (twoSites f) i| ≤
      (C * C) * random d i (shortage L) := by
  rw [graph, random, random, random, ← E_sub, ← E_mul]
  refine (abs_E _ _).trans (E_mono fun y _ ↦ ?_)
  by_cases hs : (models (bag y)).Nonempty
  · rw [view_two _ _ hs, sub_self, abs_zero]
    exact mul_nonneg (mul_self_nonneg _) (shortage_nonneg _ _)
  have he : shortage L (bag y) = 1 := ite_eq_right fun hh ↦ hs (Abundant.nonempty hh)
  simp only [he, mul_one, view, trial_empty hs, E_const, sub_zero, abs_mul]
  have hb := mean_abs (empiricalLaw (positive d i.1) (bag y)) hc
  exact mul_self_le_mul_self (abs_nonneg _) hb



theorem recover {u : Index → ℝ} {v : Params → ℝ} {c : ℝ} (hm : Matches α u v)
    (hv : Tendsto v treeFilter (𝓝 c)) : Tendsto u (density α) (𝓝 c) := by
  have := tree_live
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨j, h₁, h₂⟩ := ((comparison_close hm (half_pos hε)).and
    (Metric.tendsto_nhds.mp hv _ (half_pos hε))).exists
  filter_upwards [h₁] with i hi
  rw [← Real.dist_eq] at hi
  exact (dist_triangle (u i) (v j) c).trans_lt
    ((add_lt_add hi h₂).trans_eq (add_halves ε))

theorem second_moment (h : Regime d α) (hf : LipschitzWith K f) :
    Tendsto (fun i ↦ random d i fun F ↦ mean (empiricalLaw (positive d i.1) F) f *
        mean (empiricalLaw (positive d i.1) F) f)
      (density α) (𝓝 (mean (marginalLaw h) f * mean (marginalLaw h) f)) := by
  obtain ⟨C, _, hc⟩ := bounded hf.continuous
  have he : Tendsto (fun i ↦ C * C * random d i (shortage (log (d + 1)))) (density α)
      (𝓝 0) := by simpa only [mul_zero] using h.many.const_mul (C * C)
  have hr : Regular (twoSites f) := (regular_bit hf 0).mul (regular_bit hf 1)
  refine recover ((comparison h 0 0 (Nat.zero_le _) _ hr).of_error he
    (fun i ↦ graph_two d i hc _)) ?_
  have ht := mean_tendsto (first_limit (tree_limit h 0)) hf.continuous
  refine (ht.mul ht).congr' (Eventually.of_forall fun j ↦ ?_)
  rw [target, tuple_zero, copies_two _ hf.continuous]

theorem absolute_moment (h : Regime d α) (hf : LipschitzWith K f) :
    Tendsto (fun i ↦ random d i fun F ↦
      |mean (empiricalLaw (positive d i.1) F) f - mean (marginalLaw h) f|) (density α) (𝓝 0) :=
  absolute_by_moments (fun i F ↦ mean (empiricalLaw (positive d i.1) F) f)
    (first_moment h hf.continuous) (second_moment h hf)


end

end

end Papers.arxiv_2611_05981.Weak
