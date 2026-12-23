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

public import Papers.arxiv_2611_05981.BallDrawStar

/-!
# The law of a marked Poisson tree truncated at a fixed radius

For any bounded test, the recursive tree functional in Lemma 2.4 is integration
against the law of the truncation of the infinite tree of Definition 2.3.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory TreeUpdate Pinning GraphLaw Ordinary Filter
open scoped NNReal

variable {M : Type} {d N : ℕ} {C : ℝ} {P : Policy d} {f : M → Signs d}

theorem readTree_step {x : Labelled d M} (h : (x.2 []).1 = N) (r : ℕ) :
    readTree f (r + 1) x = .node (x.1 []) (List.ofFn fun i : Fin N ↦ f ((x.2 []).2 i.val))
      (List.ofFn fun i : Fin (N * d) ↦ readTree f r ((atStar N x).2 i)) := by
  subst N
  rw [readTree, code]
  rfl

theorem draw_root (d : ℕ) (M : Type) [MeasurableSpace M] [Finite M] [Nonempty M] (D : ℝ≥0) :
    MeasurePreserving (fun x : Labelled d M ↦ x.1 []) (drawLaw d M D)
      (uniformOn (Set.univ : Set Bool)) :=
  (measurePreserving_eval_infinitePi (fun _ : PoissonTree.Node d ↦
    uniformOn (Set.univ : Set Bool)) []).comp measurePreserving_fst

variable [MeasurableSpace M] [Finite M] [Nonempty M]

theorem draw_zero (f : M → Signs d) (D : ℝ≥0) (g : Tree d → ℝ) :
    ∫ x, g (readTree f 0 x) ∂drawLaw d M D = E fair fun b ↦ g (.node b [] []) := by
  have h := draw_root d M D
  simp only [readTree, code]
  rw [← fair_integral, ← h.map_eq, integral_map h.measurable.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]

variable [MeasurableSingletonClass M]

theorem draw_step (hf : Represents P f) (D : ℝ≥0) (r : ℕ) {g : Tree d → ℝ} (hg : Bdd C g) :
    ∫ x, g (readTree f (r + 1) x) ∂drawLaw d M D =
      mixDegree D fun n ↦ labels P n fun b s ↦
        ∫ t, g (.node b (List.ofFn s) (List.ofFn fun i ↦ readTree f r (t i)))
          ∂(Measure.pi fun _ : Fin (n * d) ↦ drawLaw d M D) := by
  let S (n : ℕ) := {x : Labelled d M | (x.2 []).1 = n}
  have hm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_eq_fun (by fun_prop : Measurable fun x : Labelled d M ↦ (x.2 []).1)
      measurable_const
  have hd : Pairwise (fun i j ↦ Disjoint (S i) (S j)) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ hi hj ↦ hij (Eq.trans (Eq.symm hi) hj)
  have hu : (⋃ n, S n) = Set.univ := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨(x.2 []).1, rfl⟩
  have hi : Integrable (fun x ↦ g (readTree f (r + 1) x)) (drawLaw d M D) :=
    integrable_bdd ((recorded_tree f (r + 1)).measurable g) (fun _ ↦ hg _)
  have he := integral_iUnion hm hd (hi.integrableOn (s := ⋃ n, S n))
  rw [hu, Measure.restrict_univ] at he
  rw [he, mixDegree]
  refine tsum_congr fun n ↦ ?_
  let L (b : Bool) (s : Fin n → Signs d) (t : Fin (n * d) → Labelled d M) :=
    g (Tree.node b (List.ofFn s) (List.ofFn fun i ↦ readTree f r (t i)))
  have hl (b s) : Measurable (L b s) :=
    (recorded_tree f r).list _ (fun w ↦ g (.node b (List.ofFn s) w))
  have hb (b s) : Bdd C (L b s) := fun _ ↦ hg _
  rw [← integral_indicator (hm n)]
  refine Eq.trans ?_ (star_integral hf D L hl hb)
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Set.indicator_apply, S, Set.mem_ofPred_eq, Set.mem_singleton_iff, Pi.one_apply]
  split
  · next h => rw [readTree_step h, one_mul]
  rw [zero_mul]

/-- Every bounded test of the recursively generated tree has the same expectation
on the depth-`r` truncation of the independently marked Poisson tree. -/
theorem tree_integral (hf : Represents P f) (D : ℝ≥0) (r : ℕ) {g : Tree d → ℝ} (hg : Bdd C g) :
    tree P D r g =
      ∫ x, g (code r x.1 (mapMarks f x.2)) ∂drawLaw d M D := by
  change tree P D r g = ∫ x, g (readTree f r x) ∂drawLaw d M D
  induction r generalizing g with
  | zero => rw [tree, draw_zero]
  | succ r ih =>
    rw [tree, draw_step hf D r hg]
    refine congrArg (mixDegree D) (funext fun n ↦ ?_)
    refine congrArg (labels P n) (funext fun b ↦ funext fun s ↦ ?_)
    exact many_integral (drawLaw d M D) (recorded_tree f r) (tree_contracts P D.coe_nonneg r)
      (fun _ h ↦ ih h) _ (fun _ ↦ hg _)

end

end

end Papers.arxiv_2611_05981.BallLimit
