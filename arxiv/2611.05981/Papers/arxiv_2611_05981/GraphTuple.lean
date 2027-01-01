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

public import Papers.arxiv_2611_05981.GraphLemma

/-!
# Removing the pins on an arbitrary fixed tuple of graph sites
-/

namespace Papers.arxiv_2611_05981.GraphLaw

public section

noncomputable section

open Finset Real Pinning TreeUpdate Ordinary

open Filter Augmentation
open scoped Topology

variable {n d M K t l : ℕ} {α b : ℝ}

theorem E_sqrt {A : Type} [Fintype A] (μ : CoreLaw.Dist A) (f : A → ℝ)
    (hf : ∀ x, 0 ≤ f x) : E μ (fun x ↦ √(f x)) ≤ √(E μ f) := by
  refine le_sqrt_of_sq_le ((E_sq μ _).trans (E_mono fun x _ ↦ ?_))
  exact (sq_sqrt (hf x)).le

theorem UpperLimit.sqrt {A : Type} {f : A → ℝ} {l : Filter A} (h : UpperLimit l f b) :
    UpperLimit l (fun i ↦ √(f i)) (Real.sqrt b) :=
  of_le_of_tendsto h.max_tendsto.sqrt fun _ ↦ Real.sqrt_le_sqrt (le_max_left _ _)

theorem prior_unit (hd : 0 < d) (K t : ℕ) (F : Instance n (d + 1)) (v : Fin n) :
    prior K t F v ∈ Set.Icc (0 : ℝ) 1 :=
  (prior_inside hd K t F v).unit (floorAt_mem _ _).1

open scoped Classical in
/-- Mean distance to the product bits at a uniformly sampled tuple.
The empty solution set contributes zero. -/
@[expose] def tupleCost (hd : 0 < d) (hn : 0 < n) (K t l : ℕ)
    (F : Instance n (d + 1)) :=
  if (models F).Nonempty then tupleError hn (prior_unit hd K t F) l (gibbs F) else 0

theorem tupleCost_pos (hd : 0 < d) (hn : 0 < n) (K t l : ℕ) (F : Instance n (d + 1)) :
    0 ≤ tupleCost hd hn K t l F := by
  unfold tupleCost
  split
  · exact E_nonneg fun _ _ ↦ tv_nonneg _ _
  exact le_rfl

theorem tupleCost_le (hd : 0 < d) (hn : 0 < n) (hM : 0 < M)
    (K t l : ℕ) (F : Instance n (d + 1)) :
    tupleCost hd hn K t l F ≤ pinCost l M + l * √(pinnedMean hn hM K t F) := by
  unfold tupleCost
  split
  · next h =>
    rw [pinnedMean_eq hn hM K t F h]
    exact tuple_bound hn hM (prior_unit hd K t F) l (gibbs F)
  unfold pinCost
  positivity

/-- Averaged error in the product approximation to a random tuple. -/
@[expose] def tupleGraph (hd : 0 < d) (K t l : ℕ) (i : Index) :=
  random d i (tupleCost hd (positive d i.1) K t l)

theorem tupleGraph_le (hd : 0 < d) (hM : 0 < M) (K t l : ℕ) (i : Index) :
    tupleGraph hd K t l i ≤ pinCost l M + l * √(pinnedGraph d K t hM i) := by
  let μ := formulaLaw (fits d i.1) i.2
  let hn := positive d i.1
  have h := E_mono (p := μ) fun y _ ↦ tupleCost_le hd hn hM K t l (bag y)
  rw [E_add, E_const, E_mul] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (E_sqrt _ _ (fun _ ↦ pinnedMean_pos hd _ _ _ _ _)) (Nat.cast_nonneg _)))

theorem tupleGraph_upper (hd : 0 < d) (hα : 0 ≤ α) (K t l : ℕ) :
    UpperLimit (density α) (tupleGraph hd K t l) (l * √(upperPinned d K t α)) := by
  have hp := (pinCost_zero l).comp (tendsto_add_atTop_nat 1)
  have hu := (to_upperPinned hd hα K t).max_tendsto.sqrt.const_mul (l : ℝ)
  have he := hp.add hu
  rw [zero_add] at he
  refine UpperLimit.close he (Eventually.of_forall fun M ↦ ?_)
  have hg := (to_upperGraph hd α K t M).mono (le_max_left _ (upperPinned d K t α))
  exact ((UpperLimit.const _ (pinCost l (M + 1))).add
    (hg.sqrt.scale (Nat.cast_nonneg l))).of_le
      (Eventually.of_forall (tupleGraph_le hd (Nat.succ_pos M) K t l))

theorem tupleGraph_vanish (h : Regime d α) (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
      UpperLimit (density α) (tupleGraph h.dpos K t l) ε := by
  have hh := h.vanish.sqrt.const_mul (l : ℝ)
  rw [sqrt_zero, mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with t ht
  have he := (upperPinned_limit h.dpos h.nonneg t).sqrt.const_mul (l : ℝ)
  rw [discrepancy_eq h.dpos h.nonneg t] at he
  filter_upwards [he.eventually_le_const ht] with K hK
  exact (tupleGraph_upper h.dpos h.nonneg K t l).mono hK

end

end

end Papers.arxiv_2611_05981.GraphLaw
