module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

import Papers.arxiv_2607_10119.ChordalACSE
public import Papers.arxiv_2607_10119.Mixing
public import Papers.arxiv_2607_10119.Tensorization
public import PaperLib.Combinatorics.SimpleGraph.Chordal.LineGraphTree
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
import Papers.arxiv_2607_10119.EntropyPushforward
import Mathlib.Tactic

/-!
# WSK mixing on chordal graphs and trees

The colorwise tensorization constant is one for chordal graphs. This gives
the stated logarithmic mixing bound for chordal graphs and tree colorings.
-/

namespace Papers.arxiv_2607_10119

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib.Probability (MarkovChain)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv)
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

section
variable {C : Type*} [Fintype C]

omit [Fintype V] in
private theorem acse_pmf_map {Ω Y : Type*} [Fintype Ω] [Fintype Y] (r : Ω → Y) (μ : PMF Ω)
    (configuration : Y → V → C) {k : ℝ} (h : ACSE μ (fun x ↦ configuration (r x)) k) :
    ACSE (μ.map r) configuration k := by
  refine ⟨h.1, fun f hf ↦ ?_⟩
  have h' := h.2 (fun x ↦ f (r x)) (fun x ↦ hf (r x))
  simpa only [entropy_pmf_map, expectedConditionalEntropy_pmf_map] using h'

/-- Lemma 4.2. Uniform proper colorings of a chordal graph satisfy ACSE with
constant `1 / (q - 2)`. -/
theorem acse_chordal [Nonempty (G.Coloring C)] (hG : G.IsChordal) (hq : 3 ≤ Fintype.card C) :
    ACSE (uniformOfFintype (G.Coloring C)) (fun x v ↦ x v)
      (1 / ((Fintype.card C : ℝ) - 2)) := by
  classical
  let κ : (G.induce (∅ : Set V)).Coloring C :=
    SimpleGraph.Coloring.mk (fun v ↦ False.elim v.property)
      (fun {v} _ ↦ False.elim v.property)
  let : Fintype (↥(∅ : Set V)) := Subtype.fintype _
  let e := emptyPinnedColoringEquiv κ
  let hne : Nonempty (PinnedColoring (∅ : Set V) κ) := Nonempty.map e.symm inferInstance
  let μ := uniformOfFintype (PinnedColoring (∅ : Set V) κ)
  have hu : μ.map e = uniformOfFintype (G.Coloring C) := uniformOfFintype_map_equiv e
  have he : (e : PinnedColoring (∅ : Set V) κ → G.Coloring C) = Subtype.val :=
    funext (emptyPinnedColoringEquiv_apply κ)
  rw [he] at hu
  have hK : G.IsClique (∅ : Set V) := SimpleGraph.isClique_empty
  have hh : ACSE μ (fun (x : PinnedColoring (∅ : Set V) κ) (v : V) ↦ x.val v)
      (1 / ((Fintype.card C : ℝ) - 2)) :=
    acse_pinned_chordal_with_fintype hG hK κ hq inferInstance
  have hm := acse_pmf_map Subtype.val μ (fun (x : G.Coloring C) v ↦ x v) hh
  rwa [hu] at hm


end

omit [Fintype V] in
/-- Chordal graphs are colorable with any palette at least as large as their clique number. -/
theorem chordal_colorable_of_cliqueNum_le [Finite V] (hG : G.IsChordal) {q : ℕ}
    (hclique : G.cliqueNum ≤ q) : G.Colorable q := by
  apply chromaticNumber_le_iff_colorable.mp
  rw [hG.chromaticNumber_eq_cliqueNum]
  exact_mod_cast hclique

/-- Lemma 4.1. The uniform proper-coloring law of a chordal graph has ACTE constant one. -/
theorem acte_chordal {q : ℕ} [Nonempty (G.Coloring (Fin q))] (hG : G.IsChordal)
    (hq : 3 ≤ q) :
    ACTE (uniformOfFintype (G.Coloring (Fin q))) (fun x v ↦ x v) 1 := by
  have h := acse_induced_implies_acte (G := G) hq (fun i ↦ 1 / ((i : ℝ) - 2))
    (fun i hi _ U _ _ ↦ by
      have hc : 3 ≤ Fintype.card (Fin i) := by simpa only [Fintype.card_fin] using hi
      simpa only [Fintype.card_fin] using acse_chordal (hG.induce U) hc)
  simpa only [chordal_localizationConstant q (by omega)] using h

/-- Lemma 4.1 with the clique-number bound supplying the uniform coloring law. -/
theorem acte_chordal_of_cliqueNum_le {q : ℕ} (hG : G.IsChordal) (hq : 3 ≤ q)
    (hclique : G.cliqueNum ≤ q) :
    let _ : Nonempty (G.Coloring (Fin q)) := chordal_colorable_of_cliqueNum_le hG hclique
    ACTE (uniformOfFintype (G.Coloring (Fin q))) (fun x v ↦ x v) 1 := by
  let : Nonempty (G.Coloring (Fin q)) := chordal_colorable_of_cliqueNum_le hG hclique
  exact acte_chordal hG hq

/-- Lemma 4.2 with the clique-number bound supplying the uniform coloring law. -/
theorem acse_chordal_of_cliqueNum_le {q : ℕ} (hG : G.IsChordal) (hq : 3 ≤ q)
    (hclique : G.cliqueNum ≤ q) :
    let _ : Nonempty (G.Coloring (Fin q)) := chordal_colorable_of_cliqueNum_le hG hclique
    ACSE (uniformOfFintype (G.Coloring (Fin q))) (fun x v ↦ x v) (1 / ((q : ℝ) - 2)) := by
  let : Nonempty (G.Coloring (Fin q)) := chordal_colorable_of_cliqueNum_le hG hclique
  have hcard : 3 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq
  simpa only [Fintype.card_fin] using acse_chordal hG hcard

private theorem wsk_distToStationary_one_eq_zero_of_two [Nonempty (G.Coloring (Fin 2))] :
    (wskMarkovChain G (C := Fin 2) (by decide)).distToStationary
      (uniformOfFintype (G.Coloring (Fin 2))) 1 = 0 := by
  let h : 2 ≤ Fintype.card (Fin 2) := by decide
  let P := wskMarkovChain G h
  let μ := uniformOfFintype (G.Coloring (Fin 2))
  apply le_antisymm _ (P.distToStationary_nonneg μ 1)
  apply P.distToStationary_le _ _ le_rfl
  intro x
  rw [pow_one]
  change dist (wskKernel h x) μ ≤ 0
  rw [wskKernel_of_card_two (by decide) x]
  change Dist.dist μ μ ≤ 0
  rw [_root_.dist_self]

/-- With two colors, all starting states reach the uniform law in one WSK step. -/
theorem wsk_mixingTime_le_one_of_two [Nonempty (G.Coloring (Fin 2))] :
    (wskMarkovChain G (C := Fin 2) (by decide)).mixingTime
      (uniformOfFintype (G.Coloring (Fin 2))) (1 / 4) ≤ 1 := by
  change _ ≤ (↑(1 : ℕ) : ℕ∞)
  apply MarkovChain.mixingTime_le_of_distToStationary_le
  rw [wsk_distToStationary_one_eq_zero_of_two]
  norm_num

/-- The one-step uniform update for two colors also meets the strict threshold. -/
theorem wsk_strictMixingTime_le_one_of_two [Nonempty (G.Coloring (Fin 2))] :
    strictMixingTime (wskMarkovChain G (C := Fin 2) (by decide))
      (uniformOfFintype (G.Coloring (Fin 2))) (1 / 4) ≤ 1 := by
  change _ ≤ (↑(1 : ℕ) : ℕ∞)
  apply strictMixingTime_le_of_distToStationary_lt
  rw [wsk_distToStationary_one_eq_zero_of_two]
  norm_num

private noncomputable def chordalMixingTimeBoundWith (factor : ℝ) (n q : ℕ) : ℕ∞ :=
  if q = 2 then 1 else
    (Nat.ceil (Real.log (factor * (max 1 n : ℝ) * Real.log q) /
      (2 / ((q : ℝ) * ((q : ℝ) - 1)))) : ℕ∞)

/-- An explicit bound for the chordal mixing time, with the two-color case
handled by its exact one-step update. -/
noncomputable def chordalMixingTimeBound (n q : ℕ) : ℕ∞ :=
  chordalMixingTimeBoundWith 8 n q

/-- An explicit bound on chordal WSK mixing at the strict threshold `1/4`. -/
noncomputable def chordalStrictMixingTimeBound (n q : ℕ) : ℕ∞ :=
  chordalMixingTimeBoundWith 16 n q

private theorem chordalMixingTimeBoundWith_mono_vertices {factor : ℝ} (hf : 0 < factor)
    (q : ℕ) (hq : 2 ≤ q) {n m : ℕ} (h : n ≤ m) :
    chordalMixingTimeBoundWith factor n q ≤ chordalMixingTimeBoundWith factor m q := by
  unfold chordalMixingTimeBoundWith
  by_cases he : q = 2
  · simp [he]
  · simp only [he, ite_false, ENat.natCast_le_natCast]
    apply Nat.ceil_mono
    have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have hl := Real.log_pos hq'
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (by positivity)
    have hm : (max 1 n : ℝ) ≤ (max 1 m : ℝ) := by exact_mod_cast max_le_max_left 1 h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hf.le) hl.le

theorem chordalMixingTimeBound_mono_vertices (q : ℕ) (hq : 2 ≤ q) {n m : ℕ} (h : n ≤ m) :
    chordalMixingTimeBound n q ≤ chordalMixingTimeBound m q :=
  chordalMixingTimeBoundWith_mono_vertices (by norm_num) q hq h

/-- Theorem 1.8. Chordal graphs mix within the explicit logarithmic bound at
total variation distance `1/4`, including at the clique-number threshold. -/
theorem wsk_mixingTime_chordal {q : ℕ} (hG : G.IsChordal) (hq : 2 ≤ q)
    (hclique : G.cliqueNum ≤ q) :
    let _ : Nonempty (G.Coloring (Fin q)) := chordal_colorable_of_cliqueNum_le hG hclique
    (wskMarkovChain G (C := Fin q) (by simpa only [Fintype.card_fin] using hq)).mixingTime
      (uniformOfFintype (G.Coloring (Fin q))) (1 / 4) ≤
        chordalMixingTimeBound (Fintype.card V) q := by
  let : Nonempty (G.Coloring (Fin q)) := chordal_colorable_of_cliqueNum_le hG hclique
  by_cases he : q = 2
  · subst q
    simpa only [chordalMixingTimeBound, chordalMixingTimeBoundWith, ite_true] using
      wsk_mixingTime_le_one_of_two (G := G)
  · have hq' : 3 ≤ q := by omega
    have hc : 3 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq'
    simpa only [chordalMixingTimeBound, chordalMixingTimeBoundWith, he, ite_false,
      Fintype.card_fin, one_mul] using
      wsk_mixingTime_le hc (acte_chordal hG hq')

/-- Theorem 1.8 with the strict total variation threshold of Section 2.3. -/
theorem wsk_strictMixingTime_chordal {q : ℕ} (hG : G.IsChordal) (hq : 2 ≤ q)
    (hclique : G.cliqueNum ≤ q) :
    let _ : Nonempty (G.Coloring (Fin q)) := chordal_colorable_of_cliqueNum_le hG hclique
    strictMixingTime (wskMarkovChain G (C := Fin q) (by simpa only [Fintype.card_fin] using hq))
      (uniformOfFintype (G.Coloring (Fin q))) (1 / 4) ≤
        chordalStrictMixingTimeBound (Fintype.card V) q := by
  let : Nonempty (G.Coloring (Fin q)) := chordal_colorable_of_cliqueNum_le hG hclique
  by_cases he : q = 2
  · subst q
    simpa only [chordalStrictMixingTimeBound, chordalMixingTimeBoundWith, ite_true] using
      wsk_strictMixingTime_le_one_of_two (G := G)
  · have hq' : 3 ≤ q := by omega
    have hc : 3 ≤ Fintype.card (Fin q) := by simpa only [Fintype.card_fin] using hq'
    simpa only [chordalStrictMixingTimeBound, chordalMixingTimeBoundWith, he, ite_false,
      Fintype.card_fin, one_mul] using
      wsk_strictMixingTime_le hc (acte_chordal hG hq')

omit [Fintype V] in
private theorem tree_cliqueNum_le_two (hT : G.IsTree) : G.cliqueNum ≤ 2 := by
  have h : G.Colorable 2 := hT.isAcyclic.isBipartite
  exact_mod_cast G.cliqueNum_le_chromaticNumber.trans h.chromaticNumber_le

/-- Corollary 1.9. The bound for proper vertex colorings of a tree. -/
theorem wsk_mixingTime_tree {q : ℕ} (hT : G.IsTree) (hq : 2 ≤ q) :
    let _ : Nonempty (G.Coloring (Fin q)) := hT.isAcyclic.isBipartite.mono hq
    (wskMarkovChain G (C := Fin q) (by simpa only [Fintype.card_fin] using hq)).mixingTime
      (uniformOfFintype (G.Coloring (Fin q))) (1 / 4) ≤
        chordalMixingTimeBound (Fintype.card V) q :=
  wsk_mixingTime_chordal hT.isAcyclic.isChordal hq ((tree_cliqueNum_le_two hT).trans hq)

/-- Corollary 1.9 with the strict total variation threshold of Section 2.3. -/
theorem wsk_strictMixingTime_tree {q : ℕ} (hT : G.IsTree) (hq : 2 ≤ q) :
    let _ : Nonempty (G.Coloring (Fin q)) := hT.isAcyclic.isBipartite.mono hq
    strictMixingTime (wskMarkovChain G (C := Fin q) (by simpa only [Fintype.card_fin] using hq))
      (uniformOfFintype (G.Coloring (Fin q))) (1 / 4) ≤
        chordalStrictMixingTimeBound (Fintype.card V) q :=
  wsk_strictMixingTime_chordal hT.isAcyclic.isChordal hq
    ((tree_cliqueNum_le_two hT).trans hq)

/-- Corollary 1.10. Proper edge colorings of a tree are proper colorings of its line graph. -/
theorem wsk_mixingTime_tree_edge [DecidableRel G.Adj] [Fintype G.edgeSet] {q : ℕ}
    (hT : G.IsTree) (hq : 2 ≤ q) (hmax : G.maxDegree ≤ q) :
    let _ : Nonempty (G.lineGraph.Coloring (Fin q)) :=
      chordal_colorable_of_cliqueNum_le hT.isChordal_lineGraph
        (hT.cliqueNum_lineGraph.trans_le hmax)
    (wskMarkovChain G.lineGraph (C := Fin q)
      (by simpa only [Fintype.card_fin] using hq)).mixingTime
      (uniformOfFintype (G.lineGraph.Coloring (Fin q))) (1 / 4) ≤
        chordalMixingTimeBound (Fintype.card V) q := by
  let : Nonempty (G.lineGraph.Coloring (Fin q)) :=
    chordal_colorable_of_cliqueNum_le hT.isChordal_lineGraph
      (hT.cliqueNum_lineGraph.trans_le hmax)
  have hcard : Fintype.card G.edgeSet ≤ Fintype.card V := by
    rw [← Set.toFinset_card]
    exact Nat.le_of_lt (Nat.lt_of_succ_le hT.card_edgeFinset.le)
  exact (wsk_mixingTime_chordal hT.isChordal_lineGraph hq
    (hT.cliqueNum_lineGraph.trans_le hmax)).trans (chordalMixingTimeBound_mono_vertices q hq hcard)

/-- Corollary 1.10 with the strict total variation threshold of Section 2.3. -/
theorem wsk_strictMixingTime_tree_edge [DecidableRel G.Adj] [Fintype G.edgeSet] {q : ℕ}
    (hT : G.IsTree) (hq : 2 ≤ q) (hmax : G.maxDegree ≤ q) :
    let _ : Nonempty (G.lineGraph.Coloring (Fin q)) :=
      chordal_colorable_of_cliqueNum_le hT.isChordal_lineGraph
        (hT.cliqueNum_lineGraph.trans_le hmax)
    strictMixingTime (wskMarkovChain G.lineGraph (C := Fin q)
      (by simpa only [Fintype.card_fin] using hq))
      (uniformOfFintype (G.lineGraph.Coloring (Fin q))) (1 / 4) ≤
        chordalStrictMixingTimeBound (Fintype.card V) q := by
  let : Nonempty (G.lineGraph.Coloring (Fin q)) :=
    chordal_colorable_of_cliqueNum_le hT.isChordal_lineGraph
      (hT.cliqueNum_lineGraph.trans_le hmax)
  have hcard : Fintype.card G.edgeSet ≤ Fintype.card V := by
    rw [← Set.toFinset_card]
    exact Nat.le_of_lt (Nat.lt_of_succ_le hT.card_edgeFinset.le)
  exact (wsk_strictMixingTime_chordal hT.isChordal_lineGraph hq
    (hT.cliqueNum_lineGraph.trans_le hmax)).trans
    (chordalMixingTimeBoundWith_mono_vertices (by norm_num) q hq hcard)

end

end Papers.arxiv_2607_10119
