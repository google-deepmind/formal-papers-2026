/-
Copyright 2026 Duo-Lei Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Duo-Lei Wang, Anti-Ramsey Numbers of Linear Forests with Even-Order Paths,
arXiv:2612.35802v1, https://arxiv.org/abs/2612.35802v1
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/.
Graph-level interface to the author's companion Lean formalization in the Formal Papers package.
https://github.com/linmuidanya/even-forest-lean/tree/9a969f527ebd725c7401e3369b31a91b4520e416
-/

public import PaperLib.Combinatorics.EdgeColoring.ColorSaturation
public import Papers.arxiv_2612_35802.PathUnion

/-!
# Maximum avoiding count on the complete graph

The pattern and host are Mathlib simple graphs. PaperLib tests injectivity of the
edge labeling pulled back along a non-induced copy. The bridge below identifies
each edge in that exact image, in both directions.
-/

@[expose] public section

namespace Papers.arxiv_2612_35802

variable {n : ℕ} {F : List ℕ} {V : Type*}

/-- Every vertex injection into a complete graph is an injective graph homomorphism. -/
def toHost {H : SimpleGraph V} (f : V → Fin n) (hf : Function.Injective f) :
    H.Copy (host n) :=
  ⟨⟨f, fun {_ _} h => (SimpleGraph.top_adj _ _).mpr (hf.ne h.ne)⟩, hf⟩

/-- Pull a host labeling back to increasing pairs without changing any color. -/
def readColors (c : (host n).EdgeLabeling ℕ) : Coloring n :=
  fun e => c (asEdge e)

theorem readColors_surjective : Function.Surjective (readColors (n := n)) := by
  intro c
  refine ⟨fun e => c ((edgeEquiv n).symm e), ?_⟩
  funext e
  exact congrArg c ((edgeEquiv n).symm_apply_apply e)

theorem color_count_eq (c : (host n).EdgeLabeling ℕ) :
    UsesColors (readColors c) = c.colorFinset.card := by
  unfold UsesColors
  rw [← List.toFinset_card_of_nodup (distinctErase _)]
  congr 1
  ext i
  rw [List.mem_toFinset, List.mem_eraseDups, List.mem_map,
    SimpleGraph.EdgeLabeling.mem_colorFinset_iff_exists]
  constructor
  · rintro ⟨e, _, he⟩
    exact ⟨asEdge e, he⟩
  · rintro ⟨e, he⟩
    obtain ⟨a, rfl⟩ := asEdge_surjective e
    exact ⟨a, allEdges a, he⟩

theorem rows_copy_image (d : (pathUnion F).Copy (host n)) (e : Edge n) :
    e ∈ (rows F d).flatMap pathEdges ↔ ∃ a, d.mapEdgeSet a = asEdge e := by
  rw [rows_edge_iff]
  constructor
  · rintro ⟨i, j, ha, he⟩
    exact ⟨⟨s(i, j), ha⟩, Subtype.ext he.symm⟩
  · rintro ⟨⟨a, ha⟩, he⟩
    induction a using Sym2.inductionOn with
    | mk i j => exact ⟨i, j, ha, congrArg Subtype.val he.symm⟩

theorem rows_rainbow (d : (pathUnion F).Copy (host n)) (c : (host n).EdgeLabeling ℕ) :
    Function.Injective (c.pullback d.toHom) ↔
      (((rows F d).flatMap pathEdges).map (readColors c)).Nodup := by
  constructor
  · intro hd
    apply mappedDistinct (copyDistinct ((rows_nodup F d).mpr d.injective))
    intro e he e' he' h
    obtain ⟨a, ha⟩ := (rows_copy_image d e).mp he
    obtain ⟨b, hb⟩ := (rows_copy_image d e').mp he'
    change c (asEdge e) = c (asEdge e') at h
    rw [← ha, ← hb] at h
    have hab : a = b := hd h
    exact asEdge_injective (ha.symm.trans ((congrArg d.mapEdgeSet hab).trans hb))
  · intro hd a b h
    obtain ⟨e, he⟩ := asEdge_surjective (d.mapEdgeSet a)
    obtain ⟨e', he'⟩ := asEdge_surjective (d.mapEdgeSet b)
    have hi := (rows_copy_image d e).mpr ⟨a, he.symm⟩
    have hj := (rows_copy_image d e').mpr ⟨b, he'.symm⟩
    change c (d.mapEdgeSet a) = c (d.mapEdgeSet b) at h
    rw [← he, ← he'] at h
    exact d.mapEdgeSet.injective
      (he.symm.trans ((congrArg asEdge (injectList hd hi hj h)).trans he'))

/-- Equivalence of the two notions of a rainbow copy, with no restriction on the orders. -/
theorem rainbow_iff (c : (host n).EdgeLabeling ℕ) (F : List ℕ) :
    c.HasRainbowSubgraph (pathUnion F) ↔ HasRainbowCopy (readColors c) F := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨rows F d, ⟨rows_lengths F d, (rows_nodup F d).mpr d.injective⟩,
      (rows_rainbow d c).mp h⟩
  · rintro ⟨ps, ⟨hs, hd⟩, h⟩
    obtain ⟨f, rfl⟩ := rows_of_orders hs
    let d := toHost (H := pathUnion F) f ((rows_nodup F f).mp hd)
    exact ⟨d, (rows_rainbow d c).mpr h⟩

/-- Counts actually attained by edge labelings of the complete graph avoiding a rainbow H. -/
def avoidingCounts (n : ℕ) (H : SimpleGraph V) : Set ℕ :=
  {q | ∃ c : (host n).EdgeLabeling ℕ, ¬c.HasRainbowSubgraph H ∧ c.colorFinset.card = q}

/-- The maximum avoiding count, extended by zero when no avoiding labeling exists. -/
noncomputable def AR (n : ℕ) (H : SimpleGraph V) : ℕ := sSup (avoidingCounts n H)

theorem counts_bounded (n : ℕ) (H : SimpleGraph V) : BddAbove (avoidingCounts n H) := by
  refine ⟨(host n).edgeFinset.card, ?_⟩
  rintro _ ⟨c, _, rfl⟩
  exact c.card_colorFinset_le_card_edgeFinset

/-- Any palette can be renamed with natural numbers on its finite set of used labels. -/
theorem count_mem {K : Type*} [DecidableEq K] {H : SimpleGraph V}
    (c : (host n).EdgeLabeling K) (h : ¬c.HasRainbowSubgraph H) :
    c.colorFinset.card ∈ avoidingCounts n H := by
  obtain ⟨g, hi, hc, _⟩ := c.exists_compRight_nat
  exact ⟨c.compRight g, fun hx => h ((c.hasRainbowSubgraph_iff_exists_nat H).mpr
    ⟨g, hi, hc, hx⟩), hc⟩

theorem count_iff {q : ℕ} :
    q ∈ avoidingCounts n (pathUnion F) ↔ ∃ c : Coloring n, avoids c F ∧ UsesColors c = q := by
  constructor
  · rintro ⟨c, h, rfl⟩
    exact ⟨readColors c, mt (rainbow_iff c F).mpr h, color_count_eq c⟩
  · rintro ⟨c, h, rfl⟩
    obtain ⟨d, rfl⟩ := readColors_surjective c
    exact ⟨d, mt (rainbow_iff d F).mp h, (color_count_eq d).symm⟩

/-- The finite scan and the graph-theoretic maximum agree for every list of orders. -/
theorem ar_eq (n : ℕ) (F : List ℕ) : AR n (pathUnion F) = antiRamsey n F := by
  apply le_antisymm
  · apply csSup_le'
    intro q hq
    obtain ⟨c, h, rfl⟩ := count_iff.mp hq
    exact arWitness h
  · apply arBound.mpr
    intro c h
    exact le_csSup (counts_bounded _ _) (count_iff.mpr ⟨c, h, rfl⟩)

end Papers.arxiv_2612_35802
