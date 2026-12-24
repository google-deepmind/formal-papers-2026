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

public import Papers.arxiv_2612_35802.Carrier

/-!
# The component test and invariance under graph isomorphism

An edge forms an entire component precisely when neither endpoint has any other
neighbor. This test is intrinsic to the pattern, before choosing a host coloring.
-/

@[expose] public section

namespace Papers.arxiv_2612_35802

open scoped SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

/-- Two adjacent vertices that have no further neighbors form a whole component. -/
def HasIsolatedEdge (G : SimpleGraph V) : Prop :=
  ∃ x y, G.Adj x y ∧ (∀ z, G.Adj x z → z = y) ∧ (∀ z, G.Adj y z → z = x)

/-- A disjoint union of at least two paths of positive even orders, up to isomorphism. -/
def EvenPathForest (G : SimpleGraph V) : Prop :=
  ∃ F : List ℕ, 2 ≤ F.length ∧ (∀ k ∈ F, 0 < k ∧ Even k) ∧ Nonempty (G ≃g pathUnion F)

theorem isolated_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    HasIsolatedEdge (G.sum H) ↔ HasIsolatedEdge G ∨ HasIsolatedEdge H := by
  constructor
  · rintro ⟨x, y, ha, hx, hy⟩
    rcases x with x | x <;> rcases y with y | y
    · exact .inl ⟨x, y, SimpleGraph.sum_adj_inl.mp ha,
        fun z h => Sum.inl.inj (hx _ (SimpleGraph.sum_adj_inl.mpr h)),
        fun z h => Sum.inl.inj (hy _ (SimpleGraph.sum_adj_inl.mpr h))⟩
    · simp at ha
    · simp at ha
    · exact .inr ⟨x, y, SimpleGraph.sum_adj_inr.mp ha,
        fun z h => Sum.inr.inj (hx _ (SimpleGraph.sum_adj_inr.mpr h)),
        fun z h => Sum.inr.inj (hy _ (SimpleGraph.sum_adj_inr.mpr h))⟩
  · rintro (⟨x, y, ha, hx, hy⟩ | ⟨x, y, ha, hx, hy⟩)
    · refine ⟨.inl x, .inl y, SimpleGraph.sum_adj_inl.mpr ha, ?_, ?_⟩
      · rintro (z | z) h
        · exact congrArg Sum.inl (hx _ (SimpleGraph.sum_adj_inl.mp h))
        · simp at h
      · rintro (z | z) h
        · exact congrArg Sum.inl (hy _ (SimpleGraph.sum_adj_inl.mp h))
        · simp at h
    · refine ⟨.inr x, .inr y, SimpleGraph.sum_adj_inr.mpr ha, ?_, ?_⟩
      · rintro (z | z) h
        · simp at h
        · exact congrArg Sum.inr (hx _ (SimpleGraph.sum_adj_inr.mp h))
      · rintro (z | z) h
        · simp at h
        · exact congrArg Sum.inr (hy _ (SimpleGraph.sum_adj_inr.mp h))

theorem isolated_path (k : ℕ) : HasIsolatedEdge (SimpleGraph.pathGraph k) ↔ k = 2 := by
  have step (x y : Fin k) (he : x.val + 1 = y.val)
      (hx : ∀ z, (SimpleGraph.pathGraph k).Adj x z → z = y)
      (hy : ∀ z, (SimpleGraph.pathGraph k).Adj y z → z = x) : k = 2 := by
    have hz : x.val = 0 := by
      by_contra h
      have hh := hx ⟨x.val - 1, by omega⟩ (SimpleGraph.pathGraph_adj.mpr
        (Or.inr (show x.val - 1 + 1 = x.val by omega)))
      have : x.val - 1 = y.val := congrArg Fin.val hh
      omega
    by_contra h
    have hh := hy ⟨y.val + 1, by omega⟩ (SimpleGraph.pathGraph_adj.mpr (.inl rfl))
    have : y.val + 1 = x.val := congrArg Fin.val hh
    omega
  constructor
  · rintro ⟨x, y, h, hx, hy⟩
    rcases SimpleGraph.pathGraph_adj.mp h with e | e
    · exact step x y e hx hy
    · exact step y x e hy hx
  · rintro rfl
    refine ⟨0, 1, SimpleGraph.pathGraph_adj.mpr (.inl rfl), ?_, ?_⟩
    · intro z hz
      have := hz.ne
      omega
    · intro z hz
      have := hz.ne
      omega

/-- The test looks for an actual two-vertex component, even among repeated orders. -/
theorem isolated_iff (F : List ℕ) : HasIsolatedEdge (pathUnion F) ↔ 2 ∈ F := by
  induction F with
  | nil =>
    constructor
    · rintro ⟨x, _⟩
      change Empty at x
      cases x
    · exact fun h => (List.not_mem_nil h).elim
  | cons k F ih =>
    change HasIsolatedEdge ((SimpleGraph.pathGraph k).sum (pathUnion F)) ↔ 2 ∈ k :: F
    rw [isolated_sum, isolated_path, ih, List.mem_cons, eq_comm (a := k)]

theorem isolated_map (e : G ≃g H) (h : HasIsolatedEdge G) : HasIsolatedEdge H := by
  obtain ⟨x, y, h, hx, hy⟩ := h
  refine ⟨e x, e y, e.map_adj_iff.mpr h, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, rfl⟩ := e.surjective z
    exact congrArg e (hx w (e.map_adj_iff.mp hz))
  · intro z hz
    obtain ⟨w, rfl⟩ := e.surjective z
    exact congrArg e (hy w (e.map_adj_iff.mp hz))

theorem isolated_congr (e : G ≃g H) : HasIsolatedEdge G ↔ HasIsolatedEdge H :=
  ⟨isolated_map e, isolated_map e.symm⟩

/-- A rainbow copy restricts to a rainbow copy along every injective graph homomorphism. -/
theorem rainbow_of_copy {K : Type*} {c : (host n).EdgeLabeling K}
    (a : G.Copy H) (h : c.HasRainbowSubgraph H) : c.HasRainbowSubgraph G := by
  obtain ⟨d, hd⟩ := h
  have comp (e : G.edgeSet) :
      (d.comp a).mapEdgeSet e = d.mapEdgeSet (a.mapEdgeSet e) := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | mk x y => rfl
  refine ⟨d.comp a, ?_⟩
  intro e e' he
  change c ((d.comp a).mapEdgeSet e) = c ((d.comp a).mapEdgeSet e') at he
  rw [comp, comp] at he
  exact a.mapEdgeSet.injective (hd he)

theorem counts_congr (n : ℕ) (e : G ≃g H) : avoidingCounts n G = avoidingCounts n H := by
  ext q
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, fun h => hc (rainbow_of_copy e.toCopy h), rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, fun h => hc (rainbow_of_copy e.symm.toCopy h), rfl⟩

theorem ar_congr (n : ℕ) (e : G ≃g H) : AR n G = AR n H :=
  congrArg sSup (counts_congr n e)

theorem pattern_order {F : List ℕ} (e : G ≃g pathUnion F) : Nat.card V = F.sum := by
  rw [Nat.card_congr (e.toEquiv.trans (pathVertexEquiv F)), Nat.card_fin]

end Papers.arxiv_2612_35802
