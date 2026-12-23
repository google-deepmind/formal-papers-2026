/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.ExponentialShifts
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Geometry of exponential-shift two-coloring

The deterministic clustering, parity coloring, adjacent-root gap, and deletion comparisons
used in §4.2.1 of arXiv:2609.32357v1.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

namespace ShiftColoring

open SimpleGraph Set

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Vertices in the connected component of the vertex being colored. -/
def candidates (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun r ↦ G.Reachable r v)

@[simp]
theorem mem_candidates {v r : V} : r ∈ candidates G v ↔ G.Reachable r v := by
  classical
  simp [candidates]

theorem candidates_nonempty (v : V) : (candidates G v).Nonempty :=
  ⟨v, (mem_candidates G).mpr (Reachable.refl _)⟩

/-- The root's shift minus its graph distance from the target. The root is used only
within the target's connected component. -/
@[expose] def score (δ : V → ℝ) (v r : V) : ℝ :=
  δ r - G.dist r v

/-- The best shifted score available to a vertex. -/
@[expose] def bestScore (δ : V → ℝ) (v : V) : ℝ :=
  (candidates G v).sup' (candidates_nonempty G v) (score G δ v)

theorem score_le_bestScore (δ : V → ℝ) {v r : V} (hr : G.Reachable r v) :
    score G δ v r ≤ bestScore G δ v :=
  Finset.le_sup' _ ((mem_candidates G).mpr hr)

/-- The vertices that attain the highest score. -/
def leaders (δ : V → ℝ) (v : V) : Finset V := by
  classical
  exact (candidates G v).filter (fun r ↦ score G δ v r = bestScore G δ v)

theorem mem_leaders (δ : V → ℝ) {v r : V} :
    r ∈ leaders G δ v ↔ G.Reachable r v ∧ score G δ v r = bestScore G δ v := by
  classical
  simp [leaders]

theorem leaders_nonempty (δ : V → ℝ) (v : V) : (leaders G δ v).Nonempty := by
  obtain ⟨r, hr, heq⟩ := Finset.exists_mem_eq_sup' (candidates_nonempty G v) (score G δ v)
  exact ⟨r, (mem_leaders G δ).mpr ⟨(mem_candidates G).mp hr, heq.symm⟩⟩

/-- The score-maximizing root, with least rank used to break ties. -/
def root (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ) (v : V) : V := by
  classical
  exact ord.symm (((leaders G δ v).image ord).min'
    ((leaders_nonempty G δ v).image ord))

theorem root_mem_leaders (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ) (v : V) :
    root G ord δ v ∈ leaders G δ v := by
  classical
  obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp
    (Finset.min'_mem ((leaders G δ v).image ord) ((leaders_nonempty G δ v).image ord))
  rw [root, ← heq, ord.symm_apply_apply]
  exact hr

theorem root_reachable (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ) (v : V) :
    G.Reachable (root G ord δ v) v :=
  ((mem_leaders G δ).mp (root_mem_leaders G ord δ v)).1

theorem score_root (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ) (v : V) :
    score G δ v (root G ord δ v) = bestScore G δ v :=
  ((mem_leaders G δ).mp (root_mem_leaders G ord δ v)).2

theorem rank_root_le (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ) {v r : V}
    (hr : r ∈ leaders G δ v) : ord (root G ord δ v) ≤ ord r := by
  classical
  rw [root, ord.apply_symm_apply]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem ord hr)

/-- The cluster color is the parity of the distance to its root. -/
@[expose] def color (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ) (v : V) : Bool :=
  decide (G.dist (root G ord δ v) v % 2 = 1)

omit [Fintype V] in
private theorem walk_even_iff {u v : V} (p : G.Walk u v)
    (f : V → Bool) (hf : ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v) :
    p.length % 2 = 0 ↔ f u = f v := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h := hf hab
    rw [Walk.length_cons]
    cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
      simp only [ha, hb, hc, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
        ne_eq, not_true_eq_false, iff_true, iff_false] at ih h ⊢ <;> omega

/-- Edges within a single cluster receive opposite colors on a bipartite graph. -/
theorem color_ne_of_same_root (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ)
    (f : V → Bool) (hf : ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v)
    {u v : V} (ha : G.Adj u v) (hroot : root G ord δ u = root G ord δ v) :
    color G ord δ u ≠ color G ord δ v := by
  let r := root G ord δ u
  obtain ⟨p, hp⟩ := (root_reachable G ord δ u).exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (root_reachable G ord δ v).exists_walk_length_eq_dist
  have hu := walk_even_iff G p f hf
  have hv := walk_even_iff G q f hf
  rw [hp] at hu
  rw [hq, ← hroot] at hv
  intro he
  have heven : G.dist r u % 2 = 0 ↔ G.dist r v % 2 = 0 := by
    rw [color, color, ← hroot] at he
    have hone := decide_eq_decide.mp he
    change (G.dist r u % 2 = 1 ↔ G.dist r v % 2 = 1) at hone
    omega
  have hsame : f r = f u ↔ f r = f v := hu.symm.trans (heven.trans hv)
  apply hf ha
  cases hru : f r <;> cases hfu : f u <;> cases hfv : f v <;>
    simp [hru, hfu, hfv] at hsame ⊢

/-- The offset of a candidate when comparing the clusters of two adjacent vertices. -/
@[expose] def pairDistance (u v r : V) : ℝ :=
  ((min (G.dist r u) (G.dist r v) : ℕ) : ℝ)

omit [Fintype V] in
private theorem adjacent_distance_le {u v : V} (ha : G.Adj u v) (r : V) :
    G.dist r u ≤ G.dist r v + 1 := by
  have ht := ha.symm.reachable.dist_triangle_right r
  rw [dist_eq_one_iff_adj.mpr ha.symm] at ht
  exact ht

private theorem pairScore_le_root_add_one (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ)
    {u v k : V} (ha : G.Adj u v) (hk : G.Reachable k u) :
    δ k - pairDistance G u v k ≤ δ (root G ord δ u) - pairDistance G u v (root G ord δ u) + 1 :=
  calc
    _ ≤ score G δ u k + 1 := by
      have hdist : (G.dist k u : ℝ) ≤ (G.dist k v : ℝ) + 1 := by
        exact_mod_cast adjacent_distance_le G ha k
      by_cases h : G.dist k u ≤ G.dist k v
      · simp only [pairDistance, min_eq_left h, score]
        linarith
      · simp only [pairDistance, min_eq_right (le_of_not_ge h), score]
        linarith
    _ ≤ score G δ u (root G ord δ u) + 1 := by
      rw [score_root]
      exact add_le_add_left (score_le_bestScore G δ hk) 1
    _ ≤ _ := by
      have hmin : pairDistance G u v (root G ord δ u) ≤ G.dist (root G ord δ u) u :=
        Nat.cast_le.mpr (min_le_left _ _)
      simp only [score]
      linarith

/-- Different roots at the endpoints force a top-two gap of at most one. -/
theorem smallShiftGap_of_root_ne (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ)
    {u v : V} (ha : G.Adj u v) (hroot : root G ord δ u ≠ root G ord δ v) :
    (fun i : candidates G u ↦ δ i) ∈
      smallShiftGap (fun i : candidates G u ↦ pairDistance G u v i) 1 := by
  let a : candidates G u := ⟨root G ord δ u, (mem_candidates G).mpr
    (root_reachable G ord δ u)⟩
  let b : candidates G u := ⟨root G ord δ v, (mem_candidates G).mpr
    ((root_reachable G ord δ v).trans ha.symm.reachable)⟩
  have hab : a ≠ b := fun h ↦ hroot (congrArg Subtype.val h)
  let z : candidates G u → ℝ := fun i ↦ δ i - pairDistance G u v i
  let : Nonempty (candidates G u) := ⟨a⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have hmax (j) : z j ≤ z i := hi ▸ Finset.le_sup' z (Finset.mem_univ j)
  have hclosea : z i ≤ z a + 1 :=
    pairScore_le_root_add_one G ord δ ha ((mem_candidates G).mp i.property)
  have hcloseb : z i ≤ z b + 1 := by
    have h := pairScore_le_root_add_one G ord δ ha.symm
      (((mem_candidates G).mp i.property).trans ha.reachable)
    simpa only [z, b, pairDistance, min_comm] using h
  by_cases hia : i = a
  · exact ⟨i, b, hia ▸ hab, hmax, hcloseb⟩
  · exact ⟨i, a, hia, hmax, hclosea⟩

/-- Preserving the root's old shortest distance preserves the chosen root and color. -/
theorem color_eq_of_preserved_root_distance (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ)
    {H : SimpleGraph V} (hHG : H ≤ G) (v : V)
    (hreach : H.Reachable (root G ord δ v) v)
    (hdist : H.dist (root G ord δ v) v = G.dist (root G ord δ v) v) :
    color H ord δ v = color G ord δ v := by
  let a := root G ord δ v
  let b := root H ord δ v
  have hbH := root_reachable H ord δ v
  have hbG : G.Reachable b v := hbH.mono hHG
  have hba : score H δ v b = score G δ v a := by
    apply le_antisymm
    · calc
        score H δ v b ≤ score G δ v b := by
          have hbmono := hbH.dist_anti hHG
          have hbmonoR : (G.dist b v : ℝ) ≤ (H.dist b v : ℝ) := by exact_mod_cast hbmono
          simp only [score]
          linarith
        _ ≤ score G δ v a := by rw [score_root]; exact score_le_bestScore G δ hbG
    · change score G δ v a ≤ score H δ v b
      rw [show score G δ v a = score H δ v a by simp only [score, hdist, a], score_root]
      exact score_le_bestScore H δ hreach
  have hleaderH : a ∈ leaders H δ v := by
    apply (mem_leaders H δ).mpr
    refine ⟨hreach, ?_⟩
    calc
      score H δ v a = score G δ v a := by simp only [score, a, hdist]
      _ = score H δ v b := hba.symm
      _ = _ := score_root H ord δ v
  have hleaderG : b ∈ leaders G δ v := by
    apply (mem_leaders G δ).mpr
    refine ⟨hbG, le_antisymm (score_le_bestScore G δ hbG) ?_⟩
    rw [← score_root G ord δ v, ← hba]
    have hbmono := hbH.dist_anti hHG
    have hbmonoR : (G.dist b v : ℝ) ≤ (H.dist b v : ℝ) := by exact_mod_cast hbmono
    simp only [score]
    linarith
  have hr : b = a := ord.injective (le_antisymm (rank_root_le H ord δ hleaderH)
    (rank_root_le G ord δ hleaderG))
  simp only [color, show root H ord δ v = root G ord δ v from hr, hdist]

/-- If deleting an edge changes a color, that edge is on every old shortest path
from the chosen root to the target. -/
theorem mem_shortest_edges_of_color_ne (ord : V ≃ Fin (Fintype.card V)) (δ : V → ℝ)
    (v : V) (p : G.Walk (root G ord δ v) v) (hp : p.length = G.dist (root G ord δ v) v)
    (e : Sym2 V) (hchange : color (G.deleteEdges {e}) ord δ v ≠ color G ord δ v) :
    e ∈ p.edges := by
  classical
  by_contra hne
  let q := p.toDeleteEdge e hne
  have hd₁ := (G.deleteEdges {e}).dist_le q
  have hd₂ := q.reachable.dist_anti (G.deleteEdges_le {e})
  have hlen : q.length = p.length := Walk.length_transfer _ _
  exact hchange (color_eq_of_preserved_root_distance G ord δ (G.deleteEdges_le {e}) v
    q.reachable (le_antisymm (hd₁.trans (hlen.trans hp).le) hd₂))

end ShiftColoring

end

end

end Papers.arxiv_2609_32357
