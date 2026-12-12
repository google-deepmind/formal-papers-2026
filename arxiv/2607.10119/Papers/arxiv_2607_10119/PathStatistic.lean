module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2607_10119.Coloring
public import Papers.arxiv_2607_10119.Entropy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mean of the edge-color statistic

Under the uniform proper coloring law, color permutations show that every unordered pair
of colors is equally likely on a fixed edge. This gives the stationary mean in Section 5.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability.PMF
open scoped BigOperators

variable {V C : Type*} {G : SimpleGraph V} [DecidableEq C]

/-- The unordered pair of colors at the endpoints of an edge. -/
@[expose] def edgeColorPair (σ : G.Coloring C) {v w : V} (hvw : G.Adj v w) : WSKColorPair C :=
  ⟨{σ v, σ w}, Finset.card_pair (σ.valid hvw)⟩

@[simp] theorem edgeColorPair_val (σ : G.Coloring C) {v w : V} (hvw : G.Adj v w) :
    (edgeColorPair σ hvw).val = {σ v, σ w} := rfl

private theorem edgeColorPair_recolor_val (e : Equiv.Perm C) (σ : G.Coloring C)
    {v w : V} (hvw : G.Adj v w) :
    (edgeColorPair (G.recolorOfEquiv e σ) hvw).val =
      (edgeColorPair σ hvw).val.map e.toEmbedding := by
  change ({e (σ v), e (σ w)} : Finset C) = ({σ v, σ w} : Finset C).map e.toEmbedding
  simp

variable [Fintype V] [Fintype C] [Nonempty (G.Coloring C)]

private theorem expectation_edgeColorPair_eq {v w : V} (hvw : G.Adj v w)
    (S T : WSKColorPair C) :
    expectation (uniformOfFintype (G.Coloring C)) (fun σ ↦ if edgeColorPair σ hvw = S then 1
      else 0) =
    expectation (uniformOfFintype (G.Coloring C)) (fun σ ↦ if edgeColorPair σ hvw = T then 1
      else 0) := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq S.val T.val (S.property.trans T.property.symm)
  have h := expectation_map_equiv (uniformOfFintype (G.Coloring C)) (G.recolorOfEquiv e)
    (fun σ ↦ if edgeColorPair σ hvw = T then 1 else 0)
  rw [uniformOfFintype_map_equiv] at h
  rw [h]
  congr 1
  funext σ
  have hiff : edgeColorPair (G.recolorOfEquiv e σ) hvw = T ↔ edgeColorPair σ hvw = S := by
    rw [← Subtype.val_inj, ← Subtype.val_inj, edgeColorPair_recolor_val, ← he]
    exact (Finset.map_injective e.toEmbedding).eq_iff
  simp only [hiff]

/-- A fixed edge in a uniform proper coloring has each unordered color pair with
probability `1 / (q.choose 2)`, where `q` is the number of colors. -/
theorem expectation_uniform_edgeColorPair {v w : V} (hvw : G.Adj v w) (S : WSKColorPair C) :
    expectation (uniformOfFintype (G.Coloring C))
        (fun σ ↦ if edgeColorPair σ hvw = S then 1 else 0) =
      1 / ((Fintype.card C).choose 2 : ℝ) := by
  classical
  let : Fintype (WSKColorPair C) := Fintype.ofFinite _
  let μ := uniformOfFintype (G.Coloring C)
  let m (T : WSKColorPair C) := expectation μ (fun σ ↦ if edgeColorPair σ hvw = T then 1 else 0)
  have hm (T : WSKColorPair C) : m T = m S := expectation_edgeColorPair_eq hvw T S
  have hsum : ∑ T, m T = 1 := by
    simp only [m, expectation]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    exact sum_pmf_toReal μ
  let e : WSKColorPair C ≃ (Finset.univ : Finset C).powersetCard 2 :=
    Equiv.subtypeEquivRight fun T ↦ (Finset.mem_powersetCard.trans (by simp)).symm
  have hc : Fintype.card (WSKColorPair C) = (Fintype.card C).choose 2 := by
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  have hq : 2 ≤ Fintype.card C := by rw [← Finset.card_univ, ← S.property]; exact S.val.card_le_univ
  have hq' : (0 : ℝ) < ((Fintype.card C).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hq
  simp only [hm, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at hsum
  change m S = _
  apply (eq_div_iff hq'.ne').mpr
  rw [mul_comm]
  exact hsum

section Path

variable {n : ℕ}

omit [DecidableEq C] in
/-- Every path has a proper coloring when at least two colors are available. -/
theorem pathColoring_nonempty (m : ℕ) (hq : 2 ≤ Fintype.card C) :
    Nonempty ((pathGraph m).Coloring C) :=
  ⟨(pathGraph m).recolorOfCardLE (by simpa using hq) (pathGraph.bicoloring m)⟩

/-- The proportion of path edges whose endpoint colors form the specified pair. The path
has `n + 2` vertices and `n + 1` edges. -/
@[expose] noncomputable def pathEdgeColorFrequency (S : WSKColorPair C)
    (σ : (pathGraph (n + 2)).Coloring C) : ℝ :=
  (∑ i : Fin (n + 1), if edgeColorPair σ (v := i.castSucc) (w := i.succ)
    (pathGraph_adj.mpr (Or.inl rfl)) = S then 1 else 0) / (n + 1)

/-- The initial coloring in Section 5, alternating between two distinct colors. -/
def pathAlternatingColoring (n : ℕ) (a b : C) (hab : a ≠ b) : (pathGraph (n + 2)).Coloring C :=
  (pathGraph (n + 2)).recolorOfEmbedding
    ⟨fun x ↦ cond x a b, by intro x y h; cases x <;> cases y <;> simp_all⟩
    (pathGraph.bicoloring (n + 2))

omit [Fintype C] in
/-- The color pair is the same on every edge of the alternating initial coloring. -/
theorem edgeColorPair_pathAlternatingColoring (a b : C) (hab : a ≠ b) (i : Fin (n + 1)) :
    edgeColorPair (pathAlternatingColoring n a b hab) (v := i.castSucc) (w := i.succ)
      (pathGraph_adj.mpr (Or.inl rfl)) = ⟨{a, b}, Finset.card_pair hab⟩ := by
  apply Subtype.ext
  let σ := pathGraph.bicoloring (n + 2)
  change ({cond (σ i.castSucc) a b, cond (σ i.succ) a b} : Finset C) = {a, b}
  have hne := σ.valid (pathGraph_adj.mpr (Or.inl rfl) : (pathGraph (n + 2)).Adj i.castSucc i.succ)
  generalize σ i.castSucc = x at hne ⊢
  generalize σ i.succ = y at hne ⊢
  cases x <;> cases y <;> simp_all [Finset.pair_comm]

omit [Fintype C] in
/-- At the alternating initial state, every edge has the selected color pair. -/
theorem pathEdgeColorFrequency_pathAlternatingColoring (a b : C) (hab : a ≠ b)
    (S : WSKColorPair C) :
    pathEdgeColorFrequency S (pathAlternatingColoring n a b hab) =
      if (⟨{a, b}, Finset.card_pair hab⟩ : WSKColorPair C) = S then 1 else 0 := by
  simp only [pathEdgeColorFrequency, edgeColorPair_pathAlternatingColoring]
  split <;> simp [show (n : ℝ) + 1 ≠ 0 by positivity]

/-- The expected proportion of edges with a given unordered color pair in a uniform proper
coloring of a path with at least two vertices. -/
theorem expectation_uniform_pathEdgeColorFrequency [Nonempty ((pathGraph (n + 2)).Coloring C)]
    (S : WSKColorPair C) :
    expectation (uniformOfFintype ((pathGraph (n + 2)).Coloring C)) (pathEdgeColorFrequency S) =
      1 / ((Fintype.card C).choose 2 : ℝ) := by
  let μ := uniformOfFintype ((pathGraph (n + 2)).Coloring C)
  let z (i : Fin (n + 1)) (σ : (pathGraph (n + 2)).Coloring C) : ℝ :=
    if edgeColorPair σ (v := i.castSucc) (w := i.succ) (pathGraph_adj.mpr (Or.inl rfl)) = S then 1
      else 0
  have he (i : Fin (n + 1)) : expectation μ (z i) = 1 / ((Fintype.card C).choose 2 : ℝ) :=
    expectation_uniform_edgeColorPair (pathGraph_adj.mpr (Or.inl rfl)) S
  calc
    _ = (∑ i : Fin (n + 1), expectation μ (z i)) / (n + 1) := by
      simp only [pathEdgeColorFrequency, expectation, ← mul_div_assoc, ← Finset.sum_div,
        Finset.mul_sum, z, μ]
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp

end Path

end

end Papers.arxiv_2607_10119
