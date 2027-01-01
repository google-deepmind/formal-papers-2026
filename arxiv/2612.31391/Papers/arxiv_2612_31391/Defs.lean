/-
Copyright (c) 2026 WEIWENLAN. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: WEIWENLAN
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, "Sharp Bounds for the Reduced
   Sigma Index of Trees", arXiv:2612.31391 (v1), https://arxiv.org/abs/2612.31391.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.Ring

/-!
# Definitions (Sections 1, 2 and 5 of the paper)

Graphs are finite simple graphs `G : SimpleGraph V` on a finite vertex type `V`; the order is
`n = Fintype.card V`, the number of edges is `m = #G.edgeFinset`, `d(v) = G.degree v` and the
maximum degree is `Δ = G.maxDegree`. All indices are integers.

* `irr G`, `sigma G`, `sigmaRed G`: the Albertson index (Eq. (1)), the Sigma index (Eq. (2)) and
  the reduced Sigma index (Eq. (3)), sums over the edges `uv ∈ E(G)`;
* `forgotten G`, `zagreb₁ G`, `zagreb₂ G`: the indices `F`, `M₁`, `M₂` of Section 2;
* `numLeaves G`: the number `n₁` of leaves (vertices of degree one);
* `IsPathGraph G`, `IsStarGraph G`: `G` is the path `P_n`, resp. the star `S_n`;
* `spiderGraph k`, `IsSpider G`: the spider `S_{k₁,…,k_r}` and the property of being a spider;
* `IsDoubleStar G`: a tree with exactly two vertices of degree at least two;
* `IsCaterpillar G`, `IsSpine G v`: caterpillars (Section 1) and the spine `v₁ ⋯ v_k` of
  Section 5.
-/

public section

namespace Papers.arxiv_2612_31391

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Eq. (1): the Albertson index `irr(G) = ∑_{uv ∈ E(G)} |d(u) - d(v)|`. -/
@[expose] def irr : ℤ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => |(G.degree u : ℤ) - G.degree v|, fun _ _ => abs_sub_comm _ _⟩ e

/-- Eq. (2): the Sigma index `σ(G) = ∑_{uv ∈ E(G)} (d(u) - d(v))²`. -/
@[expose] def sigma : ℤ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => ((G.degree u : ℤ) - G.degree v) ^ 2, fun _ _ => by dsimp only; ring⟩ e

/-- Eq. (3): the reduced Sigma index `σ_red(G) = ∑_{uv ∈ E(G)} [(d(u) - 1)² + (d(v) - 1)²]`. -/
@[expose] def sigmaRed : ℤ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => ((G.degree u : ℤ) - 1) ^ 2 + ((G.degree v : ℤ) - 1) ^ 2,
      fun _ _ => by dsimp only; ring⟩ e

/-- Section 2: the forgotten index `F(G) = ∑_v d(v)³`. -/
@[expose] def forgotten : ℤ := ∑ v, (G.degree v : ℤ) ^ 3

/-- Section 2: the first Zagreb index `M₁(G) = ∑_v d(v)²`. -/
@[expose] def zagreb₁ : ℤ := ∑ v, (G.degree v : ℤ) ^ 2

/-- Section 2: the second Zagreb index `M₂(G) = ∑_{uv ∈ E(G)} d(u) d(v)`. -/
@[expose] def zagreb₂ : ℤ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => (G.degree u : ℤ) * G.degree v, fun _ _ => mul_comm _ _⟩ e

/-- The number `n₁` of leaves (vertices of degree one). -/
@[expose] def numLeaves : ℕ := #{v | G.degree v = 1}

/-- `G` is (isomorphic to) the path `P_n` on `n = |V|` vertices. -/
@[expose] def IsPathGraph : Prop := Nonempty (G ≃g pathGraph (Fintype.card V))

/-- `G` is the star `S_n`: some centre `c` is adjacent to all other vertices and there are no
other edges. -/
@[expose] def IsStarGraph : Prop := ∃ c, G = starGraph c

/-- Adjacency of the spider `S_{k₁,…,k_r}`: the centre is `none`, and leg `i` consists of the
vertices `some ⟨i, 0⟩, …, some ⟨i, k_i - 1⟩`, a path starting at a neighbour of the centre. -/
@[expose] def spiderAdj {r : ℕ} (k : Fin r → ℕ) :
    Option (Σ i : Fin r, Fin (k i)) → Option (Σ i : Fin r, Fin (k i)) → Prop
  | none, none => False
  | none, some x => x.2.val = 0
  | some x, none => x.2.val = 0
  | some x, some y => x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)

/-- The spider `S_{k₁,…,k_r}`: `r` paths with `k₁, …, k_r` edges glued at a common end (the
centre `none`). -/
@[expose] def spiderGraph {r : ℕ} (k : Fin r → ℕ) :
    SimpleGraph (Option (Σ i : Fin r, Fin (k i))) where
  Adj := spiderAdj k
  symm := ⟨fun x y h => by
    rcases x with _ | x <;> rcases y with _ | y <;> simp only [spiderAdj] at h ⊢
    · exact h
    · exact h
    · obtain ⟨h₁, h₂ | h₂⟩ := h
      · exact ⟨h₁.symm, Or.inr h₂⟩
      · exact ⟨h₁.symm, Or.inl h₂⟩⟩
  loopless := ⟨fun x h => by
    rcases x with _ | x
    · exact h
    · simp only [spiderAdj] at h
      omega⟩

instance {r : ℕ} (k : Fin r → ℕ) : DecidableRel (spiderAdj k) := fun x y => by
  rcases x with _ | x <;> rcases y with _ | y <;> unfold spiderAdj <;> infer_instance

instance {r : ℕ} (k : Fin r → ℕ) : DecidableRel (spiderGraph k).Adj :=
  inferInstanceAs (DecidableRel (spiderAdj k))

/-- `G` is a spider: `G ≅ S_{k₁,…,k_r}` for some `r ≥ 3` and legs with `k_i ≥ 1` edges. -/
@[expose] def IsSpider : Prop :=
  ∃ r, 3 ≤ r ∧ ∃ k : Fin r → ℕ, (∀ i, 1 ≤ k i) ∧ Nonempty (G ≃g spiderGraph k)

/-- A double star: a tree with exactly two vertices of degree at least two. -/
@[expose] def IsDoubleStar : Prop := G.IsTree ∧ #{v | 2 ≤ G.degree v} = 2

/-- A caterpillar: a tree such that deleting all pendant vertices (leaves) leaves a path, i.e.
the vertices of degree at least two induce a path. -/
@[expose] def IsCaterpillar : Prop :=
  G.IsTree ∧ ∃ k, Nonempty (G.induce {v | 2 ≤ G.degree v} ≃g pathGraph k)

/-- Section 5: `v₁ ⋯ v_k` (here `v 0, …, v (k-1)`) is the spine of `G`: the vertices of degree at
least two are exactly `v₁, …, v_k`, they are distinct, and they induce the path `v₁ v₂ ⋯ v_k`. -/
@[expose] def IsSpine {k : ℕ} (v : Fin k → V) : Prop :=
  Function.Injective v ∧ (∀ w, 2 ≤ G.degree w ↔ w ∈ Set.range v) ∧
    ∀ i j, G.Adj (v i) (v j) ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i

end Papers.arxiv_2612_31391
