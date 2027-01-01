module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Obligatory Triple Systems: An Alternative Proof and Lean Verification",
Hexagon 2611.00563v1 (2026), https://hexagonmath.org/2611.00563v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/Erdos593-formalization/tree/f4b4f91128d1ba8d65daf3f92fc3a03e5355cad5
Shared proof architecture credited to Eric Li (arXiv:2606.24882).
-/

public import Papers.erdos_593_obligatory_triple_systems.Graph.CompleteBipartite
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Coordinates of edges in a balanced complete bipartite graph

Every edge of `K_{n,n}` has a unique ordered pair of endpoints, one from each
distinguished part.  This module makes that representation explicit for the
universe-compatible atom used by the formalization.  It is the graph-level
API needed when a rainbow matrix is packaged as an embedding of a
private-vertex expansion.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace CompleteBipartiteEdges

/-- The left or right finite part of the universe-compatible `K_{n,n}`. -/
abbrev Part (n : Nat) := FiniteBipartitePart.{u} n

/-- The balanced graph whose edge coordinates are considered here. -/
abbrev Graph (n : Nat) := completeBipartiteNN.{u} n

/-- The canonical edge joining a left-part point to a right-part point. -/
def edge (n : Nat) (a b : Part n) : (Graph n).edgeSet :=
  ⟨s(Sum.inl a, Sum.inr b), by simp [Graph, completeBipartiteNN]⟩

/-- Extract the unique ordered left/right coordinates of an edge of
`K_{n,n}`. -/
noncomputable def coords (n : Nat) (e : (Graph n).edgeSet) : Part n × Part n := by
  classical
  let eVal : Sym2 (Part n ⊕ Part n) := e.val
  have he : eVal ∈ (_root_.completeBipartiteGraph (Part n) (Part n)).edgeSet := by
    exact e.property
  rw [SimpleGraph.edgeSet_completeBipartiteGraph] at he
  exact Classical.choose he

/-- The extracted coordinates reconstruct the underlying unordered edge. -/
theorem coords_spec (n : Nat) (e : (Graph n).edgeSet) :
    s(Sum.inl (coords n e).1, Sum.inr (coords n e).2) = e.val := by
  classical
  let eVal : Sym2 (Part n ⊕ Part n) := e.val
  have he : eVal ∈ Set.range
      (fun x : Part n × Part n => s(Sum.inl x.1, Sum.inr x.2)) := by
    have he' : eVal ∈ (_root_.completeBipartiteGraph (Part n) (Part n)).edgeSet := by
      exact e.property
    rw [SimpleGraph.edgeSet_completeBipartiteGraph] at he'
    exact he'
  change s(Sum.inl (coords n e).1, Sum.inr (coords n e).2) = eVal
  unfold coords
  exact Classical.choose_spec he

/-- Rebuilding an edge from its extracted coordinates is the identity. -/
theorem edge_coords (n : Nat) (e : (Graph n).edgeSet) :
    edge n (coords n e).1 (coords n e).2 = e := by
  apply Subtype.ext
  exact coords_spec n e

/-- Coordinate extraction is injective on the edges of `K_{n,n}`. -/
theorem coords_injective (n : Nat) : Function.Injective (coords n) := by
  intro e f hef
  apply Subtype.ext
  calc
    e.val = s(Sum.inl (coords n e).1, Sum.inr (coords n e).2) :=
      (coords_spec n e).symm
    _ = s(Sum.inl (coords n f).1, Sum.inr (coords n f).2) := by rw [hef]
    _ = f.val := coords_spec n f

/-- The canonical left/right edge constructor is injective. -/
theorem edge_injective (n : Nat) :
    Function.Injective (fun ab : Part n × Part n => edge n ab.1 ab.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' := congrArg Subtype.val h
  rcases Sym2.eq_iff.mp h' with h' | h'
  · exact Prod.ext (Sum.inl.inj h'.1) (Sum.inr.inj h'.2)
  · simp at h'

/-- Extracting coordinates from a canonical cross edge returns the original
ordered pair. -/
theorem coords_edge (n : Nat) (a b : Part n) :
    coords n (edge n a b) = (a, b) := by
  apply edge_injective n
  change edge n (coords n (edge n a b)).1 (coords n (edge n a b)).2 =
    edge n a b
  exact edge_coords n (edge n a b)

end CompleteBipartiteEdges
end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
