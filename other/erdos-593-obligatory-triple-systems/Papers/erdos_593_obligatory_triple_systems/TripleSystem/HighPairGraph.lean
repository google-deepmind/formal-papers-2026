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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.PairCodegree
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# TripleSystem.HighPairGraph

Part of the Lean 4 formalization of `other/erdos-593-obligatory-triple-systems`
(Hexagon `2611.00563v1`).
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v

namespace TripleSystem

/-- A distinct pair equipped with at least `t` explicitly witnessed third
vertex completions. The explicit disequality keeps the high-pair relation
irreflexive even when `t = 0`. -/
def HighPair {W : Type u} {D : Type v}
    (H : TripleSystem W D) (t : Nat) (x y : W) : Prop :=
  x ≠ y ∧ HasPairCodegreeAtLeast H x y t

/-- The graph whose edges are distinct high-codegree pairs in a triple system. -/
def highPairGraph {W : Type u} {D : Type v}
    (H : TripleSystem W D) (t : Nat) : _root_.SimpleGraph W where
  Adj x y := HighPair H t x y
  symm := ⟨by
    rintro x y ⟨hxy, hcodeg⟩
    exact ⟨hxy.symm, (hasPairCodegreeAtLeast_comm H x y t).mp hcodeg⟩⟩
  loopless := ⟨by
    intro x hx
    exact hx.1 rfl⟩

@[simp]
theorem highPairGraph_adj {W : Type u} {D : Type v}
    (H : TripleSystem W D) (t : Nat) (x y : W) :
    (highPairGraph H t).Adj x y ↔ HighPair H t x y :=
  Iff.rfl

/-- High-pair thresholds are monotone: a pair high at a larger threshold is
also high at every smaller threshold. -/
theorem highPair_mono {W : Type u} {D : Type v}
    {H : TripleSystem W D} {x y : W} {s t : Nat}
    (h : HighPair H t x y) (hst : s ≤ t) : HighPair H s x y :=
  ⟨h.1, hasPairCodegreeAtLeast_mono h.2 hst⟩

/-- A positive-size codegree witness determines a high pair. -/
theorem highPair_of_witness {W : Type u} {D : Type v}
    {H : TripleSystem W D} {x y : W} {t : Nat}
    (p : PairCodegreeWitness H x y t) (ht : 0 < t) : HighPair H t x y :=
  ⟨PairCodegreeWitness.left_ne_right p ht, ⟨p⟩⟩

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
