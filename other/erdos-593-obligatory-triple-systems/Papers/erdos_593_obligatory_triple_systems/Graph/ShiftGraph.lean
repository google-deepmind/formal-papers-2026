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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto

/-!
# Finite shift graphs

This module begins the explicit large-odd-girth avoidance construction used in
Erdős Problem 593.  Vertices are strictly increasing finite tuples in a linear
order.  Two tuples are joined when one is obtained by shifting the other one
place along a common increasing tuple of length one greater.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u

namespace ShiftGraph

variable (κ : Type u) [LinearOrder κ]

/-- A strictly increasing tuple of length `r`. -/
abbrev Tuple (r : ℕ) := {f : Fin r → κ // StrictMono f}

/-- The directed one-place shift relation. -/
def Shift {r : ℕ} (x y : Tuple κ r) : Prop :=
  ∃ z : Tuple κ (r + 1),
    (∀ i : Fin r, x.val i = z.val i.castSucc) ∧
    (∀ i : Fin r, y.val i = z.val i.succ)

/-- The undirected shift graph on increasing `r`-tuples. -/
def graph (r : ℕ) : _root_.SimpleGraph (Tuple κ r) :=
  _root_.SimpleGraph.fromRel (Shift κ)

/-
A directed shift of a nonempty tuple changes the tuple.
-/
theorem ne_of_shift {r : ℕ} (hr : 0 < r) {x y : Tuple κ r}
    (h : Shift κ x y) : x ≠ y := by
  obtain ⟨z, hx, hy⟩ := h
  intro hxy
  subst hxy
  have hlt : z.val ⟨0, by omega⟩ < z.val ⟨1, by omega⟩ :=
    z.property (show (⟨0, by omega⟩ : Fin (r + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one)
  have h0 : z.val ⟨0, by omega⟩ = z.val ⟨1, by omega⟩ := by
    have h1 := hx ⟨0, hr⟩
    have h2 := hy ⟨0, hr⟩
    exact h1.symm.trans h2
  exact (ne_of_lt hlt) h0

/-
Every displayed directed shift of a nonempty tuple is an edge of the
undirected shift graph.
-/
theorem adj_of_shift {r : ℕ} (hr : 0 < r) {x y : Tuple κ r}
    (h : Shift κ x y) : (graph κ r).Adj x y := by
  -- Apply the hypothesis `h_ne` to the assumption `a`.
  apply (ne_of_shift κ hr h) |> fun h_ne => by tauto

/-
For positive tuple length, adjacency in a shift graph is exactly a shift
in one of the two directions.
-/
theorem adj_iff_shift_or_shift {r : ℕ} (hr : 0 < r) {x y : Tuple κ r} :
    (graph κ r).Adj x y ↔ Shift κ x y ∨ Shift κ y x := by
  simp only [graph, _root_.SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro (h | h)
    · exact ⟨ne_of_shift κ hr h, Or.inl h⟩
    · exact ⟨(ne_of_shift κ hr h).symm, Or.inr h⟩

/-
The first shift graph is the complete graph on increasing one-tuples.
-/
theorem graph_one_eq_completeGraph :
    graph κ 1 = _root_.SimpleGraph.completeGraph (Tuple κ 1) := by
  ext x y
  rw [adj_iff_shift_or_shift κ Nat.zero_lt_one, _root_.SimpleGraph.completeGraph_eq_top,
    _root_.SimpleGraph.top_adj]
  constructor
  · rintro (h | h)
    · exact ne_of_shift κ Nat.zero_lt_one h
    · exact (ne_of_shift κ Nat.zero_lt_one h).symm
  · intro hxy
    have h0ne : x.val 0 ≠ y.val 0 := by
      intro h0
      apply hxy
      apply Subtype.ext
      funext i
      fin_cases i
      exact h0
    rcases lt_or_gt_of_ne h0ne with hlt | hgt
    · left
      refine ⟨⟨Fin.cons (x.val 0) (fun _ => y.val 0), ?_⟩, ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      · intro i; fin_cases i; rfl
      · intro i; fin_cases i; rfl
    · right
      refine ⟨⟨Fin.cons (y.val 0) (fun _ => x.val 0), ?_⟩, ?_, ?_⟩
      · intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all
      · intro i; fin_cases i; rfl
      · intro i; fin_cases i; rfl

end ShiftGraph

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
