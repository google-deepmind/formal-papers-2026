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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Cycle parity and bipartiteness

Mathlib characterizes two-colourability by evenness of every closed walk.  The
finite structural proof naturally produces information about simple cycles, so
we isolate the standard reduction from closed walks to simple cycles here.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

namespace SimpleGraph

universe u

variable {V : Type u}

/-- A simple graph is two-colourable exactly when every simple cycle has even
length. -/
-- ARISTOTLE_TARGET G5
theorem two_colorable_iff_every_cycle_even (G : _root_.SimpleGraph V) :
    G.Colorable 2 ↔
      ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → Even c.length := by
  change G.IsBipartite ↔ _
  rw [_root_.SimpleGraph.isBipartite_iff_forall_walk_even_length]
  constructor
  · intro h v c _
    exact h v c
  · intro h v w
    induction hn : w.length using Nat.strongRec generalizing v with
    | ind n ih =>
      by_cases hc : w.IsCycle
      · simpa only [hn] using h w hc
      by_cases hs : 3 ≤ w.length
      · have hnp : ¬ w.tail.IsPath := by
          intro hp
          exact hc
            (_root_.SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
              ⟨hp, hs⟩)
        cases w with
        | nil => simp at hs
        | @cons _ x _ hadj p =>
          have hnp' : ¬ p.IsPath := by
            simpa using hnp
          rw [_root_.SimpleGraph.Walk.isPath_iff_isSubwalk_imp_nil] at hnp'
          push Not at hnp'
          obtain ⟨z, q, hqsub, hqnil⟩ := hnp'
          obtain ⟨r₁, r₂, hp⟩ := hqsub
          let r : G.Walk v v := (r₁.append r₂).cons hadj
          have hlen :
              (_root_.SimpleGraph.Walk.cons hadj p).length =
                q.length + r.length := by
            simp [r, hp, _root_.SimpleGraph.Walk.length_append]
            omega
          have hq_lt :
              q.length < (_root_.SimpleGraph.Walk.cons hadj p).length := by
            simp only [_root_.SimpleGraph.Walk.length_cons]
            simp [hp, _root_.SimpleGraph.Walk.length_append]
            omega
          have hr_lt :
              r.length < (_root_.SimpleGraph.Walk.cons hadj p).length := by
            have hqpos : 0 < q.length :=
              Nat.pos_of_ne_zero
                (fun hzero =>
                  hqnil
                    (_root_.SimpleGraph.Walk.length_eq_zero_iff.mp hzero))
            omega
          have hqeven : Even q.length :=
            ih q.length (by simpa only [hn] using hq_lt) z q rfl
          have hreven : Even r.length :=
            ih r.length (by simpa only [hn] using hr_lt) v r rfl
          rw [← hn, hlen]
          exact hqeven.add hreven
      · have hne1 : w.length ≠ 1 := by
          intro hw
          exact G.loopless.irrefl v (w.adj_of_length_eq_one hw)
        have hnsmall : n = 0 ∨ n = 2 := by omega
        rcases hnsmall with rfl | rfl <;> simp

end SimpleGraph

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
