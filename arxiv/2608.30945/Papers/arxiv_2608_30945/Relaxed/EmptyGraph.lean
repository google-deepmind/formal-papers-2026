/-
Copyright (c) 2026 Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani,
Soheil Mohammadkhani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad T. Hajiaghayi, Mahdi JafariRaviz, Alireza Kaviani, Soheil Mohammadkhani
-/
module

public import Papers.arxiv_2608_30945.Statement.Relaxed

/-!
# Conjecture A.5 needs a terminal

`ConjectureA5` (`Statement/Relaxed.lean`) asks the terminal set to be nonempty. This file shows
that the hypothesis is needed. On the empty graph with no terminals and zero capacities, the local
connectivity condition holds, since the capacity sum is `0 = n - k` and every subset of `T` is
empty. Both branches of Conjecture A.5 need a terminal in `T`, so neither can hold.
-/

public section

namespace Papers.arxiv_2608_30945

/-- Conjecture A.5 without the hypothesis that `T` is nonempty is false: the empty graph with
`T = ∅` and zero capacities satisfies the local connectivity condition, and both branches need a
terminal in `T`. -/
theorem conjectureA5_fails_without_terminals :
    ¬ ∀ (W : Type) [Fintype W] [DecidableEq W] (G : Digraph W) (T : Finset W) (c : W → ℕ),
      SatisfiesLocalConnectivityCondition G T c →
        (∃ t, CanDeleteZeroTerminal G T c t) ∨ (∃ p t, CanContractPreTerminal G T c p t) := by
  intro h
  have hcond : SatisfiesLocalConnectivityCondition ({ Adj := fun _ _ => False } : Digraph Empty)
      ∅ (fun _ => 0) := ⟨by simp, fun _ _ => by simp⟩
  rcases h Empty _ ∅ (fun _ => 0) hcond with ⟨t, -⟩ | ⟨p, -, -⟩
  · exact t.elim
  · exact p.elim

end Papers.arxiv_2608_30945

end
