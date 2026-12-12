/-
Copyright 2026 The leaneval-deepseek contributors.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from SkidanovAlex/leaneval-deepseek at 896822d055dbaee35de1ca04cf46c2bf203000c9.
Source file `annals_good_lt_codes/Submission/Work/LT/gb_exists_submodule_finrank.lean`.
Ported to Lean 4.36 and the Lean module system.
-/
module

public import Mathlib
public import Papers.arxiv_2609_32357.GoodLocallyTestableCode.GoodBaseDefs

public section

namespace Papers.arxiv_2609_32357.GoodLocallyTestableCode

/-- Every subspace `V ≤ (Fin D → ZMod 2)` of dimension `≥ k` has a `k`-dimensional subspace. -/
theorem gb_exists_submodule_finrank {D : ℕ} (V : Submodule (ZMod 2) (Fin D → ZMod 2)) (k : ℕ)
    (hk : k ≤ GB.frk V) :
    ∃ W : Submodule (ZMod 2) (Fin D → ZMod 2), W ≤ V ∧ GB.frk W = k := by
  -- pick `k` linearly independent vectors of `V` (possible since `k ≤ finrank V`)
  obtain ⟨s, hscard, hslin⟩ :=
    exists_finset_linearIndependent_of_le_finrank (R := ZMod 2) (M := V) hk
  -- take their span, viewed inside the ambient space
  refine ⟨Submodule.span (ZMod 2) (Set.range (fun x : s => ((x : V) : Fin D → ZMod 2))), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact x.1.2
  · have hlin : LinearIndependent (ZMod 2) (fun x : s => ((x : V) : Fin D → ZMod 2)) :=
      hslin.map' (Submodule.subtype V) (Submodule.ker_subtype V)
    rw [GB.frk, finrank_span_eq_card hlin, Fintype.card_coe, hscard]

end Papers.arxiv_2609_32357.GoodLocallyTestableCode
