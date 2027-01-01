/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

/- Additional source paper attribution (adapted work):
   Vesa Halava and Ville Salo, The Post Correspondence Problem with Four Pairs.
   https://arxiv.org/abs/2612.09469v2 (10 December 2026).
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   New Lean proofs from the mathematical argument. See README.md for adaptations.
-/

public import Papers.HeineShephard.Decidability.Machines.Words
public import Papers.HeineShephard.Decidability.Machines.TagExecution

/-!
# The positional guard for the four-pair construction
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

/-- The deletion width is k + 1 and the long appendant is U followed by b.
After rotating the final b to the front, the positions k, 2k, … read c, b, …. -/
structure Valid (k : ℕ) (U : List TagLetter) : Prop where
  /-- At least two deletion tiles precede each production tile. -/
  two : 2 ≤ k
  /-- At least two full blocks of length k in U. -/
  size : ∃ q : ℕ, 2 ≤ q ∧ U.length = q * k
  /-- The first production can match c. -/
  first : U[k - 1]? = some .c
  /-- A subsequent production cannot erase a negative balance. -/
  guard : ∀ j : ℕ, 2 ≤ j → j * k ≤ U.length → U[j * k - 1]? = some .b

end Papers.HeineShephard.Machines.Guarded
