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

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Papers.HeineShephard.Decidability.Machines.Computability

/-!
# The halting predicate for a program run on zero
-/

@[expose] public section

namespace Papers.HeineShephard.Machines

namespace Undecidability

/-- The noncomputable source predicate supplied by mathlib's halting theorem. -/
def CodeHalts (code : Nat.Partrec.Code) : Prop := (code.eval 0).Dom

theorem codeHalts_not_computable : ¬ComputablePred CodeHalts :=
  ComputablePred.halting_problem 0

theorem not_computable_of_codeHalts_reduction {Target : Type*} [Primcodable Target]
    {target : Target → Prop} (reduction : CodeHalts ≤₀ target) :
    ¬ComputablePred target := by
  intro target_computable
  exact codeHalts_not_computable
    (ComputablePred.computable_of_manyOneReducible reduction target_computable)

end Undecidability

end Papers.HeineShephard.Machines
