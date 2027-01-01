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

public import Papers.HeineShephard.Reduction.Integers
public import Papers.HeineShephard.Semialgebraicity.Languages

namespace Papers.HeineShephard

/-! # Corollary 6.2 for four or more bodies

The empty parameter set and the absence of an additional function symbol
are part of the type of the conclusion.
-/

@[expose] public section Four
open FirstOrder FirstOrder.Language VolumePolynomials

section GlobalResults

theorem predicate_defines_integers {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d) :
    (∅ : Set ℝ).Definable₁ (Predicate.language (VolumeLocus n d) none)
      (Set.range (Int.cast : ℤ → ℝ)) :=
  Arithmetic.defines_integers hn hd (Predicate.predicate _ _)

theorem no_ominimal_four {n d : ℕ} (hn : 4 ≤ n) (hd : 3 ≤ d)
    (L : Language) [L.Structure ℝ] [FieldDefs L Set.univ] [L.IsOMinimal ℝ] :
    ¬ (Set.univ : Set ℝ).Definable L (VolumeLocus n d) :=
  fun h => integers_not_definable (Arithmetic.defines_integers hn hd h)

end GlobalResults

end Four

end Papers.HeineShephard
