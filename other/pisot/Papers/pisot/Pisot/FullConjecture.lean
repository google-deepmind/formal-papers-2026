/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.Target

import Papers.pisot.Pisot.GeneralConjecture
import Papers.pisot.Pisot.General.UnaryNative

public section

/-! The complete finite-alphabet irreducible Pisot theorem.
The alphabet size is arbitrary and positive, and nonunit matrices are included.
This module is built against the universal core, whose AlphabetSize has card,pos. -/

noncomputable section
namespace Papers.pisot.Pisot.Native

theorem native_irreducible_pisot : NativePisotConjecture := by
  intro alphabetCard hAlphabet σ β hp hP
  by_cases hcard : alphabetCard = 1
  · exact native_unary_pisot hcard σ β hp hP
  · let _ : Nat.AtLeastTwo alphabetCard := ⟨by
      have hpos : 0 < alphabetCard := AlphabetSize.pos
      omega⟩
    exact native_irreducible_pisot_nontrivial σ β hp hP


end Papers.pisot.Pisot.Native
