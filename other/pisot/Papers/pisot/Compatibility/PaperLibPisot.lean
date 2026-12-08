/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.Basic

import Papers.pisot.Compatibility.PisotNativeBridge
import Papers.pisot.Pisot.GeneralConjecture

/-!
# The native PaperLib Pisot substitution conjecture
-/

public section

open SymbolicDynamics.Substitution
open Papers.pisot.Pisot.Native

namespace Papers.pisot.Compatibility.Pisot

/-- Every finite irreducible Pisot substitution has PaperLib's pure discrete spectrum. -/
theorem paperlib_pisot_substitution_conjecture :
    SymbolicDynamics.Substitution.PisotSubstitutionConjecture :=
  paperlib_of_native_nontrivial native_irreducible_pisot_nontrivial

/-- The same theorem in every universe, on every finite discrete alphabet. -/
theorem paperlib_pisot_substitution_conjecture_for
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α] :
    PisotSubstitutionConjectureFor α :=
  pisotSubstitutionConjecture_iff_forall_fintype.mp paperlib_pisot_substitution_conjecture α

end Papers.pisot.Compatibility.Pisot
