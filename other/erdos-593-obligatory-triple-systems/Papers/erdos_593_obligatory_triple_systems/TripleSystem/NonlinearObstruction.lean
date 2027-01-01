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

public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.EmbeddingLinearity
public import Papers.erdos_593_obligatory_triple_systems.TripleSystem.Obligatory

/-!
# Nonlinearity obstruction to obligatoriness

This is a generic negative-host endpoint.  It says that a non-linear source
cannot be obligatory whenever an uncountably chromatic linear host in the
ambient universes is available.  Constructing such a host is intentionally a
separate Erdős--Rado task.
-/

namespace Papers.erdos_593_obligatory_triple_systems

@[expose] public section

namespace Erdos593

universe u v

namespace TripleSystem

variable {V : Type u} {E : Type v} {W : Type u} {D : Type v}
variable {F : TripleSystem V E} {H : TripleSystem W D}

/-- A non-linear source fails to be obligatory in the presence of a linear
host of uncountable chromatic cardinality. -/
theorem not_isObligatory_of_not_linear_of_linear_highChromatic
    (hnotlinear : ¬ F.Linear) (hHlinear : H.Linear)
    (hchi : Cardinal.aleph0 < H.chromaticCardinal) : ¬ F.IsObligatory := by
  intro hF
  classical
  rcases hF W D H hchi with ⟨f⟩
  exact hnotlinear (f.source_linear_of_target_linear hHlinear)

end TripleSystem

end Erdos593

end

end Papers.erdos_593_obligatory_triple_systems
