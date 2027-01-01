/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
   Registered source snapshot at caiusfolkerts/cubical_lower_bound,
   99eebcc7ea45b1bc2638160db1100941a4ff77a9.
-/

/-
Adapted from SolarYs431/lean-eval-platonic-classification,
original module Submission.ScaricoSpigolo.
Copyright 2026 Daniele Cappello. Licensed under Apache-2.0.
Source provenance and adaptation details: THIRD_PARTY.md.
-/

public import Papers.arxiv_2612_40165.Geometry.Imports
public import Papers.arxiv_2612_40165.Geometry.Definitions
public import Papers.arxiv_2612_40165.Geometry.Diamond
public import Papers.arxiv_2612_40165.Geometry.VertexFan

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
FASE 3A — SCARICO DI `EdgeInAtMostTwoFacets` (18 lug 2026).

Il predicato locale assunto dal gemello KG-3A2 vale INCONDIZIONATAMENTE:
è esattamente la forma quantificata del diamante.
-/

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

/-- **Il lemma locale del fan è un teorema**: in ogni politopo di ℝ³, per
ogni punto `v`, uno spigolo sta in al più due faccette. -/
theorem edgeInAtMostTwoFacets_vale (P : ConvexPolytope 3) (v : E 3) :
    ConvexPolytope.EdgeInAtMostTwoFacets P v := by
  intro A B C hA hdA hB hdB hC hdC hAB hvA hvB hvC x hx hxv hxC
  exact spigolo_in_due_faccette P v hA hdA hB hdB hC hdC hAB hvA hvB hvC
    hx hxv hxC

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
