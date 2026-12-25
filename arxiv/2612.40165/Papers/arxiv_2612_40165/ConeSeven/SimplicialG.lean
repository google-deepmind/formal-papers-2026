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
-/

public import Papers.arxiv_2612_40165.ConeSeven.PolarComparison
public import PaperLib.Combinatorics.SimplePolytope.GTheorem

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# The simplicial input to Klee's argument

Apply the necessity part of the simple-polytope theorem to the actual
polar halfspaces. The only properties used here are symmetry and the
lower-half inequalities. In the simple-polytope convention `mcmullenG`
denotes coefficients, not successive differences.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n d : ℕ} {P : ConvexPolytope n}

namespace Polar.Chart

variable (D : Chart P d)

/-- Halfspace presentation of the polar using every vertex of `P`. -/
def polar : GeomHPolytope (VertexType P) d := ⟨D.normal, fun _ => 1⟩

theorem polar_carrier : D.polar.carrier = D.body := by
  rw [GeomHPolytope.carrier_def]
  rfl

theorem polar_face (s : Finset (VertexType P)) : D.polar.faceSet s = D.sectionSet s := by
  rw [GeomHPolytope.faceSet_def, D.polar_carrier]
  rfl

theorem polar_nerve : D.polar.geomNerve = D.nerve := by
  ext s
  rw [GeomHPolytope.mem_geomNerve_iff, D.polar_face, D.mem_nerve]

theorem compact_simple (hd : 1 ≤ P.dim) (hp : IsSimplicial P) :
    D.polar.IsCompactSimpleHPolytope := by
  refine ⟨?_, ⟨0, ?_⟩, ?_, ?_⟩
  · rw [D.polar_carrier]
    exact D.isBounded
  · rw [GeomHPolytope.mem_strictInterior_iff]
    intro v
    simp [polar]
  · intro v
    obtain ⟨x, hx, hw⟩ := D.irredundant hd v
    refine ⟨x, D.polar_carrier.symm ▸ hx, ?_⟩
    ext w
    rw [GeomHPolytope.mem_activeFacets_iff, Finset.mem_singleton]
    exact hw w
  · intro s hs
    rw [D.polar_face] at hs
    exact D.geomSimple hd hp s hs

theorem simplexH_eq_mcmullen (hd : P.dim = d) (hp : IsSimplicial P)
    {i : ℕ} (hi : i ≤ d) :
    simplexH d (realFaces P) i =
      (CombPolytope.mcmullenG d (fun j => (D.polar.fVector j : ℤ)) (d - i) : ℝ) := by
  refine D.simplexH_eq_sum hd hp _ (fun j hj => ?_) hi
  rw [GeomHPolytope.fVector_def, ite_eq_left hj, D.polar_nerve]

end Polar.Chart

/-- Symmetry and nonnegativity of the simplicial differences in the lower
half, for a polytope in any ambient dimension. -/
theorem IsSimplicial.symmetric_unimodal (hp : IsSimplicial P) (hd : P.dim = d)
    (h1 : 1 ≤ d) :
    (∀ i ≤ d, simplexH d (realFaces P) i = simplexH d (realFaces P) (d - i)) ∧
    (∀ i < d / 2, simplexH d (realFaces P) i ≤ simplexH d (realFaces P) (i + 1)) := by
  obtain ⟨D⟩ := Polar.chart_nonempty hd
  have hm := GeomHPolytope.IsCompactSimpleHPolytope.isMcMullenFVector h1
    (D.compact_simple (by omega) hp)
  have he (i : ℕ) (hi : i ≤ d) : simplexH d (realFaces P) i =
      (CombPolytope.mcmullenG d (fun j => (D.polar.fVector j : ℤ)) i : ℝ) := by
    rw [D.simplexH_eq_mcmullen hd hp hi, ← hm.symm_all hi]
  constructor
  · intro i hi
    rw [D.simplexH_eq_mcmullen hd hp hi, he _ (Nat.sub_le d i)]
  · intro i hi
    rw [he i (by omega), he (i + 1) (by omega)]
    exact Int.cast_le.mpr (hm.mono i hi)

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
