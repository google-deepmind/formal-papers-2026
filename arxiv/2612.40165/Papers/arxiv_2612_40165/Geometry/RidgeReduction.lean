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
original module Submission.ConnettivitaRidgeRiduzione.
Copyright 2026 Daniele Cappello. Licensed under Apache-2.0.
Source provenance and adaptation details: THIRD_PARTY.md.
-/

public import Papers.arxiv_2612_40165.Geometry.Imports
public import Papers.arxiv_2612_40165.Geometry.RidgePaths
public import Papers.arxiv_2612_40165.Geometry.VertexFlag
public import Papers.arxiv_2612_40165.Geometry.Interpolation

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Ridge connectivity from vertex stars

Extend each edge of a graph path to a facet, then join consecutive facets
inside the star of their common vertex. In dimensions two and three the
base cases already give ridge connectivity directly.
-/

open Set

noncomputable section

namespace PolytopeGeometry

open ConvexPolytope

variable {n : ℕ}

/-- Il passo del ridge-graph delle faccette proprie di `B`. -/
def RidgeStepIn (P : ConvexPolytope n) (B : Set (E n))
    (X Y : Set (E n)) : Prop :=
  P.IsFace X ∧ P.IsFace Y ∧ X ⊂ B ∧ Y ⊂ B ∧
    faceDim X + 1 = faceDim B ∧ faceDim Y + 1 = faceDim B ∧
    ∃ R : Set (E n), P.IsFace R ∧ R ⊂ X ∧ R ⊂ Y ∧
      faceDim R + 2 = faceDim B

/-- Any two facets of a face of dimension at least four through a common vertex
are joined by a ridge path in that face. -/
def VertexStarRidgeConnectedAboveThree (P : ConvexPolytope n) : Prop :=
  ∀ (B : Set (E n)) (hB : P.IsFace B), 4 ≤ faceDim B →
    ∀ v : E n, v ∈ (facePolytope P hB).vertices →
      ∀ (X Y : Set (E n)), P.IsFace X → P.IsFace Y →
        X ⊂ B → Y ⊂ B →
        faceDim X + 1 = faceDim B →
        faceDim Y + 1 = faceDim B →
        v ∈ X → v ∈ Y →
        Relation.ReflTransGen (RidgeStepIn P B) X Y

/-- Ogni faccia propria è contenuta in una faccetta.  Non si assume
piena dimensionalità: la dimensione è quella intrinseca di `Q`.

La prova sceglie una faccia massimale fra le facce proprie che contengono
`e`.  Se il salto alla faccia totale fosse almeno due,
`interpolazione` produrrebbe una faccia propria strettamente maggiore,
contraddicendo la massimalità. -/
theorem facet_above_proper_face (Q : ConvexPolytope n)
    {e : Set (E n)} (he : Q.IsFace e) (heTop : e ⊂ Q.toSet) :
    ∃ D : Set (E n), Q.IsFace D ∧ e ⊆ D ∧ D ⊂ Q.toSet ∧
      faceDim D + 1 = faceDim Q.toSet := by
  classical
  let S : Set (Set (E n)) :=
    {D | Q.IsFace D ∧ e ⊆ D ∧ D ≠ Q.toSet}
  have hSfinite : S.Finite := by
    apply (facce_finite Q).subset
    intro D hD
    exact hD.1
  have heS : e ∈ S := ⟨he, Subset.rfl, heTop.ne⟩
  obtain ⟨D, heD, hDmax⟩ := hSfinite.exists_le_maximal heS
  have hDS : D ∈ S := hDmax.1
  have hDTop : D ⊂ Q.toSet :=
    (face_subset_toSet Q hDS.1).ssubset_of_ne hDS.2.2
  have hdimlt := faceDim_lt_of_ssubset Q hDS.1 (toSet_isFace Q) hDTop
  have hfacet : faceDim D + 1 = faceDim Q.toSet := by
    by_contra hne
    have hgap : faceDim D + 2 ≤
        Module.finrank ℝ (vectorSpan ℝ Q.toSet) := by
      change faceDim D + 2 ≤ faceDim Q.toSet
      omega
    obtain ⟨D', hD', hDD', hD'ne⟩ := interpolazione Q hDS.1 hgap
    have hD'S : D' ∈ S :=
      ⟨hD', hDS.2.1.trans hDD'.1, hD'ne⟩
    have hD'D : D' ⊆ D := hDmax.2 hD'S hDD'.1
    exact hDD'.ne (Set.Subset.antisymm hDD'.1 hD'D)
  exact ⟨D, hDS.1, heD, hDTop, hfacet⟩

/-- **RIDUZIONE COMPLETA**: Balinski-light più la connettività degli
star dei vertici in dimensione almeno quattro chiudono tutto
`RidgeConnectedAboveOne`. -/
theorem ridgeConnectedAboveOne_of_vertexStarAboveThree
    (P : ConvexPolytope n)
    (hstar : VertexStarRidgeConnectedAboveThree P) :
    RidgeConnectedAboveOne P := by
  classical
  intro B hB hdB A A' hA hA' hAB hA'B hdA hdA'
  by_cases hdhi : faceDim B ≤ 3
  · exact ridgeConnected_in_faceDim_le_three P B hB hdB hdhi
      A A' hA hA' hAB hA'B hdA hdA'
  · have hdBfour : 4 ≤ faceDim B := by omega
    let Q : ConvexPolytope n := facePolytope P hB
    have hQT : Q.toSet = B := facePolytope_toSet P hB
    have hQdim : faceDim Q.toSet = faceDim B := by rw [hQT]
    have hAQ : Q.IsFace A := facePolytope_isFace_of P hB hA hAB.1
    have hA'Q : Q.IsFace A' := facePolytope_isFace_of P hB hA' hA'B.1
    obtain ⟨x, hx⟩ := (facePolytope Q hAQ).vertices_nonempty
    obtain ⟨x', hx'⟩ := (facePolytope Q hA'Q).vertices_nonempty
    have hxQ : x ∈ Q.vertices := (Finset.mem_filter.mp hx).1
    have hxA : x ∈ A := (Finset.mem_filter.mp hx).2
    have hx'Q : x' ∈ Q.vertices := (Finset.mem_filter.mp hx').1
    have hx'A' : x' ∈ A' := (Finset.mem_filter.mp hx').2
    have hverts : Relation.ReflTransGen (GeneralVertexStep Q) x x' :=
      balinski_light_general Q hxQ hx'Q
    change Relation.ReflTransGen (RidgeStepIn P B) A A'
    have transfer : ∀ {q : E n},
        Relation.ReflTransGen (GeneralVertexStep Q) x q →
        ∃ X : Set (E n),
          Relation.ReflTransGen (RidgeStepIn P B) A X ∧
          P.IsFace X ∧ X ⊂ B ∧
          faceDim X + 1 = faceDim B ∧
          q ∈ Q.vertices ∧ q ∈ X := by
      intro q hpath
      induction hpath with
      | refl =>
          exact ⟨A, Relation.ReflTransGen.refl, hA, hAB, hdA, hxQ, hxA⟩
      | @tail p q hprev hstep ih =>
          obtain ⟨X, hAX, hXP, hXB, hdX, hpQ, hpX⟩ := ih
          obtain ⟨hqQ, _hpq, e, he, hde, hpe, hqe⟩ := hstep
          have heTop : e ⊂ Q.toSet := by
            refine (face_subset_toSet Q he).ssubset_of_ne ?_
            intro heq
            have hdim := congrArg faceDim heq
            rw [hde, hQdim] at hdim
            omega
          obtain ⟨D, hDQ, heD, hDTop, hdD⟩ :=
            facet_above_proper_face Q he heTop
          have hDP : P.IsFace D := isFace_of_facePolytope P hB hDQ
          have hDB : D ⊂ B := by simpa only [hQT] using hDTop
          have hdDB : faceDim D + 1 = faceDim B := by
            rw [← hQdim]
            exact hdD
          have hpD : p ∈ D := heD hpe
          have hqD : q ∈ D := heD hqe
          have hXD := hstar B hB hdBfour p hpQ X D hXP hDP
            hXB hDB hdX hdDB hpX hpD
          exact ⟨D, hAX.trans hXD, hDP, hDB, hdDB, hqQ, hqD⟩
    obtain ⟨X, hAX, hXP, hXB, hdX, hx'Q', hx'X⟩ := transfer hverts
    exact hAX.trans
      (hstar B hB hdBfour x' hx'Q' X A' hXP hA' hXB hA'B
        hdX hdA' hx'X hx'A')

end PolytopeGeometry

end
end Papers.arxiv_2612_40165
