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

public import Papers.HeineShephard.VolumePolynomial.ThresholdScalar

/-!
# Sharp lower estimate for interaction near the square

Take the finite chains giving the logarithmic lower bound. Close each chain
along two coordinate axes. The new edges have zero slope measure, so the
only nonzero matrix entry is the chain measure. Both the input and the
interaction gain exactly one half in area compared with diagonal closure.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open MeasureTheory Set Matrix Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

open scoped Pointwise ComplexConjugate NNReal
open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092 HalfZonotope

private def squareClosure (vs : List Plane) : Sum (Fin vs.length) (Fin 2) → Plane :=
  Sum.elim vs.get ![(-1, 0), (0, 1)]

private theorem squareClosure_balanced {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hs : vs.sum = (1, -1)) :
    (∑ i, max (squareClosure vs i).1 0) = 1 ∧
    (∑ i, max (-(squareClosure vs i).1) 0) = 1 ∧
    (∑ i, max (squareClosure vs i).2 0) = 1 ∧
    (∑ i, max (-(squareClosure vs i).2) 0) = 1 := by
  have hx (i : Fin vs.length) : 0 ≤ (vs.get i).1 := (hv _ (List.get_mem _ _)).1
  have hy (i : Fin vs.length) : (vs.get i).2 ≤ 0 := (hv _ (List.get_mem _ _)).2
  have hsum : (∑ i : Fin vs.length, vs.get i) = vs.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  have hsx : (∑ i : Fin vs.length, (vs.get i).1) = 1 := by
    rw [← Prod.fst_sum, hsum, hs]
  have hsy : (∑ i : Fin vs.length, (vs.get i).2) = -1 := by
    rw [← Prod.snd_sum, hsum, hs]
  simp only [squareClosure, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_two, max_eq_left (hx _), max_eq_right (neg_nonpos.mpr (hx _)),
    max_eq_right (hy _), max_eq_left (neg_nonneg.mpr (hy _)), Finset.sum_const_zero,
    Finset.sum_neg_distrib, hsx, hsy]
  norm_num

private theorem squareClosure_cornerMatrix {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    cornerMatrix (squareClosure vs) =
      offDiagonalPair (cornerMeasure vs) 0 := by
  apply Matrix.ext
  intro i j
  simp only [cornerMatrix, squareClosure, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]
  simp_rw [cornerAtom_decreasing (hv _ (List.get_mem _ _))]
  have hsum : (∑ k : Fin vs.length, edgeMeasure (vs.get k)) = cornerMeasure vs := by
    rw [sum_get_map, cornerMeasure_eq_sum]
  fin_cases i <;> fin_cases j <;>
    simp [cornerAtom, signIndex, slopeAtom, atomWeight, atomSlope, cornerMeasure_eq_sum,
      offDiagonalPair]

private theorem squareClosure_secondMoment {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    slopeSecondMoment (cornerMatrix (squareClosure vs)) =
      ‖cornerMean (cornerMeasure vs)‖ ^ 2 := by
  let : ∀ i j : Fin 2,
      IsFiniteMeasure (offDiagonalPair (cornerMeasure vs) 0 i j) := by
    intro i j
    unfold offDiagonalPair
    split_ifs <;> infer_instance
  rw [squareClosure_cornerMatrix hv, slopeSecondMoment_eq_entry_energies]
  simp [offDiagonalPair, Fin.sum_univ_two, cornerMean]

private theorem matrixSecondTrace_single (z : ℂ) :
    matrixSecondTrace ((offDiagonalPair z 0)ᴴ * offDiagonalPair z 0) =
      Complex.normSq (z * z) := by
  simp [offDiagonalPair, matrixSecondTrace_eq_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring

private theorem squareClosure_interactionMoment {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) :
    slopeInteractionMoment (cornerMatrix (squareClosure vs))
        (cornerMatrix (squareClosure vs)) =
      ‖cornerMean (cornerMeasure vs ∗ cornerMeasure vs)‖ ^ 2 := by
  have hf (ξ : ℝ) : slopeFourierMatrix (cornerMatrix (squareClosure vs)) ξ =
      offDiagonalPair (charFun (cornerMeasure vs) ξ) 0 := by
    rw [squareClosure_cornerMatrix hv]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [slopeFourierMatrix, offDiagonalPair, charFun_apply_real]
  have htrace (ξ : ℝ) :
      matrixSecondTrace ((slopeFourierMatrix (cornerMatrix (squareClosure vs)) ξ)ᴴ *
        slopeFourierMatrix (cornerMatrix (squareClosure vs)) ξ) =
      Complex.normSq (charFun (cornerMeasure vs ∗ cornerMeasure vs) ξ) := by
    rw [hf, matrixSecondTrace_single, charFun_conv]
  simp only [slopeInteractionMoment, htrace]
  exact corner_spectral_energy _

private theorem squareClosure_body_area {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hs : vs.sum = (1, -1))
    {B : ConvexBody Plane} (hB : Represents B (squareClosure vs))
    (hw : width B = 1) (hh : height B = 1) :
    volume.real (B : Set Plane) = volume.real (cap vs) + 1 / 2 := by
  have h := hB.unit_second_moment hw hh
  rw [squareClosure_secondMoment hv] at h
  rw [area_unit_cap hs, cornerEnergy_eq_mean_norm hv]
  linarith

private theorem squareClosure_interaction_area {vs : List Plane}
    (hv : ∀ v ∈ vs, 0 ≤ v.1 ∧ v.2 ≤ 0) (hs : vs.sum = (1, -1))
    {Q : ConvexBody Plane}
    (hQ : Represents Q (completedEdges (productEdges (squareClosure vs) (squareClosure vs))))
    (hw : width Q = 1) (hh : height Q = 1) :
    volume.real (Q : Set Plane) = volume.real (cap (interactionGenerators vs vs)) + 1 / 2 := by
  have h := hQ.unit_second_moment hw hh
  rw [productEdge_secondMoment, squareClosure_interactionMoment hv] at h
  rw [area_self_interaction_cap hv hs]
  linarith

/-- Polygonal witnesses at every prescribed small area deficit, including
a finite interaction polygon for use in the corner optimizer. -/
theorem interaction_near_unit_witness {δ : ℝ}
    (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    ∃ B Q : ConvexBody Plane,
      PolytopeGeometry.IsFiniteHull (B : Set Plane) ∧
      PolytopeGeometry.IsFiniteHull (Q : Set Plane) ∧
      width B = 1 ∧ height B = 1 ∧ volume.real (B : Set Plane) = 1 - δ ∧
      IsInteraction B B Q ∧ (1 - δ ≤ volume.real (Q : Set Plane)) ∧
      (3 / 50) * δ ^ 2 * Real.log (1 / δ) ≤ 1 - volume.real (Q : Set Plane) := by
  obtain ⟨vs, hv, hs, harea, hgap⟩ := finite_caps_logarithmic_lower_gap hδ hδhalf
  have hbal := squareClosure_balanced hv hs
  obtain ⟨B, hB, hBw, hBh⟩ := exists_body_of_balanced_edges (squareClosure vs)
    hbal.1 hbal.2.1 hbal.2.2.1 hbal.2.2.2
  obtain ⟨Q, hQw, hQh, hQV, hQa, hQrep⟩ := finite_interaction_body hB hB hBw hBh hBw hBh
  have hBa : volume.real (B : Set Plane) = 1 - δ := by
    rw [squareClosure_body_area hv hs hB hBw hBh, harea]
    ring
  have hQarea := squareClosure_interaction_area hv hs hQrep hQw hQh
  refine ⟨B, Q, hB.finiteHull_of_unit_widths hBw hBh,
    hQrep.finiteHull_of_unit_widths hQw hQh, hBw, hBh, hBa,
    ⟨hQw, hQh, hQV⟩, ?_, ?_⟩
  · simpa only [max_self, hBa] using hQa
  · rw [hQarea]
    linarith only [hgap]

end

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction
