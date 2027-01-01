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

public import Papers.HeineShephard.Four.SmallMoment
public import Papers.HeineShephard.VolumePolynomial.GeometricCornerInterpolation

/-!
# Interaction area close to one

The bound has a little slack in each input area. This lets us keep the
same estimate when passing from finite edge lists to Hausdorff limits.
-/

@[expose] public section

namespace Papers.HeineShephard.VolumePolynomials.PlanarInteraction

open MeasureTheory Set Matrix Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

open PlanarExtrusion PlanarMixedForm PlanarCorner PlanarEdges OAI.Paper092 PolytopeGeometry

private theorem polygon_interaction_near_unit (B C : ConvexBody Plane)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 64) (hexp : ε ≤ Real.exp (-1))
    (hB : IsFiniteHull (B : Set Plane)) (hC : IsFiniteHull (C : Set Plane))
    (hBa : 0 < volume.real (B : Set Plane)) (hCa : 0 < volume.real (C : Set Plane))
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1) :
    ∃ Q : ConvexBody Plane, IsInteraction B C Q ∧
      (1 - ε < volume.real (B : Set Plane) → 1 - ε < volume.real (C : Set Plane) →
        1 - volume.real (Q : Set Plane) ≤ 8704 * ε ^ 2 * Real.log (1 / ε)) := by
  obtain ⟨m, b, hb⟩ := exists_representation B hB hBa
  obtain ⟨n, c, hc⟩ := exists_representation C hC hCa
  obtain ⟨Q, hQw, hQh, hQV, _, hQrep⟩ := finite_interaction_body hb hc hBw hBh hCw hCh
  refine ⟨Q, ⟨hQw, hQh, hQV⟩, ?_⟩
  intro hBε hCε
  have hb4 := small_fourth_moment (cornerMatrix b) (hb.admissible hBw hBh) hε hsmall hexp
    (by rw [hb.unit_second_moment hBw hBh]; linarith)
  have hc4 := small_fourth_moment (cornerMatrix c) (hc.admissible hCw hCh) hε hsmall hexp
    (by rw [hc.unit_second_moment hCw hCh]; linarith)
  have hi := slopeInteractionMoment_le_mean (cornerMatrix b) (cornerMatrix c)
    (hb.admissible hBw hBh) (hc.admissible hCw hCh)
  have hQmoment := hQrep.unit_second_moment hQw hQh
  rw [productEdge_secondMoment] at hQmoment
  linarith only [hi, hb4, hc4, hQmoment]

/-- The area deficit of the interaction body is at most of order
`ε² log (1 / ε)` if both input areas exceed `1 - ε`. -/
theorem interaction_near_unit {B C Q : ConvexBody Plane}
    (hBw : width B = 1) (hBh : height B = 1) (hCw : width C = 1) (hCh : height C = 1)
    (hQ : IsInteraction B C Q) {ε : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 64) (hexp : ε ≤ Real.exp (-1))
    (hBa : 1 - ε < volume.real (B : Set Plane)) (hCa : 1 - ε < volume.real (C : Set Plane)) :
    1 - volume.real (Q : Set Plane) ≤ 8704 * ε ^ 2 * Real.log (1 / ε) := by
  have hBpos : 0 < volume.real (B : Set Plane) := by linarith
  have hCpos : 0 < volume.real (C : Set Plane) := by linarith
  obtain ⟨Bn, hBn, hBlim⟩ := exists_unit_polygon_sequence B hBpos hBw hBh
  obtain ⟨Cn, hCn, hClim⟩ := exists_unit_polygon_sequence C hCpos hCw hCh
  have hp (n : ℕ) := polygon_interaction_near_unit (Bn n) (Cn n) hε hsmall hexp
    (hBn n).1 (hCn n).1 (hBn n).2.2.2.2 (hCn n).2.2.2.2
    (hBn n).2.2.1 (hBn n).2.2.2.1 (hCn n).2.2.1 (hCn n).2.2.2.1
  choose R hRI hRbound using hp
  choose p hpR using fun n => (R n).nonempty
  let S : ℕ → ConvexBody Plane := fun n => translateBody (-(p n)) (R n)
  have hSI (n : ℕ) : IsInteraction (Bn n) (Cn n) (S n) := (hRI n).translate _
  have hSc (n : ℕ) : S n ∈ centeredUnitBodies :=
    ⟨zero_mem_translateBody_neg (hpR n), (hSI n).1, (hSI n).2.1⟩
  have hSa (n : ℕ) : volume.real (S n : Set Plane) = volume.real (R n : Set Plane) :=
    area_translate _ _
  obtain ⟨L, hLc, φ, hφ, hLlim⟩ := isCompact_centeredUnitBodies.tendsto_subseq hSc
  have hB' := hBlim.comp hφ.tendsto_atTop
  have hC' := hClim.comp hφ.tendsto_atTop
  have hLI : IsInteraction B C L := by
    refine ⟨hLc.2.1, hLc.2.2, ?_⟩
    intro A
    have hleft := (tendsto_const_nhds (x := (6 : ℝ))).mul
      ((continuous_triple A).continuousAt.tendsto.comp (hB'.prodMk_nhds hC'))
    have hright := (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((continuous_mixedArea_right A).continuousAt.tendsto.comp hLlim)
    exact (isClosed_eq continuous_fst continuous_snd).mem_of_tendsto
      (hleft.prodMk_nhds hright) (Filter.Eventually.of_forall (fun n => (hSI (φ n)).2.2 A))
  have harea := interaction_area_unique hQ hLI
  rw [harea]
  have hb := ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hB').eventually
    (Ioi_mem_nhds hBa)
  have hc := ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hC').eventually
    (Ioi_mem_nhds hCa)
  have hleft := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((continuous_convexBody_realMeasure volume).continuousAt.tendsto.comp hLlim)
  apply le_of_tendsto hleft
  filter_upwards [hb, hc] with n hn hm
  dsimp only [Function.comp_apply]
  rw [hSa]
  exact hRbound (φ n) hn hm

end Papers.HeineShephard.VolumePolynomials.PlanarInteraction
