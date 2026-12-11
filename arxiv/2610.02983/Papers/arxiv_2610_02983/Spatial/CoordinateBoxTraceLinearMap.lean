module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Spatial.CoordinateBoxSobolevTrace
public import Papers.arxiv_2610_02983.Spatial.FaceTraceLinearity

/-! Linear maps for the actual coordinate-box transports and face traces. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

/-- The linear transport of a box L² class to the coordinates separating the chosen axis from
the others. -/
@[expose]
def coordinateBoxTransportLinearMap (i : Fin (d + 1)) (a b : Fin (d + 1) → ℝ) (hi : a i < b i) :
    Lp ℝ 2 (volume.restrict (openCoordinateBox a b)) →ₗ[ℝ]
      Lp ℝ 2 ((volume.restrict (openCoordinateBox (a ∘ i.succAbove) (b ∘ i.succAbove))).prod
        (coordinateBoxAxisGrid i a b hi).timeMeasure) :=
  Lp.compMeasurePreservingₗ ℝ (coordinateBoxChart i (a i)).symm
    (MeasurePreserving.symm (coordinateBoxChart i (a i)).toMeasurableEquiv
      (coordinateBoxChart_timeMeasure i a b hi))

theorem coordinateBoxTransportLinearMap_apply (i : Fin (d + 1)) (a b : Fin (d + 1) → ℝ)
    (hi : a i < b i)
    (u : Lp ℝ 2 (volume.restrict (openCoordinateBox a b))) :
    coordinateBoxTransportLinearMap i a b hi u=coordinateBoxLp i a b hi u := rfl

/-- The linear coordinate-face map formed from the box value and its normal derivative data. -/
@[expose]
def coordinateBoxFaceLinearMap (i : Fin (d + 1)) (a b : Fin (d + 1) →
    ℝ) (hi : a i < b i) (upper : Bool) :
    (Lp ℝ 2 (volume.restrict (openCoordinateBox a b)) ×
      Lp ℝ 2 (volume.restrict (openCoordinateBox a b))) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (openCoordinateBox (a ∘ i.succAbove) (b ∘ i.succAbove))) :=
  let g := coordinateBoxAxisGrid i a b hi
  let L := coordinateBoxTransportLinearMap i a b hi
  (fiberEndpointLinearMap g (if upper then ⟨0,le_rfl,g.period_pos.le⟩
    else ⟨g.period,g.period_pos.le,le_rfl⟩)).comp (L.prodMap L)

theorem coordinateBoxFaceLinearMap_apply (i : Fin (d + 1)) (a b : Fin (d + 1) → ℝ) (hi : a i < b i)
    (upper : Bool) (u v : Lp ℝ 2 (volume.restrict (openCoordinateBox a b))) :
    coordinateBoxFaceLinearMap i a b hi upper (u,v)=coordinateBoxFaceTrace i a b hi upper u v := rfl

/-- The selected coordinate-face trace of a first-order weak jet on the open box. -/
@[expose]
def weakJetBoxFaceLinearMap (i : Fin (d + 1)) (a b : Fin (d + 1) → ℝ) (hi : a i < b i)
    (upper : Bool) :
    WeakSobolevJet (d+1) 1 (volume.restrict (openCoordinateBox a b)) (openCoordinateBox a b) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (openCoordinateBox (a ∘ i.succAbove) (b ∘ i.succAbove))) :=
  (coordinateBoxFaceLinearMap i a b hi upper).comp
    (WeakSobolevJet.value.prod ((derivativeComponent (Sym.cons i Sym.nil)).comp
        (WeakSobolevJet.field 1)))

theorem weakJetBoxFaceLinearMap_apply (i : Fin (d + 1)) (a b : Fin (d + 1) → ℝ) (hi : a i < b i)
    (upper : Bool)
    (u : WeakSobolevJet (d + 1) 1 (volume.restrict (openCoordinateBox a b))
        (openCoordinateBox a b)) :
    weakJetBoxFaceLinearMap i a b hi upper u=weakJetBoxFaceTrace i a b hi upper u := rfl

end Papers.arxiv_2610_02983
