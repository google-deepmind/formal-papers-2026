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

public import Papers.arxiv_2610_02983.Spatial.DirichletPeriodicGradient
public import Papers.arxiv_2610_02983.Spatial.WeightedTimeContinuity
public import Papers.arxiv_2610_02983.Spatial.BoxClassicalTimeDensity

/-! Continuity of the four genuine weighted heat energies on the full original periodic graph. -/
public noncomputable section

open MeasureTheory Set Filter
open scoped Topology
namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hb : Bornology.IsBounded S) (g : TimeGrid) (ρ : SpatialProfile (volume.restrict S))
  (w : TimeWeight)

/-- The weighted state and spatial derivative terms on the left of the Dirichlet heat estimate. -/
@[expose]
def dirichletHeatLeft (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) : ℝ :=
  timeSq g w.q 3 (fun t => (ρ.multiplier w 0 t).seminorm) (g.pathL2 p.path) +
    timeSq g w.q 1 (fun t => (ρ.multiplier w 0 t).seminorm)
      (dirichletPeriodicGradient hS hd hb g p)

/-- The weighted residual and localized observation terms on the right of the Dirichlet heat
estimate. -/
@[expose] def dirichletHeatRight (ε : ℝ) (W : Set (SpatialCoordinates d)) (hW : MeasurableSet W)
    (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) : ℝ :=
  timeSq g w.q 0 (fun t => (ρ.multiplier w 0 t).seminorm) (ε • p.derivative+p.operatorImage) +
    timeSq g w.q 3 (fun t => (ρ.multiplier w 0 t).seminorm)
      ((BoundedMultiplier.cutoff W hW).continuousLinearMap.compLp (g.pathL2 p.path))

theorem continuous_dirichletHeatLeft (hq : AEStronglyMeasurable w.q g.timeMeasure) :
    Continuous (dirichletHeatLeft hS hd hb g ρ w) := by
  let B := (boundedDirichletOriginalForm hS hd hb).model
  exact ((ρ.continuous_timeSq g w 0 hq 3).comp
    (g.fieldsValue.comp (B.periodicGraphSubmodule g).subtypeL).continuous).add
      ((ρ.continuous_timeSq g w 0 hq 1).comp (dirichletPeriodicGradient hS hd hb g).continuous)

theorem continuous_dirichletHeatRight (hq : AEStronglyMeasurable w.q g.timeMeasure)
    (ε : ℝ) (W : Set (SpatialCoordinates d)) (hW : MeasurableSet W) :
    Continuous (dirichletHeatRight hS hd hb g ρ w ε W hW) := by
  let B := (boundedDirichletOriginalForm hS hd hb).model
  let v := g.fieldsValue.comp (B.periodicGraphSubmodule g).subtypeL
  let r := (ε • g.fieldsDerivative+g.fieldsOperator).comp (B.periodicGraphSubmodule g).subtypeL
  let o := ((BoundedMultiplier.cutoff W hW).continuousLinearMap.compLpL 2 g.timeMeasure).comp v
  exact ((ρ.continuous_timeSq g w 0 hq 0).comp r.continuous).add
    ((ρ.continuous_timeSq g w 0 hq 3).comp o.continuous)

/-- This transfer lemma leaves the smooth CE premise explicit; it introduces no new constant. -/
theorem box_dirichletHeat_le_of_classical (a b : Fin d → ℝ) (hpos : ∀ i, a i < b i)
    (ρ : SpatialProfile (volume.restrict (openCoordinateBox a b)))
    (hq : AEStronglyMeasurable w.q g.timeMeasure)
    (ε C : ℝ) (W : Set (SpatialCoordinates d)) (hW : MeasurableSet W)
    (hCE : ∀ p ∈ classicalDirichletTimeCore (openCoordinateBox_isOpen a b) hd
        (openCoordinateBox_isBounded a b) g,
      dirichletHeatLeft (openCoordinateBox_isOpen a b) hd
          (openCoordinateBox_isBounded a b) g ρ w p ≤
        C * dirichletHeatRight (openCoordinateBox_isOpen a b) hd (openCoordinateBox_isBounded a b)
          g ρ w ε W hW p) :
    ∀ p, dirichletHeatLeft (openCoordinateBox_isOpen a b) hd
        (openCoordinateBox_isBounded a b) g ρ w p ≤
      C*dirichletHeatRight (openCoordinateBox_isOpen a b) hd (openCoordinateBox_isBounded a b)
        g ρ w ε W hW p := by
  intro p
  have hc := isClosed_le
    (continuous_dirichletHeatLeft (openCoordinateBox_isOpen a b) hd
        (openCoordinateBox_isBounded a b)
      g ρ w hq)
    ((continuous_dirichletHeatRight (openCoordinateBox_isOpen a b) hd
        (openCoordinateBox_isBounded a b)
      g ρ w hq ε W hW).const_mul C)
  exact closure_minimal (fun x hx => hCE x hx) hc
    (box_classicalDirichletTimeCore_dense hd a b hpos g p)

end Papers.arxiv_2610_02983
