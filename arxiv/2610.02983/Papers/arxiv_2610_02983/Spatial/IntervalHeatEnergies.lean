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

public import Papers.arxiv_2610_02983.Spatial.DirichletHeatContinuity
public import Papers.arxiv_2610_02983.Weights.IntervalTimeWeight

/-! The actual heat energies for an arbitrary original interval function q,
   independent of its extension. -/
public noncomputable section

open MeasureTheory Set Filter
namespace Papers.arxiv_2610_02983.SpatialProfile
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ν : Measure Ω} (ρ : SpatialProfile ν)

theorem zero_multiplier_seminorm_eq_exp (w : TimeWeight) (t : ℝ) (u : Lp E 2 ν) :
    (ρ.multiplier w 0 t).seminorm u=(ρ.expMultiplier (w.q t)).seminorm u := by
  change ‖(ρ.multiplier w 0 t).map u‖=‖(ρ.expMultiplier (w.q t)).map u‖
  congr 1
  apply Lp.ext
  filter_upwards [(ρ.multiplier w 0 t).map_ae u,(ρ.expMultiplier (w.q t)).map_ae u] with x hx hy
  rw [hx,hy]
  simp only [multiplier,expMultiplier,Real.rpow_zero,one_mul]

theorem timeSq_eq_exp_of_eqOn (g : TimeGrid) (w : TimeWeight) (q : ℝ → ℝ)
    (he : EqOn w.q q (Icc 0 g.period)) (s : ℝ) (u : ℝ → Lp E 2 ν) :
    timeSq g w.q s (fun t => (ρ.multiplier w 0 t).seminorm) u=
      timeSq g q s (fun t => (ρ.expMultiplier (q t)).seminorm) u := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  unfold timeDensity
  rw [ρ.zero_multiplier_seminorm_eq_exp,he ⟨ht.1.le,ht.2.le⟩]

end Papers.arxiv_2610_02983.SpatialProfile

namespace Papers.arxiv_2610_02983
variable {d : ℕ} {S : Set (SpatialCoordinates d)} (hS : IsOpen S) (hd : 0 < d)
  (hb : Bornology.IsBounded S) (g : TimeGrid) (ρ : SpatialProfile (volume.restrict S))
  (q : ℝ → ℝ)

/-- The weighted state and spatial derivative functional for the interval form of the Dirichlet
heat estimate. -/
@[expose]
def dirichletIntervalHeatLeft
    (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) : ℝ :=
  timeSq g q 3 (fun t => (ρ.expMultiplier (q t)).seminorm) (g.pathL2 p.path)+
    timeSq g q 1 (fun t => (ρ.expMultiplier (q t)).seminorm)
      (dirichletPeriodicGradient hS hd hb g p)

/-- The residual and localized observation functional for the interval form of the Dirichlet
heat estimate. -/
@[expose]
def dirichletIntervalHeatRight (ε : ℝ) (W : Set (SpatialCoordinates d)) (hW : MeasurableSet W)
    (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) : ℝ :=
  timeSq g q 0 (fun t => (ρ.expMultiplier (q t)).seminorm) (ε • p.derivative+p.operatorImage)+
    timeSq g q 3 (fun t => (ρ.expMultiplier (q t)).seminorm)
      ((BoundedMultiplier.cutoff W hW).continuousLinearMap.compLp (g.pathL2 p.path))

theorem dirichletHeatLeft_eq_interval (w : TimeWeight) (he : EqOn w.q q (Icc 0 g.period))
    (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) :
    dirichletHeatLeft hS hd hb g ρ w p=dirichletIntervalHeatLeft hS hd hb g ρ q p := by
  exact congrArg₂ (fun x y : ℝ => x+y)
    (ρ.timeSq_eq_exp_of_eqOn (E := ℝ) g w q he 3 (g.pathL2 p.path))
    (ρ.timeSq_eq_exp_of_eqOn (E := DerivativeFiber d 1) g w q he 1
      (dirichletPeriodicGradient hS hd hb g p))

theorem dirichletHeatRight_eq_interval (w : TimeWeight) (he : EqOn w.q q (Icc 0 g.period))
    (ε : ℝ) (W : Set (SpatialCoordinates d)) (hW : MeasurableSet W)
    (p : (boundedDirichletOriginalForm hS hd hb).model.PeriodicGraph g) :
    dirichletHeatRight hS hd hb g ρ w ε W hW p=
      dirichletIntervalHeatRight hS hd hb g ρ q ε W hW p := by
  let r : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure := ε • p.derivative+p.operatorImage
  let o : Lp (Lp ℝ 2 (volume.restrict S)) 2 g.timeMeasure :=
    ((BoundedMultiplier.cutoff W hW).continuousLinearMap (E := ℝ)).compLp (g.pathL2 p.path)
  exact congrArg₂ (fun x y : ℝ => x+y)
    (ρ.timeSq_eq_exp_of_eqOn (E := ℝ) g w q he 0 r)
    (ρ.timeSq_eq_exp_of_eqOn (E := ℝ) g w q he 3 o)

end Papers.arxiv_2610_02983
