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

public import Papers.arxiv_2610_02983.Spatial.BoxIntervalWeakHeat
public import Papers.arxiv_2610_02983.Spatial.WeakTrajectoryHeatEnergies

/-! The box estimate stated directly for every original weak trajectory and original C² interval
   weight. -/
public noncomputable section

open MeasureTheory Set
open scoped ContDiff
namespace Papers.arxiv_2610_02983
variable {d : ℕ}

theorem box_original_weak_C2_heat_both_signs (a b : Fin (d + 1) → ℝ) (hpos : ∀ i, a i < b i)
    {W : Set (SpatialCoordinates (d + 1))} (hW : IsOpen W) (hne : W.Nonempty)
    (hWS : W ⊆ openCoordinateBox a b) :
    ∃ (c : SpatialCoordinates (d+1)) (l β qc C : ℝ), c ∈ W ∧ ∃ hl : 1 ≤ l,
      0 < β ∧ β ≤ 1 ∧ 1 ≤ qc ∧ 0 < C ∧
      (∀ x, -2 < interiorCarlemanProfile c l x ∧ interiorCarlemanProfile c l x ≤ -1) ∧
      ∀ (g : TimeGrid) (q : ℝ → ℝ), ContDiffOn ℝ 2 q (Icc 0 g.period) →
      q 0=q g.period →
      derivWithin q (Icc 0 g.period) 0=derivWithin q (Icc 0 g.period) g.period →
      derivWithin (derivWithin q (Icc 0 g.period)) (Icc 0 g.period) 0=
        derivWithin (derivWithin q (Icc 0 g.period)) (Icc 0 g.period) g.period →
      (∀ t ∈ Icc 0 g.period, qc ≤ q t) →
      (∀ t ∈ Icc 0 g.period, |derivWithin q (Icc 0 g.period) t| ≤ β*(q t)^2) →
      (∀ t ∈ Icc 0 g.period,
        |derivWithin (derivWithin q (Icc 0 g.period)) (Icc 0 g.period) t| ≤ β^2*(q t)^3) →
      ∀ ε : ℝ, (ε=1 ∨ ε=-1) →
      let B := (boundedDirichletOriginalForm (openCoordinateBox_isOpen a b) (Nat.zero_lt_succ d)
        (openCoordinateBox_isBounded a b)).model
      let ρ := interiorSpatialProfile (volume.restrict (openCoordinateBox a b)) c
          (zero_le_one.trans hl)
      ∀ u : PeriodicWeakTrajectory g B.domain B.operator,
        timeSq g q 3 (fun t => (ρ.expMultiplier (q t)).seminorm) u.value+
          timeSq g q 1 (fun t => (ρ.expMultiplier (q t)).seminorm)
            (fun t => WeakSobolevJet.field 1 (dirichletDomainJet (openCoordinateBox_isOpen a b)
              (Nat.zero_lt_succ d) (openCoordinateBox_isBounded a b) (u.domainValue t))) ≤
        C*(timeSq g q 0 (fun t => (ρ.expMultiplier (q t)).seminorm)
            (fun t => ε • u.derivative t+B.operator (u.domainValue t))+
          timeSq g q 3 (fun t => (ρ.expMultiplier (q t)).seminorm)
            (fun t => (BoundedMultiplier.cutoff W hW.measurableSet).map (u.value t))) := by
  have bound := box_weak_interval_C2_gaussian_heat_both_signs a b hpos hW hne hWS
  refine bound.imp fun c shape => ?_
  refine shape.imp fun l weight => ?_
  refine weight.imp fun β threshold => ?_
  refine threshold.imp fun qc constant => ?_
  refine constant.imp fun C profile => ?_
  refine ⟨profile.1,?_⟩
  refine profile.2.imp fun hl spec => ?_
  obtain ⟨hβ,hβ1,hqc,hC,hρ,hweak⟩ := spec
  refine ⟨hβ,hβ1,hqc,hC,hρ,?_⟩
  intro g q hq he0 he1 he2 hqmin hq1 hq2 ε hε
  dsimp only
  intro u
  have hh := hweak g q hq he0 he1 he2 hqmin hq1 hq2 ε hε u.toPeriodicGraph
  let ρ := interiorSpatialProfile (volume.restrict (openCoordinateBox a b)) c
    (zero_le_one.trans hl)
  have left := dirichletIntervalHeatLeft_trajectory (openCoordinateBox_isOpen a b)
    (Nat.zero_lt_succ d) (openCoordinateBox_isBounded a b) g u ρ q
  have right := dirichletIntervalHeatRight_trajectory (openCoordinateBox_isOpen a b)
    (Nat.zero_lt_succ d) (openCoordinateBox_isBounded a b) g u ρ q ε W hW.measurableSet
  exact left.symm.le.trans (hh.trans_eq (congrArg (C*·) right))

end Papers.arxiv_2610_02983
