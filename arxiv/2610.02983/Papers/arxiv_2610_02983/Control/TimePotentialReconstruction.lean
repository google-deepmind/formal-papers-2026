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

public import Papers.arxiv_2610_02983.Control.TimeCellReconstruction
public import Papers.arxiv_2610_02983.Spatial.FiniteCellMultiplier

/-! The original finite-element potential: actual time averages, constant on each time cell. -/
public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]

/-- The space-time multiplier obtained by averaging the potential in each physical time cell and
extending that average across the cell. -/
@[expose]
def timeReconstructedPotential (g : TimeGrid)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod ν)) :
    BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod ν) where
  value z := finiteCellFunction g.physicalTimeCell (fun i =>
      (timeCellPotential g b i).value z.2) z.1
  measurable := by
    change AEStronglyMeasurable (fun z : ℝ × Ω => ∑ i,
      (g.physicalTimeCell i).indicator (fun _ => (timeCellPotential g b i).value z.2) z.1)
      ((volume.restrict (Ioc 0 g.period)).prod ν)
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have he : (fun z : ℝ × Ω => (g.physicalTimeCell i).indicator
        (fun _ => (timeCellPotential g b i).value z.2) z.1)=
      (Prod.fst ⁻¹' g.physicalTimeCell i).indicator (fun z => (timeCellPotential g b i).value z.2)
        := by
      funext z
      by_cases hz : z.1 ∈ g.physicalTimeCell i <;> simp [hz]
    rw [he]
    exact ((timeCellPotential g b i).measurable.comp_quasiMeasurePreserving
        quasiMeasurePreserving_snd).indicator
      (measurableSet_Ioc.preimage measurable_fst)
  bound := b.bound
  bound_nonneg := b.bound_nonneg
  bounded := by
    have hc : ∀ i, ∀ᵐ x ∂ν, |(timeCellPotential g b i).value x| ≤ b.bound := by
      intro i
      simpa only [timeCellPotential_bound] using (timeCellPotential g b i).bounded
    filter_upwards [quasiMeasurePreserving_snd.ae (ae_all_iff.mpr hc)] with z hz
    exact finiteCellFunction_bound _ g.physicalTimeCell_disjoint _ b.bound_nonneg hz z.1

theorem timeReconstructedPotential_bound (g : TimeGrid)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod ν)) :
    (timeReconstructedPotential g b).bound=b.bound := rfl

theorem timeReconstructedPotential_on_cell (g : TimeGrid)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod ν))
    (i : Fin g.steps) {t : ℝ} (ht : t ∈ g.physicalTimeCell i) (x : Ω) :
    (timeReconstructedPotential g b).value (t,x)=(timeCellPotential g b i).value x :=
  finiteCellFunction_on_cell _ g.physicalTimeCell_disjoint _ i ht

/-- The piecewise constant reconstruction of the cell-averaged potential on the fixed interval
(0, T]. -/
@[expose]
def fixedTimePotential (T : ℝ) (g : TimeGrid) (hT : g.period = T)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod ν)) :
    BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod ν) := by
  subst T
  exact timeReconstructedPotential g b

theorem fixedTimePotential_bound (T : ℝ) (g : TimeGrid) (hT : g.period = T)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod ν)) :
    (fixedTimePotential T g hT b).bound=b.bound := by
  subst T
  rfl

theorem fixedTimePotential_value (T : ℝ) (g : TimeGrid) (hT : g.period = T)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 T)).prod ν)) (t : ℝ) (x : Ω) :
    (fixedTimePotential T g hT b).value (t,x)=
      finiteCellFunction g.physicalTimeCell (fun i => g.dt⁻¹*∫ s in g.physicalTimeCell i,
        b.value (s,x)) t := by
  subst T
  rfl

end Papers.arxiv_2610_02983
