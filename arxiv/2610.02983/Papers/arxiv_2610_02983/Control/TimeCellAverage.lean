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

public import Papers.arxiv_2610_02983.Spatial.BoundedMultiplierAverage
public import Papers.arxiv_2610_02983.Transfer.Weights
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The original backward-Euler time cells and actual time-averaged L∞ potential. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
namespace TimeGrid

/-- The time cell open at node `i` and closed at the endpoint one time step later. -/
@[expose] def physicalTimeCell (g : TimeGrid) (i : Fin g.steps) : Set ℝ :=
  Ioc (g.nodeTime i) (g.nodeTime i+g.dt)

instance physicalTimeCell_finite (g : TimeGrid) (i : Fin g.steps) :
    IsFiniteMeasure (volume.restrict (g.physicalTimeCell i)) := by
  dsimp only [physicalTimeCell]
  infer_instance

theorem physicalTimeCell_subset (g : TimeGrid) (i : Fin g.steps) :
    g.physicalTimeCell i ⊆ Ioc 0 g.period := by
  intro t ht
  have hi : (i.val:ℝ)+1 ≤ g.steps := by exact_mod_cast i.isLt
  exact ⟨lt_of_le_of_lt (g.nodeTime_nonneg i) ht.1,
    ht.2.trans (by dsimp [nodeTime,period]; nlinarith [mul_le_mul_of_nonneg_right hi g.dt_pos.le])⟩

theorem physicalTimeCell_volume (g : TimeGrid) (i : Fin g.steps) :
    volume.real (g.physicalTimeCell i) = g.dt := by
  rw [physicalTimeCell,Real.volume_real_Ioc_of_le (by linarith [g.dt_pos])]
  ring

theorem physicalTimeCell_restrict_le (g : TimeGrid) (i : Fin g.steps) :
    volume.restrict (g.physicalTimeCell i) ≤ volume.restrict (Ioc 0 g.period) :=
  Measure.restrict_mono (g.physicalTimeCell_subset i) le_rfl

end TimeGrid

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν]

/-- The spatial multiplier obtained by averaging the space-time potential over time cell `i`. -/
@[expose] def timeCellPotential (g : TimeGrid)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod ν)) (i : Fin g.steps) :
    BoundedMultiplier ν :=
  (b.ofMeasureLE (Measure.prod_mono (g.physicalTimeCell_restrict_le i) le_rfl)).averageFirst
    g.dt g.dt_pos (by simpa only [Measure.real,Measure.restrict_apply_univ] using
      g.physicalTimeCell_volume i)

theorem timeCellPotential_value (g : TimeGrid)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod ν)) (i : Fin g.steps) (x : Ω) :
    (timeCellPotential g b i).value x = g.dt⁻¹ * ∫ t in g.physicalTimeCell i, b.value (t,x) := rfl

theorem timeCellPotential_bound (g : TimeGrid)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod ν)) (i : Fin g.steps) :
    (timeCellPotential g b i).bound = b.bound := by
  unfold timeCellPotential
  rw [BoundedMultiplier.averageFirst_bound,BoundedMultiplier.ofMeasureLE_bound]

theorem timeCellPotential_congr (g : TimeGrid)
    (b c : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod ν))
    (h : b.value =ᵐ[(volume.restrict (Ioc 0 g.period)).prod ν] c.value) (i : Fin g.steps) :
    (timeCellPotential g b i).value =ᵐ[ν] (timeCellPotential g c i).value := by
  apply BoundedMultiplier.averageFirst_congr
  exact ae_mono (Measure.prod_mono (g.physicalTimeCell_restrict_le i) le_rfl) h

theorem timeCellPotential_setIntegral [IsFiniteMeasure ν] (g : TimeGrid)
    (b : BoundedMultiplier ((volume.restrict (Ioc 0 g.period)).prod ν))
    (i : Fin g.steps) (K : Set Ω) :
    (∫ x in K, (timeCellPotential g b i).value x ∂ν) =
      g.dt⁻¹ * ∫ t in g.physicalTimeCell i, ∫ x in K, b.value (t,x) ∂ν :=
  BoundedMultiplier.averageFirst_setIntegral _ _ _ _ _

end Papers.arxiv_2610_02983
