/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Null sets detected by one-dimensional sections -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set Filter

/-- A measurable event is null if a family of changes of variables meets it at
countably many parameter values for each input. Each transformed volume must
dominate the original volume. -/
theorem volume_null_of_countable_sections {D : Type*} [MeasureSpace D]
    [SigmaFinite (volume : Measure D)] (T : ℝ → D → D) (E : Set D)
    (hm : Measurable (Function.uncurry T)) (he : MeasurableSet E)
    (hmap : ∀ r, (volume : Measure D) ≪ volume.map (T r))
    (hsec : ∀ d, {r | T r d ∈ E}.Countable) : (volume : Measure D) E = 0 := by
  have ha : ∀ᵐ r : ℝ, ∀ᵐ d : D, T r d ∉ E := by
    apply (Measure.ae_ae_comm (p := fun r d ↦ T r d ∉ E) ((hm he).compl)).2
    exact .of_forall fun d ↦ by simpa only [ae_iff, not_not] using (hsec d).measure_zero volume
  obtain ⟨r,hr⟩ := ha.exists
  apply hmap r
  have hmr : Measurable (T r) := hm.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hmr he]
  change (volume : Measure D) {d | T r d ∈ E} = 0
  simpa only [ae_iff, not_not] using hr

/-- An invertible real linear change of coordinates preserves the null sets of volume. -/
theorem volume_ac_map_linearEquiv {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [MeasureSpace D] [BorelSpace D]
    [(volume : Measure D).IsAddHaarMeasure] (L : D ≃ₗ[ℝ] D) :
    (volume : Measure D) ≪ volume.map L := by
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := L.isUnit_det'.ne_zero
  change (volume : Measure D) ≪ volume.map L.toLinearMap
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
  apply Measure.absolutelyContinuous_smul
  positivity

end Papers.arxiv_2612_50207
