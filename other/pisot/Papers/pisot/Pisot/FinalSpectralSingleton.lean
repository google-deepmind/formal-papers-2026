/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

public section

/-! # Measurable inversion on almost-everywhere singleton fibres -/

noncomputable section
open Function MeasureTheory Set
namespace Papers.pisot.Pisot.SpectralTransport

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A continuous surjection from a compact space has a measurable inverse
on any conull set of singleton fibres. On this set membership in a closed
set can be tested in its compact image. -/
theorem measurable_section_of_ae_singleton (p : C(X, Y)) (ho : Surjective p) (x₀ : X)
    (ν : Measure Y) (h : ∀ᵐ y ∂ν, ∃! x, p x = y) :
    ∃ s : Y → X, Measurable s ∧
      (∀ᵐ y ∂ν, p (s y) = y ∧ ∀ x, p x = y → s y = x) := by
  classical
  obtain ⟨B, hsub, hB, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let q := surjInv ho
  have hq (y : Y) : p (q y) = y := surjInv_eq ho y
  have huniq (y : Y) (hy : y ∉ B) : ∃! x, p x = y := by
    by_contra he
    exact hy (hsub he)
  let s (y : Y) := if y ∈ B then x₀ else q y
  refine ⟨s, measurable_of_isClosed (fun F hF => ?_), ?_⟩
  · have he : s ⁻¹' F = (Bᶜ ∩ (p '' F)) ∪ (B ∩ ((fun _ : Y => x₀) ⁻¹' F)) := by
      ext y
      by_cases hy : y ∈ B
      · simp [s, hy]
      · have hmem : q y ∈ F ↔ y ∈ p '' F := by
          refine ⟨fun hqF => ⟨_, hqF, hq y⟩, ?_⟩
          rintro ⟨a, ha, he⟩
          exact (huniq y hy).unique he (hq y) ▸ ha
        simp [s, hy, hmem]
    rw [he]
    exact (hB.compl.inter (hF.isCompact.image p.continuous).isClosed.measurableSet).union
      (hB.inter (measurable_const hF.measurableSet))
  · filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    have hy' : y ∉ B := hy
    simp only [s, ite_eq_right hy']
    exact ⟨hq y, fun x hx => (huniq y hy').unique (hq y) hx⟩

/-- Pullback along an a.e. one-to-one compact factor is onto on complex L².
This version works with any prescribed probability pushforward, and even
with measures of arbitrary total mass. -/
theorem surjective_compMeasurePreserving_of_ae_singleton
    (p : C(X, Y)) (ho : Surjective p) (x₀ : X) {μ : Measure X} {ν : Measure Y}
    (hp : MeasurePreserving p μ ν) (h : ∀ᵐ y ∂ν, ∃! x, p x = y) :
    Surjective (Lp.compMeasurePreservingₗᵢ ℂ p hp : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ) := by
  obtain ⟨s, hs, hinv⟩ := measurable_section_of_ae_singleton p ho x₀ ν h
  have hleft : (s ∘ p) =ᵐ[μ] id := by
    filter_upwards [hp.quasiMeasurePreserving.tendsto_ae hinv] with x hx
    exact hx.2 x rfl
  have hsm : MeasurePreserving s ν μ := ⟨hs, by
    rw [← hp.map_eq, Measure.map_map hs hp.measurable, Measure.map_congr hleft, Measure.map_id]⟩
  intro f
  refine ⟨Lp.compMeasurePreserving s hsm f, ?_⟩
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  exact Lp.ext ((Lp.coeFn_compMeasurePreserving f (hsm.comp hp)).trans (hleft.fun_comp f))

/-- The forward operation of this isometric equivalence is pullback by the
specified factor. -/
def l2EquivOfAESingleton (p : C(X, Y)) (ho : Surjective p) (x₀ : X)
    {μ : Measure X} {ν : Measure Y} (hp : MeasurePreserving p μ ν)
    (h : ∀ᵐ y ∂ν, ∃! x, p x = y) : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective _ (surjective_compMeasurePreserving_of_ae_singleton p ho x₀ hp h)

end Papers.pisot.Pisot.SpectralTransport
