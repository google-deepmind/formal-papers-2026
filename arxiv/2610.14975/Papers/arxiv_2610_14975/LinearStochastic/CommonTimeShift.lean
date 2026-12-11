module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright 2026 Yu Wang and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/


public import Papers.arxiv_2610_14975.LinearStochastic.CommonFiltrationCompletion
public import Papers.arxiv_2610_14975.LinearStochastic.ProgressivePredictable

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! Deterministic restarts on the original probability space and common
filtration. Only Brownian and measurability data are transported here; integral
concatenation is a separate statement. -/
noncomputable section
namespace LinearStochastic.CommonTimeShift
open MeasureTheory ProbabilityTheory Set
open CommonItoIsometry
open scoped _root_.NNReal
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The actual original filtration seen after deterministic time a. -/
@[expose] def filtration (𝓕 : Filtration ℝ≥0 mΩ) (a : ℝ≥0) : Filtration ℝ≥0 mΩ where
  seq t := 𝓕 (a+t)
  mono' _ _ h := 𝓕.mono (add_le_add le_rfl h)
  le' t := 𝓕.le (a+t)

/-- Actual future increments, on the same Ω and measure. -/
@[expose] def driver (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  W (a+t) ω - W a ω

instance complete (𝓕 : Filtration ℝ≥0 mΩ) [𝓕.IsComplete μ] (a : ℝ≥0) :
    (filtration 𝓕 a).IsComplete μ where
  measurableSet_of_null {_s} hs t := Filtration.IsComplete.measurableSet_of_null hs (a+t)

/-- Whole future-increment independence transports exactly, with no canonical
sample-space replacement and no assumed stochastic-integral property. -/
theorem forwardIndependent {W : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}
    [hF : ForwardIndependent W 𝓕 μ] (a : ℝ≥0) :
    ForwardIndependent (driver W a) (filtration 𝓕 a) μ where
  adapted t := (hF.adapted (a+t)).sub ((hF.adapted a).mono (𝓕.mono (le_add_right le_rfl)))
  indep s := by
    have he : (fun ω u ↦ driver W a (s+u) ω - driver W a s ω) =
        (fun ω u ↦ W ((a+s)+u) ω - W (a+s) ω) := by
      funext ω u
      simp only [driver,add_assoc]
      ring
    change Indep (𝓕 (a+s)) (MeasurableSpace.comap _ inferInstance) μ
    rw [he]
    exact hF.indep (a+s)

theorem preBrownian {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (a : ℝ≥0) :
    IsPreBrownianReal (driver W a) μ := hW.shift a

theorem continuous_driver {W : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous fun t ↦ W t ω) (a : ℝ≥0) :
    ∀ ω, Continuous fun t ↦ driver W a t ω := fun ω ↦
  ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const

/-- Ordinary progressive controls remain progressive for the actual shifted
filtration, proved on the defining restricted product spaces. -/
theorem progressive {E : Type*} [MeasurableSpace E] {R : ℝ≥0 → Ω → E}
    {𝓕 : Filtration ℝ≥0 mΩ} (hR : IsProgressive 𝓕 R) (a : ℝ≥0) :
    IsProgressive (filtration 𝓕 a) (fun t ω ↦ R (a+t) ω) := by
  intro t
  have he : (fun p : Iic t × Ω ↦ R (a+p.1.val) p.2) =
      (fun p : Iic (a+t) × Ω ↦ R p.1.val p.2) ∘
        (fun p : Iic t × Ω ↦ ((⟨a+p.1.val,show a+p.1.val ≤
          a+t from add_le_add le_rfl p.1.property⟩ : Iic (a+t)),p.2)) := rfl
  rw [he]
  exact (hR (a+t)).comp
    ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).subtype_mk.prodMk
        measurable_snd)

/-- The strong version also transports, without a separability assumption. -/
theorem stronglyProgressive {E : Type*} [TopologicalSpace E] {R : ℝ≥0 → Ω → E}
    {𝓕 : Filtration ℝ≥0 mΩ} (hR : IsStronglyProgressive 𝓕 R) (a : ℝ≥0) :
    IsStronglyProgressive (filtration 𝓕 a) (fun t ω ↦ R (a+t) ω) := by
  intro t
  have he : (fun p : Iic t × Ω ↦ R (a+p.1.val) p.2) =
      (fun p : Iic (a+t) × Ω ↦ R p.1.val p.2) ∘
        (fun p : Iic t × Ω ↦ ((⟨a+p.1.val,show a+p.1.val ≤
          a+t from add_le_add le_rfl p.1.property⟩ : Iic (a+t)),p.2)) := rfl
  rw [he]
  exact (hR (a+t)).comp_measurable
    ((measurable_const.add (measurable_subtype_coe.comp measurable_fst)).subtype_mk.prodMk
        measurable_snd)
end LinearStochastic.CommonTimeShift

end
end
end Papers.arxiv_2610_14975
