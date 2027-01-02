/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianFittedTraceConcentration
public import Papers.arxiv_2612_50207.PenaltyTraceLipschitz
import Mathlib.Topology.Order.IsLUB

/-! # Measurability of the centered trace supremum -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory ProbabilityTheory Set TopologicalSpace Matrix

/-- A continuous sample path on a compact separable parameter space has the same
supremum on a fixed countable dense subset. Hence pointwise a.e. measurability
suffices for measurability of the supremum up to completion. -/
theorem aemeasurable_compact_ciSup_of_continuous {T Ω : Type*} [TopologicalSpace T]
    [SeparableSpace T] [CompactSpace T] [MeasurableSpace Ω] {P : Measure Ω}
    (F : T → Ω → ℝ) (hm : ∀ z, AEMeasurable (F z) P)
    (hc : ∀ ω, Continuous (fun z ↦ F z ω)) :
    AEMeasurable (fun ω ↦ ⨆ z, F z ω) P := by
  obtain ⟨D, hcnt, hd⟩ := exists_countable_dense T
  let : Countable D := hcnt.to_subtype
  have hD : AEMeasurable (fun ω ↦ ⨆ d : D, F d.val ω) P :=
    AEMeasurable.iSup (fun d : D ↦ hm d.val)
  exact hD.congr (ae_of_all P fun ω ↦ hd.ciSup (hc ω) (isCompact_range (hc ω)).bddAbove)

variable {n p q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "J" => Fin p ⊕ Fin q

/-- Each centered trace entry has an a.e. measurable supremum in absolute value
on a compact penalty set as soon as its values are integrable at fixed penalties. -/
theorem centeredTraceSup_aemeasurable_of_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → EuclideanSpace ℝ J) (m : EuclideanSpace ℝ J) (c : Bool)
    (dim : 2 ≤ Fintype.card J) {ℓ η D : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (hD : ((p:ℝ)+q)/n ≤ D) (i j : Fin 2) (K : Set (ℝ × ℝ)) (hcompact : IsCompact K)
    (hK : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2) :
    let G := fun (z : ℝ × ℝ) (ω : Ω) ↦ smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows R m c ω)) dim z.1 z.2 η i j
    (∀ z ∈ K, Integrable (G z) P) →
      AEMeasurable (fun ω ↦ ⨆ z : K, |G z.val ω - ∫ w, G z.val w ∂P|) P := by
  intro G hI
  let : CompactSpace K := isCompact_iff_compactSpace.mp hcompact
  apply aemeasurable_compact_ciSup_of_continuous
  · intro z
    exact continuous_abs.measurable.comp_aemeasurable
      ((hI z.val z.property).aemeasurable.sub aemeasurable_const)
  · intro ω
    have ho := (smoothedRidgeTraceMatrix_penalty_lipschitzOnWith R m c ω dim hℓ hη hD K hK i j
      ).continuousOn.domRestrict
    have he := (expected_smoothedRidgeTraceMatrix_penalty_lipschitzOnWith P R m c dim hℓ hη hD
      K hK i j hI).continuousOn.domRestrict
    exact (ho.sub he).abs

/-- For independent Gaussian rows, fixed-penalty integrability and the observed and
expected penalty Lipschitz bounds give a.e. measurability for either centering. -/
theorem gaussian_centeredTraceSup_aemeasurable (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Fin n → Ω → EuclideanSpace ℝ J) (m : EuclideanSpace ℝ J) (S : Matrix J J ℝ)
    (hS : S.PosSemidef) (hi : iIndepFun R P) (hlaw : ∀ k, HasLaw (R k) (multivariateGaussian m S) P)
    (hn : 0 < n) (dim : 2 ≤ Fintype.card J) {ℓ η D M : ℝ}
    (hℓ : 0 < ℓ) (hη : 0 < η) (hη' : η ≤ 1) (hD : ((p:ℝ)+q)/n ≤ D)
    (hM : 0 < M) (hSM : Matrix.instL2OpNormedAddCommGroup.norm S ≤ M)
    (c : Bool) (i j : Fin 2) (K : Set (ℝ × ℝ)) (hcompact : IsCompact K)
    (hK : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2) :
    let G := fun (z : ℝ × ℝ) (ω : Ω) ↦ smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows R m c ω)) dim z.1 z.2 η i j
    AEMeasurable (fun ω ↦ ⨆ z : K, |G z.val ω - ∫ w, G z.val w ∂P|) P := by
  apply centeredTraceSup_aemeasurable_of_integrable P R m c dim hℓ hη hD i j K hcompact hK
  intro z hz
  exact (gaussian_smoothedRidgeTraceMatrix_entry_tail P R m S hS hi hlaw hn dim hℓ
    (hK z hz).1 (hK z hz).2 hη hη' hD hM hSM c i j).1

end Papers.arxiv_2612_50207
