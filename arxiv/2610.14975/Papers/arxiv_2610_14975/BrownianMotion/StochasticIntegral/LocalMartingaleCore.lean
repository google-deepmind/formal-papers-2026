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
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/- This submission modified the file for the Formal Papers namespace and module system. -/


/- Vendored from BrownianMotion 5c2a915460b5 for Lean 4.36. See provenance.json. -/

public import Papers.arxiv_2610_14975.BrownianMotion.Auxiliary.IsStoppingTime
public import Papers.arxiv_2610_14975.BrownianMotion.Auxiliary.Martingale
public import Papers.arxiv_2610_14975.BrownianMotion.StochasticIntegral.Locally
public import Papers.arxiv_2610_14975.BrownianMotion.StochasticIntegral.OptionalSamplingCore

namespace Papers.arxiv_2610_14975

open Papers.arxiv_2610_14975

/-! # Local (sub)martingales

-/

public section

open _root_.MeasureTheory Filter TopologicalSpace Function
open Papers.arxiv_2610_14975.MeasureTheory
open scoped _root_.ENNReal

namespace ProbabilityTheory
open _root_.ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} {𝓕 : Filtration ι mΩ}

/-- A stochastic process is a local martingale if it satisfies the martingale property locally. -/
def IsLocalMartingale (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω := by volume_tac) :
    Prop :=
  Locally (fun X ↦ Martingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) 𝓕 X P

/-- A stochastic process is a local submartingale if it satisfies the submartingale property
locally. -/
def IsLocalSubmartingale [LE E] (X : ι → Ω → E) (𝓕 : Filtration ι mΩ)
    (P : Measure Ω := by volume_tac) : Prop :=
  Locally (fun X ↦ Submartingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) 𝓕 X P

lemma Martingale.IsLocalMartingale (hX : Martingale X 𝓕 P) (hC : ∀ ω, IsCadlag (X · ω)) :
    IsLocalMartingale X 𝓕 P :=
  .of_prop ⟨hX, hC⟩

lemma Submartingale.IsLocalSubmartingale [LE E]
    (hX : Submartingale X 𝓕 P) (hC : ∀ ω, IsCadlag (X · ω)) :
    IsLocalSubmartingale X 𝓕 P :=
  .of_prop ⟨hX, hC⟩

variable [SecondCountableTopology ι]

lemma IsLocalMartingale.locally_isStronglyProgressive [MeasurableSpace ι] [BorelSpace ι]
    (hX : IsLocalMartingale X 𝓕 P) :
    Locally (IsStronglyProgressive 𝓕) 𝓕 X P :=
  Locally.mono (fun _ ⟨hX, hC⟩ ↦ hX.stronglyAdapted.isStronglyProgressive_of_rightContinuous
    (fun ω ↦ (hC ω).isRightContinuous)) hX

lemma IsLocalSubmartingale.locally_isStronglyProgressive [MeasurableSpace ι] [BorelSpace ι] [LE E]
    (hX : IsLocalSubmartingale X 𝓕 P) :
    Locally (IsStronglyProgressive 𝓕) 𝓕 X P :=
  Locally.mono (fun _ ⟨hX, hC⟩ ↦ hX.stronglyAdapted.isStronglyProgressive_of_rightContinuous
    (fun ω ↦ (hC ω).isRightContinuous)) hX

variable [PseudoMetrizableSpace ι]

omit [NormedSpace ℝ E] in
lemma _root_.Papers.arxiv_2610_14975.MeasureTheory.StronglyAdapted.stoppedProcess_indicator
    (hX : StronglyAdapted 𝓕 X) (hC : ∀ ω, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    StronglyAdapted 𝓕 (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ) := by
  borelize ι
  exact (isStable_isStronglyProgressive X (hX.isStronglyProgressive_of_rightContinuous hC)
    τ hτ).stronglyAdapted

variable [IsFiniteMeasure P] [Approximable 𝓕 P]

lemma _root_.Papers.arxiv_2610_14975.MeasureTheory.Martingale.stoppedProcess_indicator
  [CompleteSpace E]
    (hX : Martingale X 𝓕 P) (hC : ∀ ω, IsRightContinuous (X · ω))
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ) :
    Martingale (stoppedProcess (fun i ↦ {ω | ⊥ < τ ω}.indicator (X i)) τ) 𝓕 P :=
  (hX.indicator (hτ.measurableSet_gt _)).stoppedProcess
    (fun ω ↦ rightContinuous_indicator hC _ ω) hτ

/-- Càdlàg martingales are a stable class. -/
lemma isStable_martingale [CompleteSpace E] :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ Martingale X 𝓕 P ∧ ∀ ω, IsCadlag (X · ω)) :=
  fun X ⟨hX, hC⟩ τ hτ ↦ ⟨hX.stoppedProcess_indicator (fun ω ↦ (hC ω).isRightContinuous) hτ,
    isStable_isCadlag X hC τ hτ⟩

end ProbabilityTheory
end
end Papers.arxiv_2610_14975
