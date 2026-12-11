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

public import Papers.arxiv_2610_02983.Continuous.GraphMeasurability
public import Papers.arxiv_2610_02983.Continuous.SobolevGraph
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Genuine graph measurability of the full weak Sobolev jet, inferred from
its scalar L² value. This does not assume a bounded inverse in the L² norm. -/
public noncomputable section

open MeasureTheory Set
namespace Papers.arxiv_2610_02983
instance spatialLp_secondCountable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [TopologicalSpace.SeparableSpace E] (ν : Measure (SpatialCoordinates d))
    [IsFiniteMeasureOnCompacts ν] : SecondCountableTopology (Lp E 2 ν) := by
  have : SigmaFinite ν := SigmaFinite.of_isFiniteMeasureOnCompacts ν
  have : IsSeparable ν := inferInstance
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact Lp.SecondCountableTopology

namespace WeakSobolevJet
variable {d n : ℕ} {ν : Measure (SpatialCoordinates d)} [IsFiniteMeasureOnCompacts ν]
  [IsLocallyFiniteMeasure ν] {S : Set (SpatialCoordinates d)}

/-- The actual scalar H representative determines a measurable jet. -/
theorem aestronglyMeasurable_of_value (hS : IsOpen S) (hν : ∀ᵐ x ∂ν, x ∈ S)
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → WeakSobolevJet d n ν S}
    (hu : AEStronglyMeasurable (fun t => value (u t)) μ) :
    AEStronglyMeasurable u μ := by
  have : SecondCountableTopology (JetFields d n ν) := inferInstance
  exact aestronglyMeasurable_of_injective_clm valueCLM (value_injective hS hν) hu
end WeakSobolevJet
end Papers.arxiv_2610_02983
