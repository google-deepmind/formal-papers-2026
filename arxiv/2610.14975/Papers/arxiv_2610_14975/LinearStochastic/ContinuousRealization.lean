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


public import Papers.arxiv_2610_14975.LinearStochastic.ContinuousSubspace
public import Papers.arxiv_2610_14975.LinearStochastic.VectorItoProduct

namespace Papers.arxiv_2610_14975

public section


open Papers.arxiv_2610_14975.MeasureTheory.Filtration (predictable_le_prod)
open _root_.MeasureTheory
open _root_.ProbabilityTheory
open _root_.Set

/-! An explicit continuous path version of a predictable L² state, including
its two separately specified endpoint values. This contains no equation or
controllability conclusion; actual SDE existence must construct this data. -/
noncomputable section
namespace LinearStochastic
open MeasureTheory ProbabilityTheory Set
open scoped _root_.NNReal
open CommonItoMultichannel

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- An almost surely continuous realization of a spacetime L² class with prescribed initial and
terminal random variables. -/
structure ContinuousRealization (T : ℝ≥0) (ξ : Ω → E)
    (X : Lp E 2 (spacetimeMeasure 𝓕 μ T)) (XT : Ω → E) where
  /-- The representative path indexed by real time and sample outcome. -/
  path : ℝ → Ω → E
  continuous : ∀ᵐ ω ∂μ, ContinuousOn (fun t => path t ω) (Icc 0 (T : ℝ))
  spacetime : Function.uncurry path =ᵐ[(volume.restrict (Ioc 0 (T : ℝ))).prod μ]
    fun z => X (z.1.toNNReal,z.2)
  initial : ξ =ᵐ[μ] path 0
  terminal : XT =ᵐ[μ] path (T : ℝ)

namespace ContinuousRealization
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ E]

/-- Subspace membership of the predictable equivalence class forces the
entire continuous version, on one event of probability one, into that space. -/
theorem path_mem (T : ℝ≥0) (hT : 0 < T) (ξ XT : Ω → E)
    (X : Lp E 2 (spacetimeMeasure 𝓕 μ T))
    (r : ContinuousRealization T ξ X XT) (V : Submodule ℝ E)
    (hX : ∀ᵐ z ∂spacetimeMeasure 𝓕 μ T, X z ∈ V) :
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 (T : ℝ), r.path t ω ∈ V := by
  have hamb := ae_of_ae_trim (predictable_le_prod 𝓕) hX
  have hreal := ((RealTimeBridge.toNNReal_measurePreserving T).prod
    (MeasurePreserving.id μ)).quasiMeasurePreserving.ae hamb
  apply ContinuousSubspace.process_mem_subspace_every_time μ T (by exact_mod_cast hT) V
    r.path r.continuous
  filter_upwards [r.spacetime,hreal] with z he hm
  change r.path z.1 z.2 = X (z.1.toNNReal,z.2) at he
  rw [he]
  exact hm

/-- Both endpoints are recovered from the continuous representative; this
does not assign endpoint values to a mere spacetime equivalence class. -/
theorem endpoints_mem (T : ℝ≥0) (hT : 0 < T) (ξ XT : Ω → E)
    (X : Lp E 2 (spacetimeMeasure 𝓕 μ T))
    (r : ContinuousRealization T ξ X XT) (V : Submodule ℝ E)
    (hX : ∀ᵐ z ∂spacetimeMeasure 𝓕 μ T, X z ∈ V) :
    (∀ᵐ ω ∂μ, ξ ω ∈ V) ∧ ∀ᵐ ω ∂μ, XT ω ∈ V := by
  have hp := r.path_mem T hT ξ XT X V hX
  constructor
  · filter_upwards [hp,r.initial] with ω hp hi
    rw [hi]
    exact hp 0 ⟨le_rfl,T.coe_nonneg⟩
  · filter_upwards [hp,r.terminal] with ω hp ht
    rw [ht]
    exact hp T ⟨T.coe_nonneg,le_rfl⟩
end ContinuousRealization
end LinearStochastic

end
end
end Papers.arxiv_2610_14975
