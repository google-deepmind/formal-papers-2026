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


import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.Probability.Process.Predictable

namespace Papers.arxiv_2610_14975

public section

open _root_.MeasureTheory

noncomputable section
namespace LinearStochastic.TrimInclusion
open MeasureTheory
open scoped _root_.NNReal
variable {α : Type*} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α]
  (ν : Measure α) (hm : m ≤ m₀) (hn : n ≤ m₀) (hmn : m ≤ n)

/-- The actual measurable-L² subspace inclusion preserves the ambient element. -/
@[expose]
def measurableInclusion : lpMeas ℝ ℝ m 2 ν →ₗᵢ[ℝ] lpMeas ℝ ℝ n 2 ν where
  toFun f := ⟨f.1, f.2.mono hmn⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Inclusion of actual trimmed L² spaces, using the canonical measurable-Lp
isometric equivalences; no arbitrary inclusion operator is supplied. -/
@[expose]
def inclusion : Lp ℝ 2 (ν.trim hm) →ₗᵢ[ℝ] Lp ℝ 2 (ν.trim hn) :=
  (lpMeasToLpTrimLie ℝ ℝ 2 ν hn).toLinearIsometry.comp
    ((measurableInclusion ν hmn).comp
      (lpMeasToLpTrimLie ℝ ℝ 2 ν hm).symm.toLinearIsometry)

theorem inclusion_ambient_ae (f : Lp ℝ 2 (ν.trim hm)) :
    (⇑(inclusion ν hm hn hmn f)) =ᵐ[ν] ⇑f := by
  exact (lpMeasToLpTrim_ae_eq hn
    (measurableInclusion ν hmn ((lpMeasToLpTrimLie ℝ ℝ 2 ν hm).symm f))).trans
    (lpTrimToLpMeas_ae_eq (𝕜 := ℝ) hm f)

/-- Predictability is monotone under inclusion of the given filtrations. -/
theorem predictable_mono {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 𝓖 : Filtration ℝ≥0 mΩ} (h : 𝓕 ≤ 𝓖) : 𝓕.predictable ≤ 𝓖.predictable := by
  apply MeasurableSpace.generateFrom_le
  rintro s (⟨A,hA,rfl⟩ | ⟨t,A,hA,rfl⟩)
  · exact measurableSet_predictable_singleton_bot_prod (h 0 A hA)
  · exact measurableSet_predictable_Ioi_prod (h t A hA)

end LinearStochastic.TrimInclusion

end
end
end Papers.arxiv_2610_14975
