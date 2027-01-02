/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.PenaltyTraceComparison
import Mathlib.Tactic

/-! # Lipschitz continuity on the penalty search set for either centering -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open MeasureTheory
open scoped NNReal

variable {n p q : ℕ} {Ω : Type*}
local notation "J" => Fin p ⊕ Fin q

/-- For any fixed raw sample and either centering convention, every entry is
Lipschitz on the entire search set. The set need not be convex or separated,
and the same constant applies to every choice of the observations. -/
theorem smoothedRidgeTraceMatrix_penalty_lipschitzOnWith
    (R : Fin n → Ω → EuclideanSpace ℝ J) (m : EuclideanSpace ℝ J) (c : Bool) (ω : Ω)
    (dim : 2 ≤ Fintype.card J) {ℓ η D : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    (hD : ((p:ℝ)+q)/n ≤ D) (K : Set (ℝ × ℝ))
    (hK : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2) (i j : Fin 2) :
    LipschitzOnWith (Real.toNNReal (4*D/(ℓ*η^2)))
      (fun z : ℝ × ℝ ↦ smoothedRidgeTraceMatrix n (empiricalGram (ccaAnalysisRows R m c ω))
        dim z.1 z.2 η i j) K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz z' hz'
  have hD₀ : 0 ≤ D := (by positivity : 0 ≤ ((p:ℝ)+q)/n).trans hD
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  exact smoothedRidgeTraceMatrix_penalty_sub_le _ dim z z' hℓ hη hD
    (hK z hz).1 (hK z hz).2 (hK z' hz').1 (hK z' hz').2 i j

/-- If the entries are integrable at each penalty pair, their expectations
inherit the same deterministic Lipschitz constant. -/
theorem expected_smoothedRidgeTraceMatrix_penalty_lipschitzOnWith [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Fin n → Ω → EuclideanSpace ℝ J)
    (m : EuclideanSpace ℝ J) (c : Bool) (dim : 2 ≤ Fintype.card J)
    {ℓ η D : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) (hD : ((p:ℝ)+q)/n ≤ D)
    (K : Set (ℝ × ℝ)) (hK : ∀ z ∈ K, ℓ ≤ z.1 ∧ ℓ ≤ z.2) (i j : Fin 2) :
    let G := fun (z : ℝ × ℝ) (ω : Ω) ↦ smoothedRidgeTraceMatrix n
      (empiricalGram (ccaAnalysisRows R m c ω)) dim z.1 z.2 η i j
    (∀ z ∈ K, Integrable (G z) P) →
      LipschitzOnWith (Real.toNNReal (4*D/(ℓ*η^2))) (fun z ↦ ∫ ω, G z ω ∂P) K := by
  intro G hint
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz z' hz'
  rw [Real.dist_eq, ← integral_sub (hint z hz) (hint z' hz'), ← Real.norm_eq_abs]
  have bound (ω : Ω) : ‖G z ω - G z' ω‖ ≤
      (Real.toNNReal (4*D/(ℓ*η^2)) : ℝ) * dist z z' := by
    simpa only [dist_eq_norm] using
      (smoothedRidgeTraceMatrix_penalty_lipschitzOnWith R m c ω dim hℓ hη hD K hK i j).dist_le_mul
        z hz z' hz'
  simpa using norm_integral_le_of_norm_le_const (μ := P) (f := fun ω ↦ G z ω - G z' ω)
    (ae_of_all P bound)

end Papers.arxiv_2612_50207
