/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CoefficientOuterPerturbation
import Mathlib.Tactic

/-! # Continuity of the squared norms of the leading ridge coefficient blocks -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Matrix WithLp
open scoped Topology Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ

/-- At a penalty pair with a positive leading gap, both squared block norms
are continuous. This does not require a continuous choice of eigenvector sign. -/
theorem selectedRidgeBlockNormSq_continuousAt (S : M) (hS : S.PosSemidef)
    (dim : 2 ≤ Fintype.card I) {z : ℝ × ℝ} (hx : 0 < z.1) (hy : 0 < z.2)
    (hgap : 0 < leadingRidgeGap dim z.1 z.2 S) :
    let w := fun t : ℝ × ℝ ↦ selectedRidgeDirection t.1 t.2 ((0 : Fin 2).castLE dim) S
    ContinuousAt (fun t ↦ ‖toLp 2 (w t ∘ Sum.inl)‖ ^ 2) z ∧
      ContinuousAt (fun t ↦ ‖toLp 2 (w t ∘ Sum.inr)‖ ^ 2) z := by
  intro w
  let O (t : ℝ × ℝ) := ridgeCoefficientOuter S dim t.1 t.2
  let ℓ := min z.1 z.2 / 2
  have hm := lt_min hx hy
  have hℓ : 0 < ℓ := half_pos hm
  have h₁ : ℓ < z.1 := (half_lt_self hm).trans_le (min_le_left _ _)
  have h₂ : ℓ < z.2 := (half_lt_self hm).trans_le (min_le_right _ _)
  let K := coefficientOuterLipschitzBound ‖S‖ ℓ (leadingRidgeGap dim z.1 z.2 S)
  have hO : ContinuousAt O z := by
    apply tendsto_iff_dist_tendsto_zero.2
    have hK : Tendsto (fun t : ℝ × ℝ ↦ K * dist z t) (𝓝 z) (𝓝 0) := by
      simpa only [dist_self, mul_zero] using
        (show Continuous (fun t : ℝ × ℝ ↦ K * dist z t) by fun_prop).tendsto z
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK
      (.of_forall fun _ ↦ dist_nonneg) ?_
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually_const_lt h₁,
      continuous_snd.continuousAt.tendsto.eventually_const_lt h₂] with t ht₁ ht₂
    rw [dist_comm (O t), dist_eq_norm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact ridgeCoefficientOuter_sub_opNorm_le_penalty S hS dim le_rfl hgap hℓ
      h₁.le h₂.le ht₁.le ht₂.le le_rfl
  have block {m : ℕ} (f : Fin m → I) :
      ContinuousAt (fun t ↦ ‖toLp 2 (w t ∘ f)‖ ^ 2) z := by
    have htr : Continuous (fun A : M ↦ ∑ i, A (f i) (f i)) := by
      fun_prop
    simpa only [← dot_self_eq_normSq, dotProduct, Function.comp_def, O,
      ridgeCoefficientOuter, vecMulVec_apply, w] using htr.continuousAt.comp hO
  exact ⟨block (m := p) Sum.inl, block (m := q) Sum.inr⟩

end Papers.arxiv_2612_50207
