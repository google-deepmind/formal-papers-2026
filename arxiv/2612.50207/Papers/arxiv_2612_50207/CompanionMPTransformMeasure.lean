/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.CompanionMarchenkoPastur
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Integrating against the atom and density of the companion law -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open MeasureTheory Set

/-- Integration against the companion law reduces to an atom and a Lebesgue integral. -/
theorem companionMarchenkoPastur_integral {k : ℝ} (F : ℝ → ℝ)
    (hF : Integrable F (companionMarchenkoPastur k)) :
    let a := (1-Real.sqrt k)^2
    let b := (1+Real.sqrt k)^2
    (∫ s, F s ∂(companionMarchenkoPastur k)) =
      max (1-k) 0 * F 0 +
        ∫ s in Ioo a b, Real.sqrt ((b-s)*(s-a))/(2*Real.pi*s)*F s := by
  dsimp only
  unfold companionMarchenkoPastur at hF ⊢
  rw [integral_add_measure hF.left_of_add_measure hF.right_of_add_measure,
    integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal']
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hs₀ : 0 < s := (sq_nonneg _).trans_lt hs.1
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

/-- A linear denominator stays positive on the interval when it is positive
at each endpoint, regardless of its slope. -/
theorem companionMP_linear_pos {y d b s : ℝ} (hy : 0 < y) (hb : 0 < y+d*b)
    (hs : s ∈ Icc 0 b) : 0 < y+d*s := by
  rcases le_total 0 d with h | h
  · exact add_pos_of_pos_of_nonneg hy (mul_nonneg h hs.1)
  · exact hb.trans_le (add_le_add (le_refl y) (mul_le_mul_of_nonpos_left hs.2 h))

/-- The rational test is integrable on the full support, including the atom. -/
theorem companionMarchenkoPastur_resolvent_integrable {k y d : ℝ}
    (hk : 0 < k) (hy : 0 < y) (hd : 0 < y+d*(1+Real.sqrt k)^2) :
    Integrable (fun s : ℝ ↦ s/(y+d*s)) (companionMarchenkoPastur k) := by
  have hc : ContinuousOn (fun s : ℝ ↦ s/(y+d*s)) (Icc 0 ((1+Real.sqrt k)^2)) :=
    continuous_id.continuousOn.div (by fun_prop)
      (fun s hs ↦ (companionMP_linear_pos hy hd hs).ne')
  have h := hc.integrableOn_compact (μ := companionMarchenkoPastur k) isCompact_Icc
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem (companionMarchenkoPastur_ae_mem k hk)] at h

end Papers.arxiv_2612_50207
