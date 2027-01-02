/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # The bandwidth conditions for direct Gaussian edge truncation -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Filter Asymptotics
open scoped Topology

/-- Bandwidth assumptions used to apply Lemma C.1 on the Gaussian count event.
The comparisons in Proposition C.2 with the local law scale and the size of the
dyadic grid follow already from the scale separation for the local law used here. -/
structure EdgeTruncationBandwidth (η : ℕ → ℝ) (ε : ℝ) : Prop where
  exponent_pos : 0 < ε
  eventually_pos : ∀ᶠ n in atTop, 0 < η n
  tendsto_zero : Tendsto η atTop (𝓝 0)
  confinement : Tendsto (fun n : ℕ ↦ (n:ℝ)^(-(2/3:ℝ)) / η n) atTop (𝓝 0)
  remainder : Tendsto (fun n : ℕ ↦ (n:ℝ)^(ε-1) / η n) atTop (𝓝 0)

/-- The confinement scale gives the polynomial lower cutoff with a=1/3 and bounds
the logarithm of the reciprocal bandwidth. -/
theorem EdgeTruncationBandwidth.scale_and_log {η : ℕ → ℝ} {ε : ℝ}
    (h : EdgeTruncationBandwidth η ε) :
    (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1+1/3:ℝ) ≤ η n) ∧
      (fun n : ℕ ↦ Real.log (1/η n)) =O[atTop] (fun n : ℕ ↦ Real.log (n:ℝ)) := by
  have hlo : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(2/3):ℝ) ≤ η n := by
    filter_upwards [h.confinement.eventually_lt_const zero_lt_one, h.eventually_pos] with n hr hp
    simpa only [one_mul] using (div_le_iff₀ hp).mp hr.le
  refine ⟨?_, isBigO_iff.mpr ⟨2/3, ?_⟩⟩
  · rwa [show -1+(1/3:ℝ) = -(2/3:ℝ) by norm_num]
  · filter_upwards [hlo, h.eventually_pos, h.tendsto_zero.eventually_lt_const zero_lt_one,
      eventually_ge_atTop (1:ℕ)] with n hscale hpos hsmall hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans_le hn') _) hscale
    rw [Real.log_rpow (zero_lt_one.trans_le hn')] at hlog
    have hη := Real.log_nonpos hpos.le hsmall.le
    simp only [Real.norm_eq_abs, one_div, Real.log_inv, abs_of_nonneg (neg_nonneg.mpr hη),
      abs_of_nonneg (Real.log_nonneg hn')]
    linarith only [hlog]

end Papers.arxiv_2612_50207
