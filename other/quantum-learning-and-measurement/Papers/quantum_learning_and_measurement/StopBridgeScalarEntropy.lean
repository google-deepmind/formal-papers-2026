/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.StopBridgeShortRisk
public import Mathlib.Analysis.Complex.Harmonic.Poisson

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

namespace Local
variable {s : ℝ}

open InnerProductSpace

/-- `shape` is given by `‖v‖^2 - 1 - 2*log ‖v‖`. -/
def shape (v : ℂ) := ‖v‖^2 - 1 - 2*log ‖v‖
/-- `entropy` is given by `if v = 0 then (⊤:ℝ≥0∞) else ENNReal.ofReal (shape v)`. -/
def entropy (v : ℂ) := if v = 0 then (⊤:ℝ≥0∞) else ENNReal.ofReal (shape v)
/-- `residual` is given by `‖v-1‖^2`. -/
def residual (v : ℂ) := ‖v-1‖^2
/-- `offset` is given by `(v-1).re - log ‖v‖`. -/
def offset (v : ℂ) := (v-1).re - log ‖v‖

theorem shape_nonneg (hz : z ≠ 0) : 0 ≤ shape z := by
  have hh := log_le_sub_one_of_pos (pow_pos (norm_pos_iff.mpr hz) 2)
  rw [log_pow] at hh
  push_cast at hh
  exact sub_nonneg.mpr hh

theorem decompose (z : ℂ) : shape z = residual z + 2 * offset z := by
  rw [shape,residual,offset,← Complex.normSq_eq_norm_sq (z-1),Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_one,map_one,mul_one,Complex.sub_re,Complex.one_re]
  ring

theorem shape_limit : Tendsto shape (𝓝[≠] 0) atTop := by
  have h : Tendsto (fun z : ℂ => ‖z‖^2 - 1) (𝓝[≠] 0) (𝓝 (‖(0:ℂ)‖^2 - 1)) :=
    (continuous_norm.pow 2 |>.sub continuous_const).continuousWithinAt
  have hl := tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E:=ℂ))
  have hh := h.add_atTop (tendsto_neg_atBot_atTop.comp
    (hl.const_mul_atBot (by norm_num : (0:ℝ)<2)))
  exact hh.congr fun z => (sub_eq_add_neg _ _).symm

theorem continuous_entropy : Continuous entropy := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    rw [← continuousWithinAt_compl_self,ContinuousWithinAt,show entropy 0 = ⊤ by simp [entropy]]
    refine (ENNReal.tendsto_ofReal_atTop.comp shape_limit).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (ite_eq_right (show w ≠ 0 from hw)).symm
  have hc : ContinuousAt shape z := by
    unfold shape
    fun_prop (disch:=exact norm_ne_zero_iff.mpr hz)
  refine ContinuousAt.congr (ENNReal.continuous_ofReal.continuousAt.comp hc) ?_
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact (ite_eq_right hw).symm

theorem entropy_kl (u v : ℂ) (hu : u ≠ 0) :
    klTerm (‖u‖^2) (‖v‖^2) = ENNReal.ofReal (‖u‖^2) * entropy (v/u) := by
  have hp := pow_pos (norm_pos_iff.mpr hu) 2
  by_cases hv : v = 0
  · subst v
    rw [norm_zero,zero_pow (by norm_num : 2 ≠ 0),klTerm_singular hp,zero_div,entropy,
      ite_eq_left rfl,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hp)]
  rw [klTerm_finite hp.le (fun _ => pow_pos (norm_pos_iff.mpr hv) 2),entropy,
    ite_eq_right (div_ne_zero hv hu),← ENNReal.ofReal_mul hp.le]
  congr 1
  rw [shape,norm_div,div_pow,show ‖u‖^2/‖v‖^2 = (‖v‖/‖u‖)⁻¹ ^ 2 by rw [inv_div,div_pow],
    log_pow,log_inv]
  push_cast
  field_simp
  ring

end Local
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
