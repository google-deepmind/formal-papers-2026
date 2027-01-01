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

public import Papers.quantum_learning_and_measurement.LearnBridgeWindowProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Vanishing residual energy, with and without taper
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dual
namespace Window

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {p : ℕ} {a b M d u : ℝ} {F U : ℝ → ℂ} {f g : ℝ → E}
    {q r : ℤ → ℂ} {s : Finset ℤ}

/-- `residual` is given by `F - poly (frequency F) s`. -/
def residual (F : ℝ → ℂ) (s : Finset ℤ) := F - poly (frequency F) s

theorem Bounded.residual (h : Bounded F) (s : Finset ℤ) : Bounded (residual F s) :=
  h.sub (poly_bounded _ _)

theorem residual_energy (h : Bounded F) (s : Finset ℤ) :
    energy (residual F s) = energy F - ∑ i ∈ s, ‖frequency F i‖^2 := by
  have he : HasSum (fun i => if i ∈ s then ‖frequency F i‖^2 else 0)
      (∑ i ∈ s, ‖frequency F i‖^2) := by
    convert hasSum_sum_of_ne_finset_zero (s := s)
      (f := fun i => if i ∈ s then ‖frequency F i‖^2 else 0)
      (L := SummationFilter.unconditional ℤ) (fun _ hi => ite_eq_right hi) using 1
    exact sum_congr rfl fun i hi => (ite_eq_left hi).symm
  refine (parseval (h.residual s)).unique (((parseval h).sub he).congr_fun fun i => ?_)
  rw [residual,frequency_sub h (poly_bounded _ _),frequency_poly]
  split <;> simp

theorem residual_tends (h : Bounded F) :
    Tendsto (fun s : Finset ℤ => energy (residual F s)) atTop (𝓝 0) := by
  simp_rw [residual_energy h]
  have he : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, ‖frequency F i‖^2)
      atTop (𝓝 (energy F)) := parseval h
  simpa using (tendsto_const_nhds (x := energy F)).sub he

theorem taper_bound {x : ℝ} (hx : x ∈ lags) : |triangular x| ≤ 1 := by
  obtain ⟨hl,hr⟩ := hx
  have hv := abs_le.mpr (And.intro hl.le hr)
  rw [triangular,abs_of_nonneg (by linarith)]
  exact sub_le_self _ (abs_nonneg _)

theorem damped_le (F : ℝ → ℂ) {x : ℝ} (hx : x ∈ lags) : ‖damped F x‖ ≤ ‖F x‖ := by
  rw [damped,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (taper_bound hx)

theorem Bounded.damped (h : Bounded F) : Bounded (damped F) := by
  obtain ⟨m,hm⟩ := h.limited
  exact ⟨(show Continuous triangular by unfold triangular; fun_prop).measurable.smul h.measurable,
    m,fun t ht => (damped_le F ht).trans (hm t ht)⟩

theorem damped_energy (h : Bounded F) : energy (damped F) ≤ energy F := by
  refine mul_le_mul_of_nonneg_left (integral_mono_ae h.damped.square h.square ?_) (by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact pow_le_pow_left₀ (norm_nonneg _) (damped_le F ht) _


end Window
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
