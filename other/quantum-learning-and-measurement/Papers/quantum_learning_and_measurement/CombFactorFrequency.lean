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

public import Papers.quantum_learning_and_measurement.CombFactorLive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Finite schedule transfers on the compactified frequency line
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Topology ComplexConjugate InnerProductSpace

variable {A B E : Type} [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B] {κ : ℝ}

/-- `frequency` is given by `(Pulse.unchart κ z).re`. -/
def frequency (κ : ℝ) (z : ℂ) : ℝ := (Pulse.unchart κ z).re

theorem frequency_cayley (hk : 0 < κ) (x : ℝ) :
    frequency κ (cayley κ x) = x := by
  have hn := cayley_denom hk x
  have h1 := sub_ne_zero.mpr (cayley_ne_one hk x)
  have h : Pulse.unchart κ (cayley κ x) = x := by
    rw [Pulse.unchart, div_eq_iff h1, cayley]
    rw [div_add_one hn, div_sub_one hn, ← mul_div_assoc, ← mul_div_assoc,
      div_left_inj₀ hn]
    ring
  rw [frequency, h, Complex.ofReal_re]

theorem cayley_frequency (hk : 0 < κ) {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    cayley κ (frequency κ z) = z := by
  have he : z * conj z = 1 := by rw [Complex.mul_conj', hz]; simp
  have h1' : conj z - 1 ≠ 0 := by
    have hc : conj z ≠ 1 := fun h => h1 (by rw [h, mul_one] at he; exact he)
    exact sub_ne_zero.mpr hc
  have hc : conj (Pulse.unchart κ z) = Pulse.unchart κ z := by
    rw [Pulse.unchart, map_div₀, map_mul, map_mul, map_add, map_sub, map_one,
      Complex.conj_I, Complex.conj_ofReal, div_eq_div_iff h1' (sub_ne_zero.mpr h1)]
    linear_combination -2 * Complex.I * (κ : ℂ) * he
  have hr : (frequency κ z : ℂ) = Pulse.unchart κ z := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im, Complex.conj_eq_iff_im.mp hc]
  rw [pulse_coordinate, ← Pulse.chart_real, hr, Pulse.chart_unchart hk h1]

namespace LiveGate
variable (u : LiveGate A B)

/-- Values at one are computed with the coupling switched off. -/
def full (κ : ℝ) (z : ℂ) : Matrix (B × Bool) A ℂ :=
  if z = 1 then columns (fun i => u.input (basisKet i)) else u.transfer (frequency κ z)

/-- `branch` is given by `Matrix.of fun b i => u.full κ z (b,flag) i`. -/
def branch (κ : ℝ) (flag : Bool) (z : ℂ) : Matrix B A ℂ :=
  Matrix.of fun b i => u.full κ z (b,flag) i

theorem full_cayley (hk : 0 < κ) (x : ℝ) :
    u.full κ (cayley κ x) = u.transfer x := by
  rw [full, ite_eq_right (cayley_ne_one hk x), frequency_cayley hk]

theorem full_reference (κ : ℝ) (v : Ket A) : act (u.full κ 1) v = u.input v := by
  rw [full, ite_eq_left rfl, act_columns]
  simp only [input, ← map_smul, ← map_sum, basisKet_sum]

theorem full_isometric (κ : ℝ) (z : ℂ) : Isometric (u.full κ z) := by
  by_cases hz : z = 1
  · subst z
    apply isometric_of_norm
    intro v
    rw [full_reference, input, LinearIsometry.norm_map, LinearIsometry.norm_map]
  · rw [full, ite_eq_right hz]
    exact u.transfer_isometric _

theorem branch_reference (κ : ℝ) (f : Bool) (b : B) (i : A) :
    u.branch κ f 1 b i = if f then 0 else u.program.free (basisKet i) b := by
  rw [branch, Matrix.of_apply, full, ite_eq_left rfl, columns, Matrix.of_apply, input,
    cleanEmbedding_apply]

theorem reference_isometric (κ : ℝ) : Isometric (u.branch κ false 1) := by
  have h : u.branch κ false 1 = columns (fun i => u.program.free (basisKet i)) := by
    ext b i
    rw [branch_reference]
    rfl
  rw [h]
  apply isometric_of_norm
  intro v
  rw [act_columns]
  simp only [← map_smul, ← map_sum, basisKet_sum, LinearIsometry.norm_map]

theorem branch_error {U : ℂ → Matrix B A ℂ} (hk : 0 < κ) (h : u.program.Implements κ U)
    (z : ℂ) (hz : ‖z‖ = 1) (f : Bool) (b : B) (i : A) :
    ‖u.branch κ f z b i - (if f then 0 else U z b i)‖ ≤ |Pulse.error u.cutoff u.program.pulses| :=
        by
  by_cases h1 : z = 1
  · subst z
    rw [branch_reference, h.reference, act_basisKet, sub_self, norm_zero]
    exact abs_nonneg _
  · have ht := u.transfer_error (frequency κ z) i b f
    rw [h.response, cayley_frequency hk hz h1, act_basisKet] at ht
    rw [branch, Matrix.of_apply, full, ite_eq_right h1]
    exact ht.trans (le_abs_self _)

end LiveGate
end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
