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

public import Papers.quantum_learning_and_measurement.StopBridgePilotTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QuantumLearning.StopBridge.Circle

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  {P : Ω → ℝ → ℝ} {g : Ω → ℝ} {J a b x y t θ : ℝ} {m k n L : ℕ}

open Prices StopTail
variable {p : Ω → ℝ} {q : ι → ℝ} {f h : Ω → ℝ} {B : Multiset ℕ}
  {flex : Bool} {ε : ℝ}


/-- `phasor` is given by `Complex.exp (θ * Complex.I)`. -/
def phasor (θ : ℝ) := Complex.exp (θ * Complex.I)

@[simp] theorem norm_phasor (θ : ℝ) : ‖phasor θ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phasor_re (θ : ℝ) : (phasor θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re _

@[simp] theorem phasor_im (θ : ℝ) : (phasor θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im _

theorem chord_eq (x y : ℝ) : chord (x-y) = ‖phasor x - phasor y‖^2 := by
  rw [chord,Real.cos_sub,Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,
    norm_phasor,norm_phasor,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    phasor_re,phasor_re,phasor_im,phasor_im]
  ring

theorem argument (z : ℂ) (θ : ℝ) :
    |wrap (θ-z.arg)| ≤ π * ‖z - phasor θ‖ := by
  have hr : ‖z - phasor z.arg‖ = |‖z‖ - 1| := by
    have hh : z - phasor z.arg = ((‖z‖ : ℂ) - 1) * phasor z.arg := by
      rw [sub_mul,one_mul,phasor,Complex.norm_mul_exp_arg_mul_I]
    rw [hh,norm_mul,norm_phasor,mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  have hs : ‖phasor θ - phasor z.arg‖ ≤ 2 * ‖z - phasor θ‖ := by
    have ha := abs_norm_sub_norm_le z (phasor θ)
    rw [norm_phasor] at ha
    have hh := norm_sub_le (phasor θ-z) (phasor z.arg-z)
    rw [sub_sub_sub_cancel_right,norm_sub_rev (phasor θ) z,norm_sub_rev (phasor z.arg) z,hr] at hh
    linarith only [ha,hh]
  refine le_of_sq_le_sq ?_ (by positivity : 0 ≤ π * ‖z - phasor θ‖)
  rw [sq_abs,← angular]
  refine (angular_chord _).trans ?_
  rw [chord_eq]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2)
    (sq_nonneg (π/2))).trans_eq (by ring)

theorem argument_bound (z : ℂ) (hc : |z.re - Real.cos θ| ≤ ε)
    (hs : |z.im - Real.sin θ| ≤ ε) :
    |wrap (θ - z.arg)| ≤ 8 * ε := by
  have hh := Complex.norm_le_abs_re_add_abs_im (z - phasor θ)
  rw [Complex.sub_re,Complex.sub_im,phasor_re,phasor_im] at hh
  have hb := hh.trans (add_le_add hc hs)
  exact (argument _ _).trans ((mul_le_mul Real.pi_le_four hb (norm_nonneg _) (by norm_num)).trans_eq
    (by ring))

end QuantumLearning.StopBridge.Circle
end

end Papers.quantum_learning_and_measurement
