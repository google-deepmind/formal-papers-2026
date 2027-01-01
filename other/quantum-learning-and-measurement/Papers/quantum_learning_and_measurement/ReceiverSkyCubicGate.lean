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

public import Papers.quantum_learning_and_measurement.ReceiverSkyQubitMixer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The cubic probability produced by one fixed mixer between two exposures
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `twoWindows` is given by `shift z (mixGate u v (shift (z^2) (ket c s)))`. -/
def twoWindows (c s u v : ℝ) (z : ℂ) :=
  shift z (mixGate u v (shift (z^2) (ket c s)))

theorem two_windows_norm {c s u v : ℝ} (hx : c ^ 2 + s ^ 2 = 1) (hu : u ^ 2 + v ^ 2 = 1)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖twoWindows c s u v z‖ = 1 := by
  rw [twoWindows,shift_norm hz,mix_norm hu,shift_norm (by rw [norm_pow,hz,one_pow])]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [qubit_norm,ket_zero,ket_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,hx,one_pow]

theorem two_windows_cross (c s u v : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (twoWindows c s u v z) 1 * conj ((twoWindows c s u v z) 0) =
      ((u*v*(c^2-s^2) : ℝ):ℂ)*z + ((v^2*c*s:ℝ):ℂ)*conj z - ((u^2*c*s:ℝ):ℂ)*z^3 := by
  have h : conj z*z=1 := by rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,hz];norm_num
  simp only [twoWindows,shift_action,ket_one,ket_zero,mix_action,map_mul,map_add,map_pow,
    Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_pow]
  linear_combination ((v:ℂ)^2*c*s*conj z-u*v*s^2*z*(conj z*z+1))*h

theorem two_windows_response {c s u v : ℝ} (hx : c ^ 2 + s ^ 2 = 1) (hu : u ^ 2 + v ^ 2 = 1)
    (h₁ : 2 * c * s = u) (h₂ : c ^ 2 - s ^ 2 = v) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(plusMinus (twoWindows c s u v z)) 0‖^2 =
      (1+(3*u*z.re-4*u^3*z.re^3))/2 := by
  rw [output_cross _ (two_windows_norm hx hu hz),two_windows_cross _ _ _ _ hz,
    Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,Complex.conj_re,real_third z hz,h₂]
  linear_combination ((v^2*z.re-u^2*(4*z.re^3-3*z.re))/2)*h₁+(3*u*z.re/2)*hu

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
