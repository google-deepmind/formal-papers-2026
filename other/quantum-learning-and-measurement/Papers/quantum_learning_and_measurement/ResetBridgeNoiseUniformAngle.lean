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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseScalar

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Evaluating the uniform angle and the optimum loss profile
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Angle
open Finset Real

variable {ι : Type} [DecidableEq ι] {i j : ι} {a b : ι → ℝ} {S : Finset ι}


theorem equal_gain (x : ℝ) :
    gain univ (fun _ : Fin m => x) = (m:ℝ)*sin x*cos x^(m-1) := by
  simp [gain,retained,Finset.card_erase_of_mem,Finset.mem_univ]
  ring

theorem equal_sq (x : ℝ) :
    gain univ (fun _ : Fin m => x)^2 = m * profile m (sin x^2) := by
  rw [equal_gain,mul_pow,mul_pow,pow_right_comm,profile,
    show 1-sin x^2 = cos x^2 by linarith only [sin_sq_add_cos_sq x]]
  ring

lemma angle_loss (hv : Valid v) {x : ℝ} (hx : x ∈ Set.Icc 0 (arccos v)) :
    sin x ^ 2 ≤ loss v := by
  have he := cos_le_cos_of_nonneg_of_le_pi hx.1 (arccos_le_pi v) hx.2
  rw [cos_arccos (by linarith only [hv.1]) hv.2.le] at he
  exact (show sin x ^ 2 = 1 - cos x ^ 2 by linarith only [sin_sq_add_cos_sq x]).trans_le
    (sub_le_sub_left (pow_le_pow_left₀ hv.1.le he _) _)

theorem optimal_angle (hv : Valid v) (hm : 0 < m)
    {a : Fin m → ℝ} (ha : a ∈ region (Fin m) v) :
    (v/√(loss v) * gain univ a)^2 ≤ formula m v := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨x,hx,hmx⟩ := uniform_maximum (ι:=Fin m) hv.1.le
  have h := pow_le_pow_left₀ (gain_nonneg hv.1.le ha _) (hmx a ha) 2
  rw [equal_sq] at h
  have hp := profile_maximum hv hm (angle_loss hv hx)
  rw [mul_pow,div_pow,sq_sqrt (loss_pos hv).le]
  apply (mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m)))
    (div_nonneg (sq_nonneg v) (loss_pos hv).le)).trans_eq
  rw [formula,profile]
  ring

end Angle
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
