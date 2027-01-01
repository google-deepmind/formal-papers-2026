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

public import Papers.quantum_learning_and_measurement.ReceiverCompose
public import Papers.quantum_learning_and_measurement.GuardedPhaseLaw

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From a positive operator valued measure to a finite outcome law
-/

noncomputable section
namespace QuantumLearning.Receiver

open Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

variable {Ω : Type} [Fintype Ω] {E : Ω → Mat Q} {F : Mat Q}

theorem state_sum (he : ∑ y, E y = 1) (z : ℂ) :
    ∑ y, rp (E y) (state z) = 1 := by
  rw [← state_one z,rp_comm 1,← he,Stream.rp_finset_sum]
  exact Finset.sum_congr rfl fun _ _ => rp_comm _ _

theorem tangent_sum (he : ∑ y, E y = 1) (u : ℂ) :
    ∑ y, rp (E y) (differential u) = 0 := by
  have h : rp 1 (differential u) = 0 := by
    rw [state_velocity (Matrix.isHermitian_one)]
    simp
  rw [← h,rp_comm 1,← he,Stream.rp_finset_sum]
  exact Finset.sum_congr rfl fun _ _ => rp_comm _ _

theorem control_mass {z u : ℂ} {L q : ℝ}
    (hz : ‖z‖ ≤ 1) (hc : Controls z u L) (h : F.PosSemidef) (hq : L ^ 2 ≤ q) :
    rp F (differential u)^2 ≤ rp F (state z) * (q * rp F (state (-z))) := by
  have h1 := rp_nonneg h (state_psd hz)
  have h2 := rp_nonneg h (state_psd (show ‖-z‖ ≤ 1 by rwa [norm_neg]))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq h2) h1)
  rw [state_velocity h.isHermitian,state_affine h.isHermitian,
    state_affine h.isHermitian,mul_neg,Complex.neg_re,mul_left_comm]
  refine (hc _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (offset_ge h) 2]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v d : ι → ℝ} {Z : ι → Mat Wire}

theorem controls_law {q L : ℝ} (hv : ∀ i, Valid (v i)) (hZ : ∀ i, cross channelSpace (Z i))
    (he : ∀ y, (E y).PosSemidef) (hs : ∑ y, E y = 1)
    (hc : Controls (coherence v Z) (GuardedPhase.slope v d Z) L) (hq : L ^ 2 ≤ q) :
    LawControl q (fun y => finalLaw v d Z (E y)) := by
  have hz := coherence_le hv hZ
  refine ⟨(sq_nonneg _).trans hq,fun y => ?_,?_,
      fun y => rp (E y) (differential (GuardedPhase.slope v d Z)),
      fun y => rp (E y) (state (-coherence v Z)),
      fun y => finalLaw_derivative v d Z (he y).isHermitian,tangent_sum hs _,
      fun y => rp_nonneg (he y) (state_psd (by rwa [norm_neg])),state_sum hs _,fun y => ?_⟩
  · simp only [finalLaw_zero]
    exact rp_nonneg (he y) (state_psd hz)
  · simp only [finalLaw_zero]
    exact state_sum hs _
  · simp only [finalLaw_zero]
    exact control_mass hz hc (he y) hq

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
