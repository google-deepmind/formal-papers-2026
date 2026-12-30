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

public import Papers.quantum_learning_and_measurement.ReceiverStabilityUniform

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The two receivers see the same error in each vector
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


variable {a c L ε x y : ℝ}

/-- Excess beyond cL with the nominal sign assigned weight a. -/
theorem left_edge (hc : 0 ≤ c) (ha : 0 ≤ a) (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hx : |x| ≤ ε) (hy : y ^ 2 ≤ L ^ 2 + 2 * L * x + ε ^ 2)
    (hs : a ≤ c) (hr : a * ε ≤ L * (c - a)) :
    c*y ≤ c*L + a*x + (c-a)*ε := by
  have hu : 0 ≤ ε-x := sub_nonneg.mpr (abs_le.mp hx).2
  have hv : 0 ≤ x+ε := by linarith only [(abs_le.mp hx).1]
  have hn : 0 ≤ c*L + a*x + (c-a)*ε := by
    linarith only [hr,mul_nonneg ha hv,mul_nonneg ha hL,mul_nonneg (sub_nonneg.mpr hs) he]
  apply le_of_sq_le_sq _ hn
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hy (sq_nonneg c)).trans
  have ht := mul_nonneg (mul_nonneg hc hu) (sub_nonneg.mpr hr)
  linarith only [ht,sq_nonneg (a*(ε-x))]

theorem right_edge (hc : 0 ≤ c) (ha : 0 ≤ a) (hL : 0 ≤ L) (_he : 0 ≤ ε)
    (hx : |x| ≤ ε) (hy : y ^ 2 ≤ L ^ 2 + 2 * L * x + ε ^ 2)
    (hs : c ≤ a) (hr : a * ε ≤ L * (a - c)) :
    c*y ≤ c*L + a*x + (a-c)*ε := by
  have hv : 0 ≤ x+ε := by linarith only [(abs_le.mp hx).1]
  have hn : 0 ≤ c*L + a*x + (a-c)*ε := by
    have hh : c*ε ≤ c*L := by
      rcases ha.eq_or_lt with hz|hp
      · have h := le_antisymm (hs.trans_eq hz.symm) hc
        simp [h]
      · apply mul_le_mul_of_nonneg_left _ hc
        apply le_of_mul_le_mul_left _ hp
        linarith only [hr,mul_nonneg hc hL]
    linarith only [hh,mul_nonneg ha hv]
  apply le_of_sq_le_sq _ hn
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left hy (sq_nonneg c)).trans
  have ht := mul_nonneg (mul_nonneg hc hv) (sub_nonneg.mpr hr)
  linarith only [ht,sq_nonneg (a*(x+ε))]

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
