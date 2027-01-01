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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjTail

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Euclidean sequence norm version of final-band recovery
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {δ C : ℝ} {p J N : ℕ} {S : Finset ℤ}

open scoped Classical in
theorem subadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    x^p + y^p ≤ (x+y)^p := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) _) hx)
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) _) hy)

open scoped Classical in
theorem tail_norm [Nonempty ι] (hP : Moment P s) (hQ : Moment Q s)
    (hd : Cover s δ J) (hp : 1 ≤ p) :
    (∑' n : Outside J, difference P Q n.val ^ p) ^ (p:ℝ)⁻¹ ≤
      tailCost ι M s p ^ (p:ℝ)⁻¹ * (δ + last P Q p J ^ (p:ℝ)⁻¹) := by
  have hn : p ≠ 0 := by omega
  have hδ := hd.accuracy
  have hl := last_nn P Q p J
  have ht : 0 ≤ tailCost ι M s p := add_nonneg (outerCost_nn ι P.nonneg hd.positive p)
    (pow_nonneg (smallCost_nn ι P.nonneg s) p)
  have hs : 0 ≤ ∑' n : Outside J, difference P Q n.val ^ p :=
    tsum_nonneg fun _ => pow_nonneg (difference_nn _ _ _) _
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  rw [Real.rpow_inv_natCast_pow hs hn,mul_pow,Real.rpow_inv_natCast_pow ht hn]
  refine (tail_series hP hQ hd hp).2.trans (mul_le_mul_of_nonneg_left ?_ ht)
  have h := subadd hδ.le (show 0 ≤ last P Q p J ^ (p:ℝ)⁻¹ by positivity) hp
  rwa [Real.rpow_inv_natCast_pow hl hn] at h


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
