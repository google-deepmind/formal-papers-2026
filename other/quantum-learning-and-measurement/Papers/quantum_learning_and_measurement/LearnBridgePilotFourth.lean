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

public import Papers.quantum_learning_and_measurement.LearnBridgeCutCount

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrating the rare-event error through the data-dependent second batch
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Samples
open Calibration ProductTest
variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k m : ℕ}

variable {A c q : ℝ}

theorem denominator_attenuation (hA : 0 < A) (hc : 0 < c) (hp : c * q ≤ p.val) :
    q * (1/(1+A*p.val/4)^2) ≤ 1/(A*c) := by
  have hs := p.property.1
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (1-A*p.val/4),mul_le_mul_of_nonneg_left hp hA.le]

theorem exponential_attenuation (hk : 0 < k) (hc : 0 < c) (hp : c * q ≤ p.val) :
    q * Real.exp (-(k:ℝ)*p.val/4) ≤ 4/(k*c) := by
  rw [neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.add_one_le_exp (k*p.val/4),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) k)]

/-- `penalty` is given by `1 + 4/c`. -/
def penalty (c : ℝ) := 1 + 4/c

theorem penalty_pos (hc : 0 < c) : 0 < penalty c := by unfold penalty; positivity

theorem expected_fourth (hk : 0 < k) (hA : 0 < A) (hc : 0 < c) (hq : 0 ≤ q)
    (hp : c * q ≤ p.val) :
    (iid (coin p) k).avg (fun w => fourth q (repeats A w)) ≤
      penalty c * (1/(A*k^2) + 1/(k:ℝ)^3) * q := by
  let L := iid (coin p) k
  have h₃ : L.avg (fun w => q / (repeats A w : ℝ)^3) ≤ q / (k:ℝ)^3 :=
    L.upper (fun w => div_le_div_of_nonneg_left hq (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (repeats_ge A w)) 3))
  have h₂ : L.avg (fun w => q^2/(repeats A w : ℝ)^2) ≤
      q/(k:ℝ)^2 * (1/(A*c) + 4/(k*c)) := by
    simp_rw [show ∀ w : Outcomes k, q^2/(repeats A w : ℝ)^2 =
      q^2*(1/(repeats A w : ℝ)^2) from fun w => by ring,Law.left]
    refine (mul_le_mul_of_nonneg_left (inverse_mean hk hA.le p) (sq_nonneg q)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (denominator_attenuation hA hc hp) (exponential_attenuation hk hc hp))
      (by positivity : 0 ≤ q/(k:ℝ)^2))
    exact le_of_eq (by ring)
  simp only [fourth,Law.add]
  refine (add_le_add h₂ h₃).trans ?_
  unfold penalty
  field_simp
  nlinarith [show 0 ≤ c*k*q by positivity,show 0 ≤ k*q by positivity]


end Samples
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
