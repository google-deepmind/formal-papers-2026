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

public import Papers.quantum_learning_and_measurement.LearnBridgeDyadicStep

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Choosing the geometric shrinkage for the frequency exponent
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b c : ℝ} {I J : Set ℝ} {f g : ℝ → E}

open Bessel
namespace Dual

variable {p : ℕ} {d u r : ℝ} {q : ℤ → ℂ}
variable {F : ℝ → ℂ} {M : ℝ}
variable {θ : ℝ}
variable [CompleteSpace E]

/-- `shrink` is given by `(1/2 : ℝ)^((p:ℝ)⁻¹)`. -/
def shrink (p : ℕ) := (1/2 : ℝ)^((p:ℝ)⁻¹)
/-- `factor` is given by `(1-shrink p)⁻¹`. -/
def factor (p : ℕ) := (1-shrink p)⁻¹

theorem shrink_pos (p : ℕ) : 0 < shrink p := Real.rpow_pos_of_pos (by norm_num) _

theorem shrink_lt (hp : 1 ≤ p) : shrink p < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

theorem shrink_pow (hp : 1 ≤ p) : shrink p ^ p = 1/2 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by omega)

theorem half_pow (hp : 1 ≤ p) (u : ℝ) : (shrink p * u)^p = u^p / 2 := by
  rw [mul_pow,shrink_pow hp]
  ring

theorem factor_pos (hp : 1 ≤ p) : 0 < factor p :=
  inv_pos.mpr (sub_pos.mpr (shrink_lt hp))

theorem factor_eq (hp : 1 ≤ p) : factor p * shrink p + 1 = factor p := by
  have h : factor p * (1-shrink p) = 1 := inv_mul_cancel₀ (sub_pos.mpr (shrink_lt hp)).ne'
  linarith

theorem triangle_charge (hp : 1 ≤ p) (n : ℕ) (d u M : ℝ) :
    let e := 6 * factor p * d * (shrink p*u) * (shrink p*u)^p +
      M * ((shrink p*u)^p)^2 * (1/2)^n
    e + e + 6*d*u*u^p =
      6 * factor p * d * u * u^p + M * (u^p)^2 * (1/2)^(n+1) := by
  dsimp only
  rw [half_pow hp]
  linear_combination (6*d*u*u^p) * factor_eq hp

theorem corner_charge (hp : 1 ≤ p) (n : ℕ) (d u : ℝ) (hM : 0 ≤ M) :
    12 * factor p * d * (shrink p*u) + M * ((shrink p*u)^p)^2 * (1/2)^n + 12*d*u ≤
      12 * factor p * d * u + M * (u^p)^2 * (1/2)^(n+1) := by
  rw [half_pow hp]
  have hn : 0 ≤ M * (u^p)^2 * (1/2)^n := by positivity
  linear_combination (12*d*u) * factor_eq hp + (1/4) * hn

theorem dyadic_limit {x y v : ℝ} (h : ∀ n : ℕ, x ≤ y + v * (1/2)^n) : x ≤ y := by
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [mul_zero,add_zero] using ge_of_tendsto'
    (tendsto_const_nhds.add (ht.const_mul v)) h


end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
