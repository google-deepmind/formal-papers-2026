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

public import Papers.quantum_learning_and_measurement.ResetBridgeObstructSmall

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Reuse
open QuantumLearning.StopBridge

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y D C Z : Mat n}
variable {t w : ℝ} {m k b : ℕ}


namespace Compete

open Fit
variable {α β ι Ω : Type} [Fintype Ω] {R N M : ℕ}
variable {p q s r ξ ε u v θ : ℝ}

variable {P : Eval n α} {d : α → ℝ}
variable {G : Batch n k → Ω → ℝ} {c : Ω → ℕ}

variable {A B : Mat n}
variable {F : ℝ → Mat n} {a x y z : ℝ}
open Real
open Precision
open scoped Kronecker
variable {L : Set (List ℕ)} {l : List ℕ} {U : Ω → Mat n → ℝ}
variable {ι' ζ : Type} [Fintype ι'] [DecidableEq ι'] [Fintype ζ]
variable {f g : Word k → ℝ} {a₀ : Fin k → ℝ}

lemma sin_lower_sq {x : ℝ} (h : x ^ 2 ≤ 1) : x^2/4 ≤ sin x^2 := by
  have hh : |x|/2 ≤ sin |x| := by
    have hx : |x|^2 ≤ 1 := by rwa [sq_abs]
    linarith only [Real.sin_ge_sub_cube (abs_nonneg x),
      mul_le_mul_of_nonneg_right hx (abs_nonneg x),abs_nonneg x]
  have ht := pow_le_pow_left₀ (by positivity) hh 2
  rw [div_pow,sq_abs] at ht
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    linarith only [ht]
  · rw [abs_of_nonpos h0,sin_neg,neg_sq] at ht
    linarith only [ht]

/-- `signal` is given by `sin (a i * θ)`. -/
def signal (a : Fin k → ℝ) (θ : ℝ) (i : Fin k) := sin (a i * θ)

lemma angle_energy (a : Fin k → ℝ) (θ : ℝ) :
    ∑ i, (a i * θ)^2 = energy a * θ^2 := by
  simp only [mul_pow,← Finset.sum_mul,energy]

lemma signal_energy (h : energy a₀ * θ ^ 2 ≤ 1) :
    energy a₀ * θ^2 / 4 ≤ energy (signal a₀ θ) ∧
    energy (signal a₀ θ) ≤ energy a₀ * θ^2 := by
  rw [← angle_energy] at h ⊢
  constructor
  · rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i hi
    apply sin_lower_sq
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (a₀ j * θ)) hi).trans h
  · exact Finset.sum_le_sum fun _ _ => Real.sin_sq_le_sq

theorem gain_sine (h : energy a₀ * θ ^ 2 ≤ 1 / 128) :
    √(energy a₀) * |θ| / 10 ≤ gain (signal a₀ θ) := by
  obtain ⟨h1,h2⟩ := signal_energy (a₀ := a₀) (θ := θ) (by linarith only [h])
  refine le_trans ?_ (gain_small (h2.trans h))
  have h3 := energy_nonneg a₀
  have ht := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul h3, Real.sqrt_sq_eq_abs,
    show √(4:ℝ) = 2 by norm_num] at ht
  linarith only [ht]

end Compete
end Reuse
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
