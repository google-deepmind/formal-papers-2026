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

public import Papers.quantum_learning_and_measurement.LearnBridgeDyadicCharge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Iterative control of each dyadic region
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

namespace Data

variable (h : Data F f g p d M)

include h

theorem triangle_iter (hu : 0 < u) (hx : 0 ≤ x) (hy : y ≤ 1)
    (hr : y - x = u ^ p) (ht : u ^ p ≤ 1 / 2) (n : ℕ) :
    cost F f g (triangle x y) ≤ 6 * factor p * d * u * u^p +
      M * (u^p)^2 * (1/2)^n := by
  induction n generalizing u x y with
  | zero =>
    rw [pow_zero,mul_one]
    have h₀ : 0 ≤ u^p := by positivity
    have hd := h.hd
    have hk := factor_pos h.hp
    refine (h.triangle_initial hx (by linarith) hy).trans ?_
    rw [hr]
    exact le_add_of_nonneg_left (by positivity)
  | succ n ih =>
    have hu' := mul_pos (shrink_pos p) hu
    have h₀ : 0 < u^p := by positivity
    have he := half_pow h.hp u
    have hs : (shrink p * u)^p ≤ 1/2 := by linarith
    refine (h.triangle_step hu hx hy hr ht).trans ?_
    have h₁ := ih (y := (x+y)/2) hu' hx (by linarith) (by linarith) hs
    have h₂ := ih (x := (x+y)/2) hu' (by linarith) hy (by linarith) hs
    exact (add_le_add (add_le_add h₁ h₂) le_rfl).trans_eq (triangle_charge h.hp n d u M)

theorem corner_iter (hu : 0 < u) (ht : u ^ p ≤ 1 / 2) (n : ℕ) :
    cost F f g (corner (u^p)) ≤ 12 * factor p * d * u + M * (u^p)^2 * (1/2)^n := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero,mul_one]
    have hd := h.hd
    have hk := factor_pos h.hp
    exact (h.corner_initial (by positivity) (by linarith)).trans
      (le_add_of_nonneg_left (by positivity))
  | succ n ih =>
    have he := half_pow h.hp u
    have h₁ := ih (mul_pos (shrink_pos p) hu) (by linarith)
    refine (h.corner_step hu rfl ht).trans ?_
    rw [← he]
    exact (add_le_add h₁ le_rfl).trans (corner_charge h.hp n d u h.nonneg)

theorem triangle_price (hu : 0 < u) (hx : 0 ≤ x) (hy : y ≤ 1)
    (hr : y - x = u ^ p) (ht : u ^ p ≤ 1 / 2) :
    cost F f g (triangle x y) ≤ 6 * factor p * d * u * u^p :=
  dyadic_limit (h.triangle_iter hu hx hy hr ht)

theorem corner_price (hu : 0 < u) (ht : u ^ p ≤ 1 / 2) :
    cost F f g (corner (u^p)) ≤ 12 * factor p * d * u :=
  dyadic_limit (h.corner_iter hu ht)


end Data
end Dual
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
