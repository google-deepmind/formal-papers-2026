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

public import Papers.quantum_learning_and_measurement.LearnBridgeLineEffect

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The binary readout channel and its Hellinger contraction
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

open ProductTest

variable {α β δ κ p q b c u v a h e : ℝ} {X : Type} [Fintype X]

/-- Fields of `BinaryDevice` for the binary readout channel and its Hellinger contraction: `κ`,
`b`, `contrast`, `valid`, `lower`, `upper`. -/
structure BinaryDevice where
  /-- `BinaryDevice.κ` has type `ℝ`. -/
  κ : ℝ
  /-- `BinaryDevice.b` has type `ℝ`. -/
  b : ℝ
  /-- `BinaryDevice.contrast` has type `0 < κ`. -/
  contrast : 0 < κ
  /-- `BinaryDevice.valid` has type `κ ≤ 1`. -/
  valid : κ ≤ 1
  /-- `BinaryDevice.lower` has type `0 ≤ b`. -/
  lower : 0 ≤ b
  /-- `BinaryDevice.upper` has type `b ≤ (1-κ)/2`. -/
  upper : b ≤ (1-κ)/2

namespace BinaryDevice
variable (B : BinaryDevice)

/-- `ρ` is given by `B.b / B.κ`. -/
def ρ := B.b / B.κ

/-- `background` is given by `if y then B.b else 1-B.b-B.κ`. -/
def background (y : Bool) : ℝ := if y then B.b else 1-B.b-B.κ

theorem background_le (y : Bool) : B.b ≤ B.background y := by
  cases y
  · simp only [background,Bool.false_eq_true,↓reduceIte]
    linarith [B.upper]
  exact le_rfl

theorem background_nonneg (y : Bool) : 0 ≤ B.background y := B.lower.trans (B.background_le _)

theorem rho_nonneg : 0 ≤ B.ρ := div_nonneg B.lower B.contrast.le

theorem rho_pos (h : 0 < B.b) : 0 < B.ρ := div_pos h B.contrast

theorem from_rho : B.κ * B.ρ = B.b := mul_div_cancel₀ _ B.contrast.ne'

/-- `noisy` in the binary readout channel and its Hellinger contraction. -/
def noisy (P : Law Bool) : Law Bool where
  p y := B.background y + B.κ * P.p y
  pos y := add_nonneg (B.background_nonneg _) (mul_nonneg B.contrast.le (P.pos y))
  total := by
    rw [sum_add_distrib,← mul_sum,P.total]
    simp [background]
    ring

theorem floor (P : Law Bool) (y : Bool) : B.b ≤ (B.noisy P).p y :=
  (B.background_le y).trans (le_add_of_nonneg_right (mul_nonneg B.contrast.le (P.pos y)))

theorem sent (P : Law Bool) (y : Bool) :
    B.κ * P.p y ≤ (B.noisy P).p y :=
  le_add_of_nonneg_left (B.background_nonneg _)

theorem detector_law (p : Set.Icc (0 : ℝ) 1) :
    (B.noisy (Calibration.coin p)).p true = B.b + B.κ * p.val := rfl

theorem gap (P Q : Law Bool) (y : Bool) :
    |(B.noisy P).p y - (B.noisy Q).p y| = B.κ * |P.p y - Q.p y| := by
  rw [noisy,noisy]
  simp only [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos B.contrast]

theorem common (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (√(b+p) - √(b+q))^2 ≤ (√p - √q)^2 := by
  have h₁ : b + √p * √q ≤ √(b+p) * √(b+q) := by
    rw [← Real.sqrt_mul (add_nonneg hb hp),Real.le_sqrt (by positivity) (by positivity)]
    rw [add_sq,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hq]
    have h₂ := mul_nonneg hb (sq_nonneg (√p - √q))
    rw [sub_sq,Real.sq_sqrt hp,Real.sq_sqrt hq] at h₂
    linarith
  rw [sub_sq,sub_sq,Real.sq_sqrt hp,Real.sq_sqrt hq,Real.sq_sqrt (add_nonneg hb hp),
    Real.sq_sqrt (add_nonneg hb hq)]
  linarith

theorem contracts (P Q : Law Bool) :
    (B.noisy P).distance (B.noisy Q) ≤ B.κ * P.distance Q := by
  rw [Law.distance,Law.distance,mul_sum]
  refine sum_le_sum fun y _ => (common (B.background_nonneg _)
    (mul_nonneg B.contrast.le (P.pos y)) (mul_nonneg B.contrast.le (Q.pos y))).trans_eq ?_
  rw [Real.sqrt_mul B.contrast.le,Real.sqrt_mul B.contrast.le,← mul_sub,mul_pow,
    Real.sq_sqrt B.contrast.le]


end BinaryDevice
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
