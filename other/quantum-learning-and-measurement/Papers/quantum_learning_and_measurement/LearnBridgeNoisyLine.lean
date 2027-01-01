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

public import Papers.quantum_learning_and_measurement.LearnBridgeEntropyShift

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Squared change summed over all alternatives for either event of the reported bit
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Lines
open QuantumLearning.Control.Probe (Op)
open QuantumLearning.Control.Volterra
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G r a b : ℝ} {I : Type} [Fintype I] {u : I → ℤ}

open ProductTest Info
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (D : Setting H G) (A : Readout H F Bool) (B : BinaryDevice)

/-- `bits` is given by `B.noisy (records D A z)`. -/
def bits (z : Line) := B.noisy (records D A z)

/-- `baseP` is given by `(bits D A B quiet).p y`. -/
def baseP (y : Bool) := (bits D A B quiet).p y

/-- `gain` is given by `|(bits D A B (n,a)).p y - baseP D A B y|`. -/
def gain (n : ℤ) (a : ℝ) (y : Bool) :=
  |(bits D A B (n,a)).p y - baseP D A B y|

omit [CompleteSpace F] in
theorem ref (y : Bool) : baseP D A B y = (B.noisy (reference D A)).p y := by
  rw [baseP,bits,quiet,records_zero]

omit [CompleteSpace F] in
theorem unit_ref (y : Bool) : (reference D A).p y ≤ 1 :=
  (single_le_sum (fun y _ => (reference D A).pos y) (mem_univ y)).trans_eq
    (reference D A).total

omit [CompleteSpace F] in
theorem gain_eq (n : ℤ) (a : ℝ) (y : Bool) :
    gain D A B n a y = B.κ * |(records D A (n,a)).p y - (reference D A).p y| := by
  rw [gain,ref,bits,B.gap]

theorem gain_bound (n : ℤ) (a : ℝ) (y : Bool) :
    gain D A B n a y ≤
      2 * min B.κ (√(baseP D A B y * B.κ)) * ‖D.meanMove n (√a)‖ +
        B.κ * D.powerMove n (√a) := by
  have hh : B.κ * √((reference D A).p y) ≤ min B.κ (√(baseP D A B y * B.κ)) := by
    have hk := B.contrast
    have hp := (reference D A).pos y
    rw [ref]
    refine le_min (mul_le_of_le_one_right hk.le (Real.sqrt_le_one.mpr (unit_ref D A y))) ?_
    rw [Real.le_sqrt (by positivity) (mul_nonneg ((B.noisy _).pos _) hk.le),
      mul_pow,Real.sq_sqrt hp]
    exact le_trans (le_of_eq (by ring : B.κ^2 * (reference D A).p y =
      B.κ * (reference D A).p y * B.κ)) (mul_le_mul_of_nonneg_right (B.sent _ y) hk.le)
  rw [gain_eq]
  refine (mul_le_mul_of_nonneg_left (effect_gap D A n a y) B.contrast.le).trans ?_
  rw [mul_add,← mul_assoc B.κ,mul_left_comm B.κ]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh zero_le_two) (norm_nonneg _)) le_rfl

/-- `movement` is given by `2*G^2 + (32/9)*G^4`. -/
def movement (G : ℝ) := 2*G^2 + (32/9)*G^4

/-- `bias` is given by `(8/9) * G^4`. -/
def bias (G : ℝ) := (8/9) * G^4

/-- `penalty` is given by `8*bias G + 2*(movement G)^2`. -/
def penalty (G : ℝ) := 8*bias G + 2*(movement G)^2

theorem movement_nonneg (G : ℝ) : 0 ≤ movement G := by unfold movement; positivity
theorem bias_nonneg (G : ℝ) : 0 ≤ bias G := by unfold bias; positivity
theorem penalty_nonneg (G : ℝ) : 0 ≤ penalty G := by unfold penalty bias; positivity

variable [FiniteDimensional ℂ H]

theorem movement_le (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, D.powerMove (u i) (√a) ≤ movement G * a := by
  refine (D.gaussian_bessel hu ha.1).trans ?_
  have hh := mul_nonneg (sub_nonneg.mpr (show a^2 ≤ a from pow_le_of_le_one ha.1 ha.2
    (by decide : 2 ≠ 0))) (show 0 ≤ G^4 by positivity)
  unfold movement
  linarith

theorem movement_sq (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, (D.powerMove (u i) (√a))^2 ≤ (movement G)^2*a^2 := by
  rw [← mul_pow]
  have h := movement_le D hu ha
  have hp (i : I) : 0 ≤ D.powerMove (u i) (√a) := D.power_pos _ _
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg (fun i _ => hp i)) h 2)
  rw [sq,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hp j) (mem_univ i)) (hp i)

theorem gain_sq (hu : Located u) (ha : a ∈ Set.Icc (0 : ℝ) 1) (y : Bool) :
    ∑ i, (gain D A B (u i) a y)^2 ≤ penalty G * B.κ^2 * a^2 := by
  have hl (i : I) : gain D A B (u i) a y ≤
      (2*B.κ) * ‖D.meanMove (u i) (√a)‖ + B.κ * D.powerMove (u i) (√a) :=
    (gain_bound D A B (u i) a y).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
        (norm_nonneg _)) le_rfl)
  refine (normSum_two (fun _ => abs_nonneg _) hl).trans ?_
  simp only [mul_pow,← mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (D.gaussian_bias hu ha.1) (sq_nonneg (2*B.κ))
  rw [mul_pow] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (movement_sq D hu ha) (sq_nonneg B.κ)
  unfold penalty bias
  linarith only [h₁,h₂]


end Lines
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
