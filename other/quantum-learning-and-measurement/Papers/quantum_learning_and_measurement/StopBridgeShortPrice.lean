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

public import Papers.quantum_learning_and_measurement.StopBridgeShortFault

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {h : ℕ} {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}

variable {L : Mat D → ℝ≥0∞} {k c ε η ρ : ℝ}

variable {B : Bool → Mat (Slots n D)} {P Q : Bool → ℝ}

namespace Short
variable {K : Bool → Matrix I (Slots n D) ℂ}

variable {d : ℕ}

theorem crossover (hd : 2 ≤ d) (he : 0 < ε)
    (ha : 1 / 2 < 4 * quadratic d n ε) :
    linear d n ε ≤ 2 * quadratic d n ε := by
  have hp : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  unfold quadratic at ha
  rw [← mul_div_assoc,lt_div_iff₀ (by linarith : 0 < (d:ℝ))] at ha
  have hh : 1/2 ≤ (n:ℝ) * ε := by
    by_contra! h
    have hx : 0 ≤ (n:ℝ) * ε := by positivity
    nlinarith [sq_lt_sq₀ hx (by norm_num) |>.mpr h]
  rw [linear,quadratic,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (n:ℝ) * ε by positivity)]

theorem quadratic_nonneg (d n : ℕ) (ε : ℝ) : 0 ≤ quadratic d n ε := by
  unfold quadratic
  positivity

theorem combine (hd : 2 ≤ d) (he : 0 < ε) (hp : 0 < η)
    (hm : 1 - η ≤ 4 * quadratic d n ε)
    (hk : 4 ≤ k) (hl : log (1 / η) ≤ k * linear d n ε) :
    log (1/η) ≤ 2 * k * scale d n ε := by
  have hh : 0 ≤ linear d n ε := by unfold linear;positivity
  have hv : 0 ≤ k := by linarith
  rw [scale,mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (hl.trans (mul_le_mul_of_nonneg_right (by linarith) hh)) ?_
  rcases le_or_gt (4 * quadratic d n ε) (1/2) with ha | ha
  · exact (log_miss hp (quadratic_nonneg _ _ _) hm ha).trans
      (mul_le_mul_of_nonneg_right (by linarith) (quadratic_nonneg _ _ _))
  rw [mul_comm 2,mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left (crossover hd he ha) hv)

theorem linear_miss (hc : confidence B ε η) (ht : JointTester B)
    (hn : law B 1 true = 1) (ho : ordinary D ε) (hp : 0 < η) (hu : η ≤ 1) :
    log (1/η) ≤ 12 * π * linear (Fintype.card D) n ε := by
  have hh := hc.exact ht hn ho hp hu
  have hd : 0 < (Fintype.card D:ℝ) := Nat.cast_pos.mpr (by have := ho.1;omega)
  have he := ho.2.1
  rw [linear]
  field_simp at hh ⊢
  linarith

theorem joint_exponent (hc : confidence B ε η) (ht : JointTester B)
    (hn : law B 1 true = 1) (ho : ordinary D ε) (hp : 0 < η) (hu : η ≤ 1) :
    log (1/η) ≤ 24 * π * scale (Fintype.card D) n ε := by
  rw [show 24*π=2*(12*π) by ring]
  exact combine ho.1 ho.2.1 hp (miss hc ht hn ho.1 ho.2.1 ho.2.2.1)
    (by linarith [pi_gt_three]) (linear_miss hc ht hn ho hp hu)

end Short
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
