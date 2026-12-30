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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkLadder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Uniform summability of the screening loads
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

open scoped Classical in
/-- `ceiling` is given by `4 * Info.depth 1 x`. -/
def ceiling (x : ℝ) := 4 * Info.depth 1 x

open scoped Classical in
theorem ceiling_ge (x : ℝ) : 4 ≤ ceiling x := by
  rw [ceiling,Info.depth]
  linarith [le_max_left (1:ℝ) (Real.log (Info.depth 0 x))]

open scoped Classical in
theorem ceiling_pos (x : ℝ) : 0 < ceiling x := by linarith [ceiling_ge x]

open scoped Classical in
theorem Ladder.upper (hl : Ladder x r m₀) (hi : i₀ ≤ m₀) :
    rung x m₀ i₀ ≤ ceiling x :=
  mul_le_mul_of_nonneg_left (Info.depth_decreases hl.large.le (by omega)) (by norm_num)

open scoped Classical in
theorem Ladder.round_bound (hl : Ladder x r m₀) :
    (m₀:ℝ)+1 ≤ ceiling x := (hl.linear le_rfl).trans (hl.upper le_rfl)

open scoped Classical in
theorem Ladder.sum (hl : Ladder x r m₀) :
    ∑ i ∈ range (m₀+1), rung x m₀ i ≤ ceiling x ^ 2 := by
  refine (sum_le_sum (g := fun _ => ceiling x) fun i hi =>
    hl.upper (Nat.le_of_lt_succ (mem_range.mp hi))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,sq]
  exact mul_le_mul_of_nonneg_right hl.round_bound (ceiling_pos _).le

open scoped Classical in
theorem Ladder.pair (hl : Ladder x r m₀) (hi : i₀ < m₀) :
    Real.exp (-rung x m₀ i₀) * rung x m₀ (i₀+1) ≤ 4 * (2/3:ℝ)^i₀ := by
  refine (mul_le_mul_of_nonneg_left (hl.next hi) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hh : -rung x m₀ i₀ + rung x m₀ i₀ / 4 ≤ (i₀:ℝ)*(-(1/2)) := by
    linarith [hl.linear hi.le,Nat.cast_nonneg (α := ℝ) i₀]
  refine (Real.exp_le_exp.mpr hh).trans ?_
  rw [Real.exp_natCast_mul,Real.exp_neg]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (1/2)]

open scoped Classical in
theorem Ladder.series (hl : Ladder x r m₀) :
    ∑ i ∈ range m₀, Real.exp (-rung x m₀ i) * rung x m₀ (i+1) ≤ 12 := by
  have hh := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num : (2:ℝ)/3 < 1)
  refine (sum_le_sum fun i hi => hl.pair (mem_range.mp hi)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hh.summable.sum_le_tsum _ (fun _ _ => by positivity))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [hh.tsum_eq]
  norm_num

open scoped Classical in
theorem Ladder.last (hl : Ladder x r m₀) :
    Real.exp (-rung x m₀ m₀) ≤ 1/x := by
  have hx := zero_lt_one.trans hl.large
  rw [endpoint,Info.depth,Info.depth,Real.exp_neg,one_div]
  refine inv_anti₀ hx ?_
  rw [← Real.log_le_log_iff hx (Real.exp_pos _),Real.log_exp]
  linarith [le_max_right (1:ℝ) (Real.log x),le_max_left (1:ℝ) (Real.log x)]


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
