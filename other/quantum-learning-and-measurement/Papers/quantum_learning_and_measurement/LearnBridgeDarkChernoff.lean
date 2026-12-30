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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkMoment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exponent for a rescaled, clipped frequency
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

open scoped Classical in
/-- `mark` is given by `if P then 1 else 0`. -/
def mark (P : Prop) : ℝ := if P then 1 else 0

open scoped Classical in
theorem mark_pos (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

open scoped Classical in
theorem mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num

open scoped Classical in
theorem mark_yes {P : Prop} (h : P) : mark P = 1 := ite_eq_left h
open scoped Classical in
theorem mark_no {P : Prop} (h : ¬P) : mark P = 0 := ite_eq_right h

open scoped Classical in
theorem mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · rw [mark_yes hp,mark_yes (h hp)]
  rw [mark_no hp]
  exact mark_pos _

open scoped Classical in
theorem mark_union {P : Prop} {Q : I → Prop} (h : P → ∃ i, Q i) :
    mark P ≤ ∑ i : I, mark (Q i) := by
  by_cases hp : P
  · obtain ⟨i,hi⟩ := h hp
    refine (mark_mono (fun _ => hi)).trans (single_le_sum (f := fun j => mark (Q j))
      (fun j _ => mark_pos _) (mem_univ i))
  rw [mark_no hp]
  exact sum_nonneg fun _ _ => mark_pos _

open scoped Classical in
theorem mark_exp (x : ℝ) (hy : 0 ≤ y) (z : ℝ) :
    mark (x < z) ≤ Real.exp (-(y*x)) * Real.exp (y*z) := by
  by_cases hz : x < z
  · rw [mark_yes hz,← Real.exp_add,Real.one_le_exp_iff]
    linarith [mul_le_mul_of_nonneg_left hz.le hy]
  rw [mark_no hz]
  positivity

open scoped Classical in
theorem reading_tail (k : ℕ) (hx : 0 ≤ x) (h : (B.ρ + p.val) * (Real.exp x - 1) ≤ a) :
    (shots B p k).avg (fun z => mark (2*a < |reading B z - p.val|)) ≤
      2 * Real.exp (-(k * B.κ * x * a)) := by
  have hκ := B.contrast
  have hy : 0 ≤ k * B.κ * x := by positivity
  refine le_trans (Law.mono _ fun z => mark_exp (2*a) hy |reading B z - p.val|) ?_
  rw [Law.left]
  refine (mul_le_mul_of_nonneg_left (reading_mgf B p hx k) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  gcongr
  linarith [mul_le_mul_of_nonneg_left h hy]

open scoped Classical in
theorem scaled_tail (k : ℕ) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (h : w * (B.ρ + p.val) * (Real.exp x - 1) ≤ a)
    (hd : d * w ≤ k * B.κ * x * a) (ha : 0 ≤ a) :
    (shots B p k).avg (fun z => mark (2*a < w*|reading B z - p.val|)) ≤
      2 * Real.exp (-d) := by
  rcases hw.eq_or_lt with hw | hw
  · simp_rw [← hw,zero_mul,mark_no (not_lt_of_ge (by positivity : 0 ≤ 2*a)),Law.const]
    positivity
  have he (z : Outcomes k) : 2*a < w*|reading B z - p.val| ↔
      2*(a/w) < |reading B z - p.val| := by rw [← mul_div_assoc,div_lt_iff₀' hw]
  simp_rw [he]
  refine (reading_tail k hx ((le_div_iff₀' hw).mpr (by rwa [← mul_assoc]))).trans ?_
  rw [← mul_div_assoc]
  gcongr
  exact (le_div_iff₀ hw).mpr hd


end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
