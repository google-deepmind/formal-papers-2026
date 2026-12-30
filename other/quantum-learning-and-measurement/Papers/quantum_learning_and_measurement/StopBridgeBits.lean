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

public import Papers.quantum_learning_and_measurement.StopBridgeBudgetLower

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
variable {A' : Mat (D × D) → Prop} {p : ℝ}
namespace Bits
variable {b d L j : ℕ} {Q : ℝ}

/-- `bits` is given by `log b / log 2`. -/
def bits (b : ℕ) := log b / log 2

/-- `levels` is given by `min (b-1) d`. -/
def levels (d b : ℕ) := min (b-1) d

/-- `budget` is given by `cap * (Q / bits (cap+1))`. -/
def budget (cap : ℕ) (Q : ℝ) := cap * (Q / bits (cap+1))

/-- `total` is given by `cap * min (((L-1:ℕ):ℝ)) (Q / bits (cap+1))`. -/
def total (cap L : ℕ) (Q : ℝ) := cap * min (((L-1:ℕ):ℝ)) (Q / bits (cap+1))

theorem log_two : 0 < log 2 := log_pos (by norm_num)

theorem bits_pos (hb : 1 < b) : 0 < bits b :=
  div_pos (log_pos (by exact_mod_cast hb)) log_two

theorem bits_nonneg (b : ℕ) : 0 ≤ bits b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · simp [bits,h]
  exact div_nonneg (log_nonneg (by exact_mod_cast h)) log_two.le

theorem ratio {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (x-1)*log y ≤ (y-1)*log x := by
  have hx' : 0 < x := by linarith
  have hy := hx'.trans_le hxy
  have h1 := log_le_sub_one_of_pos (div_pos hy hx')
  rw [log_div hy.ne' hx'.ne'] at h1
  have h2 := log_le_sub_one_of_pos (inv_pos.mpr hx')
  rw [log_inv] at h2
  have hl := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx)
  have hr := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hxy)
  rw [div_eq_mul_inv] at hl
  have he : (y-1)*(x*x⁻¹-1) = 0 := by rw [mul_inv_cancel₀ hx'.ne',sub_self,mul_zero]
  linarith only [hl,hr,he]

theorem ratio_bits (hb : 1 ≤ b) (hb' : b ≤ cap + 1) :
    (b-1:ℝ) * bits (cap+1) ≤ cap * bits b := by
  have hh := ratio (show (1:ℝ) ≤ b by exact_mod_cast hb)
    (show (b:ℝ) ≤ ((cap+1:ℕ):ℝ) by exact_mod_cast hb')
  rw [bits,bits,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ log_two.le
  simpa only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hh

theorem estimate (hb : levels d b ≤ cap) :
    (levels d b:ℝ) * bits (cap+1) ≤ cap * bits b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · simp [levels,h,bits]
  rcases le_total b (cap+1) with h1 | h1
  · refine le_trans ?_ (ratio_bits h h1)
    apply mul_le_mul_of_nonneg_right _ (bits_nonneg _)
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub h]
    exact Nat.cast_le.mpr (min_le_left _ _)
  refine mul_le_mul (Nat.cast_le.mpr hb) ?_ (bits_nonneg _) (by positivity)
  exact div_le_div_of_nonneg_right (log_le_log (by positivity)
    (Nat.cast_le.mpr h1)) log_two.le

end Bits
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
