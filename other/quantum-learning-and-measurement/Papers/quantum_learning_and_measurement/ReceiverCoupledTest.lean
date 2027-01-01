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

public import Papers.quantum_learning_and_measurement.ReceiverCoupledVector

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite test for how much shared errors can change the comparison
-/

noncomputable section
namespace QuantumLearning.Receiver.Robust


/-- Fields of `Row` for A finite test for how much shared errors can change the comparison: `n`,
`lo`, `hi`, `least`. -/
structure Row where
  /-- `Row.n` has type `ℕ`. -/
  n : ℕ
  /-- `Row.lo` has type `ℕ`. -/
  lo : ℕ
  /-- `Row.hi` has type `ℕ`. -/
  hi : ℕ
  /-- `Row.least` has type `ℕ`. -/
  least : ℕ

/-- `Row.lower` is given by `(r.lo:ℝ) / 10^11`. -/
def Row.lower (r : Row) := (r.lo:ℝ) / 10^11
/-- `Row.upper` is given by `(r.hi:ℝ) / 10^11`. -/
def Row.upper (r : Row) := (r.hi:ℝ) / 10^11
/-- `Row.floor` is given by `(r.least:ℝ) / 10^11`. -/
def Row.floor (r : Row) := (r.least:ℝ) / 10^11
/-- `Row.left` is given by `visibility r.n ^ 2 * r.lower`. -/
def Row.left (r : Row) := visibility r.n ^ 2 * r.lower
/-- `Row.right` is given by `visibility r.n ^ 2 * r.upper`. -/
def Row.right (r : Row) := visibility r.n ^ 2 * r.upper

/-- `Tag` is given by `(c + r.right ≤ k) ∨ (r.right ≤ c ∧ c - r.left ≤ k ∧ r.right*δ ≤
r.floor*(c-r.right)) ∨ (c ≤ r.left ∧ r.right - c ≤ k ∧ r.right*δ ≤ r.floor*(r.left-c))`. -/
def Tag (r : Row) (δ c k : ℝ) :=
  (c + r.right ≤ k) ∨
  (r.right ≤ c ∧ c - r.left ≤ k ∧ r.right*δ ≤ r.floor*(c-r.right)) ∨
  (c ≤ r.left ∧ r.right - c ≤ k ∧ r.right*δ ≤ r.floor*(r.left-c))

theorem allowance_nonneg {δ : ℝ} (hd : 0 ≤ δ) : 0 ≤ allowance δ :=
  div_nonneg (mul_nonneg hd reference_pos.le) (by norm_num)

theorem change_bound {δ a c k L x y : ℝ} {r : Row} (hd : 0 ≤ δ) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hl : r.left ≤ a) (hu : a ≤ r.right)
    (hL : allowance r.floor ≤ L) (ht : Tag r δ c k)
    (hx : |x| ≤ allowance δ) (hy : y ^ 2 ≤ L ^ 2 + 2 * L * x + allowance δ ^ 2) :
    c*y ≤ c*L + a*x + k*allowance δ := by
  have hf : 0 ≤ r.floor := by unfold Row.floor; positivity
  have hL0 := (allowance_nonneg hf).trans hL
  have he := allowance_nonneg hd
  have hr (z z' : ℝ) (hz : 0 ≤ z) (hz' : z ≤ z') (hh : r.right*δ ≤ r.floor*z) :
      a*allowance δ ≤ L*z' := by
    refine le_trans ?_ (mul_le_mul hL hz' hz hL0)
    unfold allowance
    have he' := (mul_le_mul_of_nonneg_right hu hd).trans hh
    linarith only [mul_le_mul_of_nonneg_right he' reference_pos.le]
  rcases ht with h|⟨h,j,g⟩|⟨h,j,g⟩
  · exact (loose_edge hc ha hL0 he hx hy).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [hu,h]) he) _)
  · have he' := hr _ (c-a) (sub_nonneg.mpr h) (by linarith only [hu]) g
    exact (left_edge hc ha hL0 he hx hy (hu.trans h) he').trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [hl,j]) he) _)
  · have he' := hr _ (a-c) (sub_nonneg.mpr h) (by linarith only [hl]) g
    exact (right_edge hc ha hL0 he hx hy (h.trans hl) he').trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith only [hu,j]) he) _)

end QuantumLearning.Receiver.Robust


end

end Papers.quantum_learning_and_measurement
