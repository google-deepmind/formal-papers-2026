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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledPotential
public import Papers.quantum_learning_and_measurement.PaperAuditQuotaRates

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The generating function pays for all correct entries, even on correlated lists
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

variable {n : ℕ}
/-- Abbreviation for `Answers n → Answers n → ℝ`. -/
abbrev Law (n : ℕ) := Answers n → Answers n → ℝ

/-- `announce` is given by `fun j x => if g = j then (C x x).re else 0`. -/
def announce (C : Mat (Answers n)) (g : Answers n) : Law n :=
  fun j x => if g = j then (C x x).re else 0

/-- `average` is given by `∑ g, ∑ x, f (errors g x) * p g x`. -/
def average (p : Law n) (f : ℕ → ℝ) := ∑ g, ∑ x, f (errors g x) * p g x
/-- `moment` is given by `average p (fun j => score^j)`. -/
def moment (p : Law n) := average p (fun j => score^j)
/-- `within` is given by `average p (fun j => if j ≤ m then 1 else 0)`. -/
def within (p : Law n) (m : ℕ) := average p (fun j => if j ≤ m then 1 else 0)

theorem diagonal_entry (g x : Answers n) :
    tally g x x = ((score ^ errors g x : ℝ) : ℂ) := by
  rw [tally,Stream.tensor_apply,← tilted_power,Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [read_apply,ite_eq_left rfl,tilt]
  by_cases h : g i = x i
  · rw [h,ite_eq_left rfl,ite_eq_left rfl,Complex.ofReal_one]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

lemma off_diagonal (g x y : Answers n) (h : x ≠ y) : tally g x y = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  rw [tally,Stream.tensor_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [read_apply,ite_eq_right hi])

lemma paid (C : Mat (Answers n)) (g : Answers n) :
    moment (announce C g) = rp C (tally g) := by
  unfold moment average
  rw [Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
  · unfold rp
    rw [Matrix.trace,Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [diag_apply,Matrix.mul_apply,Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · rw [diagonal_entry,announce,ite_eq_left rfl,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
    intro y _ hy
    rw [off_diagonal g y x hy,mul_zero]
  intro y _ hy
  simp [announce,Ne.symm hy]

theorem terminal_bound (K : Fin n → ℕ) {C : Mat (Answers n)} (hc : C.PosSemidef)
    (g : Answers n) : moment (announce C g) ≤ bank K C := by
  rw [paid]
  exact rp_order hc (tally_le K g)

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
