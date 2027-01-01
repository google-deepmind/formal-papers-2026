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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledLaboratory

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The pooled guarantee for a prepared laboratory with no prior information
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

variable {n q : ℕ} {p : Law n}
/-- `fresh` is given by `Matrix.of fun _ _ => (1/2:ℂ)^n`. -/
def fresh (n : ℕ) : State n Unit := Matrix.of fun _ _ => (1/2:ℂ)^n

theorem blank (n : ℕ) : gram (fresh n) = start n := by
  ext x y
  rw [start_entry,gram,Matrix.mul_apply]
  simp only [conjTranspose_apply,fresh,of_apply,Complex.star_def,map_pow,map_div₀,map_one,
    map_ofNat,← mul_pow]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, one_div, Finset.sum_const,
      Finset.card_singleton, one_smul, inv_pow]
  norm_num
  rw [one_div,inv_pow]

/-- `Run` is given by `Laboratory n Unit q (fresh n) p`. -/
def Run (q : ℕ) (p : Law n) : Prop := Laboratory n Unit q (fresh n) p

theorem from_lab (h : Run q p) : Tree n q (start n) p := by
  rw [← blank]
  exact recorded h

theorem unrestricted (h : Run q p) (m : ℕ) :
    discount^q * (score^m * within p m) ≤ low 0 ^ n := pooled (from_lab h) m

theorem accuracy (h : Run q p) (hq : q ≤ 2 * n) :
    within p (n/10000) ≤ (0.9101:ℝ)^(n/10000) :=
  shared (from_lab h) hq (Nat.mul_div_le _ _)

theorem finite_lab {p : Law 1000000} (h : Run q p) :
    (q ≤ 2000000 → within p 100 < 1/12000) ∧
    (q ≤ 2001000 → within p 100 < 1/75) :=
  million_devices (from_lab h)

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
