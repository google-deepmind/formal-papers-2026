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

public import Papers.quantum_learning_and_measurement.StopBridgeProbeShift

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

omit [DecidableEq D] in
theorem cycle_exists (hd : 2 ≤ Fintype.card D) :
    ∃ σ : Equiv.Perm D, ∀ i, σ i ≠ i := by
  let _ : NeZero (Fintype.card D) := ⟨by omega⟩
  let e := Fintype.equivFin D
  let τ := Equiv.addRight (1 : Fin (Fintype.card D))
  refine ⟨(e.trans τ).trans e.symm,fun i hi => ?_⟩
  have hh : e i + 1 = e i := by
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply,τ,Equiv.coe_addRight]
      using congrArg e hi
  have h1 : (1 : Fin (Fintype.card D)) = 0 := add_left_cancel (hh.trans (add_zero _).symm)
  have h2 := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt hd] at h2

omit [DecidableEq D] in
theorem outside_pair (hd : 3 ≤ Fintype.card D) (i j : D) :
    ∃ k : D, k ≠ i ∧ k ≠ j := by
  classical
  have h : #({i,j} : Finset D) < #(univ : Finset D) := by
    have hh := card_insert_le i ({j}:Finset D)
    rw [card_singleton] at hh
    rw [card_univ]
    exact lt_of_le_of_lt hh hd
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨k,by simpa only [mem_insert,mem_singleton,not_or] using hk⟩

/-- `cycle` is given by `shift i j + 2 * shift (σ i) j`. -/
def cycle (σ : Equiv.Perm D) (i j : D) := shift i j + 2 * shift (σ i) j

theorem cycle_balanced (σ : Equiv.Perm D) : Balanced (cycle σ) 3 := by
  intro j
  rw [show (∑ i, cycle σ i j) = ∑ i, (shift i j + 2 * shift (σ i) j) from rfl,
    sum_add_distrib,← Finset.mul_sum,Equiv.sum_comp σ (fun i => shift i j),
    shift_balanced j]
  norm_num

end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
