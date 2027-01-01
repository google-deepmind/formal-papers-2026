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

public import Papers.quantum_learning_and_measurement.StopBridgeWordBound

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

theorem row_budget (s : Slots n D) : ∑ x, exposure n shift x s = n := by
  rw [shift_balanced.total,one_mul]

theorem joint_mean (ht : JointTester B) (hk : ∀ y, B y = (K y)ᴴ * K y) :
    ∑ x, ∑ u, meanSquare (quotient (weights K u) (exposure n shift x)) = n := by
  apply integrated (E:=fun x _ => exposure n shift x) _ _ (fun _ s => row_budget s)
  · exact normalized_rows ht hk 1 (by simp)
  intro x z hz
  have hh := (joint_record ht hk shift_balanced).sphere x z hz
  simp only [fault_expand] at hh
  exact hh

theorem joint_rows (ht : JointTester B) (hk : ∀ y, B y = (K y)ᴴ * K y) (hz : ‖z‖ = 1) :
    ∑ x, ∑ u, ‖fault K shift x u z - row K 1 u‖^2 ≤ (n:ℝ)^2 * ‖z-1‖^2 := by
  simp only [fault_expand]
  have hh := joint_record ht hk shift_balanced
  have hh' (x : D) (w : ℂ) (hw : ‖w‖ = 1) := hh.sphere x w hw
  simp only [fault_expand] at hh'
  exact distance (C:=weights K) (E:=fun x _ => exposure n shift x)
    hh.normalize hh' (fun _ s => row_budget s) hz

theorem no_rejection (ht : JointTester B) (hn : law B 1 true = 1)
    (hk : ∀ y, B y = (K y)ᴴ * K y) (i : I) : row K 1 (false,i) = 0 := by
  have hh := normalized ht 1 (by simp)
  rw [Fintype.sum_bool,hn,law_row hk] at hh
  have h := single_le_sum (s:=univ) (f:=fun j => ‖row K 1 (false,j)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  apply norm_eq_zero.mp
  nlinarith

theorem reject (ht : JointTester B) (hn : law B 1 true = 1) (hz : ‖z‖ = 1) :
    ∑ x, law B (gate (shift x) z) false ≤ (n:ℝ)^2 * ‖z-1‖^2 := by
  obtain ⟨K,hk⟩ := decompose ht
  refine le_trans ?_ (joint_rows ht hk hz)
  refine sum_le_sum fun x _ => ?_
  rw [law_row hk,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [no_rejection ht hn hk,sub_zero,fault]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

end Short
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
