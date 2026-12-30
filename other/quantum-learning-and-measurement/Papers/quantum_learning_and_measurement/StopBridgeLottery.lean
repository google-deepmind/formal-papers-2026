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

public import Papers.quantum_learning_and_measurement.StopBridgeScheduledBound
public import Papers.quantum_learning_and_measurement.StopBridgeCovariance
public import Mathlib.Analysis.Convex.Birkhoff

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.MemorySchedule
open Phase.VectorMemory

variable {p : ℕ}
open Phase.UnitaryMemory

/-- Abbreviation for `Equiv.Perm (Fin p)`. -/
abbrev Label (p : ℕ) := Equiv.Perm (Fin p)

/-- Randomly relabel the retained scales so that each incoming
coordinate has its original mean square. The weights are amplitudes. -/
structure Lottery (x y : Profile p) (B : Type) [Fintype B] where
  /-- `Lottery.weight` has type `B → ℝ`. -/
  weight : B → ℝ
  /-- `Lottery.label` has type `B → Label p`. -/
  label : B → Label p
  /-- `Lottery.positive` has type `∀ b, 0 < weight b`. -/
  positive : ∀ b, 0 < weight b
  /-- `Lottery.unit` has type `∑ b, weight b ^ 2 = 1`. -/
  unit : ∑ b, weight b ^ 2 = 1
  /-- `Lottery.balance` has type `∀ i, ∑ b, weight b ^ 2 * x (label b i) = y i`. -/
  balance : ∀ i, ∑ b, weight b ^ 2 * x (label b i) = y i

theorem lottery_equal (y : Profile p) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Lottery y y B) := by
  refine ⟨Unit,inferInstance,⟨⟨fun _ => 1,fun _ => Equiv.refl _,fun _ => zero_lt_one,?_,?_⟩⟩⟩
  · simp
  · simp

theorem restrict_positive {B : Type} [Fintype B] (w : B → ℝ) (hw : ∀ b, 0 ≤ w b)
    (f : B → ℝ) :
    ∑ b : {b // 0 < w b}, w b * f b = ∑ b, w b * f b := by
  let s := univ.filter (fun b => 0 < w b)
  rw [← sum_subtype s (fun b => show b ∈ s ↔ 0 < w b by simp [s]) (fun b => w b * f b)]
  refine sum_filter_of_ne ?_
  intro b _ h
  exact (hw b).lt_of_ne' (left_ne_zero_of_mul h)

theorem lottery_of_matrix {x y : Profile p} {M : Matrix (Fin p) (Fin p) ℝ}
    (hm : M ∈ doublyStochastic ℝ (Fin p)) (hy : M *ᵥ x = y) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Lottery x y B) := by
  obtain ⟨w,hw,ht,hs⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  refine ⟨{b // 0 < w b},inferInstance,⟨⟨fun b => Real.sqrt (w b),Subtype.val,
    fun b => Real.sqrt_pos.mpr b.property,?_,?_⟩⟩⟩
  · simpa only [Real.sq_sqrt (hw _),mul_one,ht] using
      (restrict_positive w hw (fun _ => 1)).trans (by simpa using ht)
  intro i
  simp only [Real.sq_sqrt (hw _)]
  rw [restrict_positive w hw (fun b => x (b i)),← hy,← hs,Matrix.sum_mulVec,Finset.sum_apply]
  simp only [Matrix.smul_mulVec,Pi.smul_apply,Matrix.permMatrix_mulVec,Function.comp_apply,
    smul_eq_mul]

end Phase.MemorySchedule
end

end Papers.quantum_learning_and_measurement
