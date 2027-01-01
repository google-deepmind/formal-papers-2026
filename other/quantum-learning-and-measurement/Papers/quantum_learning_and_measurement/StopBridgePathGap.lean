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

public import Papers.quantum_learning_and_measurement.StopBridgePathDecision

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

open Transcript
variable {F : Mat D → Y → ℂ} {T : Y → ℝ} {ε η p q : ℝ}

theorem pathModel.empty_path (hf : pathModel F N) (y : Y) (hy : N y = 0) (u : D → ℂ) :
    F (Matrix.diagonal u) y = F 1 y := by
  obtain ⟨_,Ω,hΩ,C,R,hr⟩ := hf
  let _ := hΩ
  have h1 := hr (fun _ => 1) y
  rw [Matrix.diagonal_one] at h1
  have he : (univ : Finset (Fin (N y))) = ∅ := by rw [hy];simp
  rw [hr,h1]
  simp only [he,prod_empty]

namespace PathTest
variable (h : PathTest F N T)
include h

theorem gap (u : D → ℂ) :
    pathAcceptance F T 1 - pathAcceptance F T (Matrix.diagonal u) ≤ calls (F 1) N := by
  rw [pathAcceptance,pathAcceptance,accept,accept,← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : N y = 0
  · simp only [squareLaw]
    rw [h.paths.empty_path _ hy,sub_self,hy,Nat.cast_zero,mul_zero]
  refine (sub_le_self _ (mul_nonneg (sq_nonneg _) (h.read y).1)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((h.read y).2.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy)) (sq_nonneg _)

theorem endpoint (hd : 2 ≤ Fintype.card D) (he : ε ≤ 1)
    (hq : ∀ V, qualifies ε V → pathAcceptance F T V ≤ η) :
    pathAcceptance F T 1 - η ≤ calls (F 1) N := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  have hz : ‖(-1:ℂ)‖ = 1 := by simp
  have hs : 2*ε ≤ ‖(-1:ℂ)-1‖ := by
    rw [show (-1:ℂ)-1 = -(2:ℂ) by ring,norm_neg,Complex.norm_ofNat]
    linarith
  exact (sub_le_sub_left (hq _ (shift_qualifies hd i hz hs)) _).trans
    (h.gap (fun j => (-1:ℂ)^shift i j))

end PathTest
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
