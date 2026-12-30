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

public import Papers.quantum_learning_and_measurement.ResetBridgePriorProjection

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix MeasureTheory Filter Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
    ENNReal
noncomputable section
namespace QuantumLearning.Reset.CosinePrior
variable {κ Ω d D : Type} [Fintype κ] [DecidableEq κ] [Fintype Ω]
  [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  {h B ε δ : ℝ}
open QuantumLearning.Block QuantumLearning.Block.Lower
variable {s : Split D d} {q : Coordinates d κ}
variable {p : Mat d → Ω → ℝ} {L : ℝ} {x : κ → ℝ} {e : Experiment κ Ω}

variable {u : κ → ℝ}

theorem hs_bound (X : Mat D) {r : ℝ} (hr : 0 < r) (hn : ‖X‖ ≤ r) :
    Lower.hs X ≤ r * traceNorm X := by
  have hh : ‖r⁻¹ • star X‖ ≤ 1 := by
    rw [norm_smul,norm_star,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hr,mul_one]
    exact hn
  have ht := trace_dual_bound X hh
  rw [pair,smul_mul_assoc,trace_smul,Complex.smul_re,smul_eq_mul,inv_mul_le_iff₀ hr] at ht
  exact ht

theorem loss_exact (hs : s.DoublesTrace) (q : Coordinates d κ) (u x : κ → ℝ) :
    loss u x = Lower.hs (matrix s q u - matrix s q x) := by
  rw [matrix,matrix,add_sub_add_left_eq_sub,← map_sub,perturb_hs hs]
  rfl

theorem loss_failure (hu : u ∈ region s q h) (hx : x ∈ region s q h) :
    loss u x ≤ 4 * Fintype.card κ * h^2 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (2*h)^2) ?_).trans_eq ?_
  · intro i _
    have hu' := mem_box.mp (region_box _ _ _ hu) i
    have hx' := mem_box.mp (region_box _ _ _ hx) i
    exact sq_le_sq.mpr ((abs_sub _ _).trans
      ((add_le_add hu' hx').trans (by rw [← two_mul]; exact le_abs_self _)))
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    ring

theorem loss_success [Nonempty D] (hh : 0 < h) (hs : s.DoublesTrace)
    (hu : u ∈ region s q h) (hx : x ∈ region s q h)
    (ht : traceNorm (matrix s q u - matrix s q x) ≤ 12 * Fintype.card D * ε) :
    loss u x ≤ 4 * radius (Fintype.card D) h * (12 * Fintype.card D * ε) := by
  have hr := hh.trans_le (radius_ge (Fintype.card_pos (α := D)) hh.le)
  have hn : ‖matrix s q u - matrix s q x‖ ≤ 4 * radius (Fintype.card D) h := by
    rw [matrix,matrix,add_sub_add_left_eq_sub]
    exact (norm_sub_le _ _).trans
      ((add_le_add (region_bound hh hu) (region_bound hh hx)).trans_eq (by ring))
  rw [loss_exact hs q]
  exact (hs_bound _ (by positivity) hn).trans (mul_le_mul_of_nonneg_left ht (by positivity))

end QuantumLearning.Reset.CosinePrior

end

end Papers.quantum_learning_and_measurement
