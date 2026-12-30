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

public import Papers.quantum_learning_and_measurement.BlockAlgebra

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The swap and transfer, in arbitrary ambient tensor coordinates

We prove the exchange formula for a rank-one cut from a column of any matrix U.
The unweighted swap squares to the product of the two support projections.
This gives the bound on the weighted swap without a dimension factor.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]

variable (m : Model D d) (w : Wires I D A)

/-- Signed swap, before conjugation by the two inverse square roots. -/
def bare (i j : I) : A :=
  ∑ a : d, ∑ b : d, w.put i (m.signed (e a b)) * w.put j (m.signed (e b a))

/-- Wᵢⱼ from the manuscript. -/
def swap (i j : I) : A :=
  ∑ a : d, ∑ b : d, w.put i (m.tangent (e a b)) * w.put j (m.tangent (e b a))

variable {i j : I}

theorem star_bare (h : i ≠ j) : star (bare m w i j) = bare m w i j := by
  simp only [bare, star_sum, star_mul, ← map_star, m.adjoint, star_e]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (w.disjoint h.symm _ _).eq

private theorem bare_row (h : i ≠ j) (a b : d) :
    w.put i (m.signed (e a b)) * w.put j (m.signed (e b a)) * bare m w i j =
      w.put i (m.plain (e a a)) * w.put j (m.plain (e b b)) := by
  unfold bare
  simp only [Finset.mul_sum, (w.disjoint h.symm _ _).mul_mul_mul_comm, ← map_mul, m.pair]
  rw [sum_eq_single_of_mem b (mem_univ b)]
  · rw [sum_eq_single_of_mem a (mem_univ a)]
    · simp
    · intro k _ hk
      rw [e_mul_e_ne _ _ _ _ hk.symm]
      simp
  · intro c _ hc
    apply sum_eq_zero
    intro k _
    rw [e_mul_e_ne _ _ _ _ hc.symm]
    simp

theorem bare_sq (h : i ≠ j) :
    bare m w i j * bare m w i j =
      w.put i (m.plain 1) * w.put j (m.plain 1) := by
  conv_lhs => lhs; unfold bare
  simp only [Finset.sum_mul, bare_row m w h]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, sum_e]

theorem norm_bare (h : i ≠ j) : ‖bare m w i j‖ ≤ 1 := by
  have hs : IsSelfAdjoint (bare m w i j) := star_bare m w h
  rw [← sq_le_one_iff₀ (norm_nonneg _), ← hs.norm_mul_self, bare_sq m w h]
  have hp := (IsStarProjection.one (Mat d)).map m.plain
  exact ((hp.map (w.put i)).mul (hp.map (w.put j)) (w.disjoint h _ _)).norm_le

private theorem wire_mul (h : i ≠ j) (B C G H : Mat D) :
    w.put i B * w.put j C * (w.put i G * w.put j H) =
      w.put i (B * G) * w.put j (C * H) := by
  rw [(w.disjoint h.symm C G).mul_mul_mul_comm, map_mul, map_mul]

theorem swap_eq (h : i ≠ j) :
    swap m w i j = (w.put i m.L * w.put j m.L) * bare m w i j *
      (w.put i m.L * w.put j m.L) := by
  simp only [swap, bare, Finset.mul_sum, Finset.sum_mul, wire_mul w h, m.tangent_apply]

theorem star_swap (h : i ≠ j) : star (swap m w i j) = swap m w i j := by
  simp only [swap, star_sum, star_mul, ← map_star, m.star_tangent, star_e]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => (w.disjoint h.symm _ _).eq

theorem norm_swap (h : i ≠ j) : ‖swap m w i j‖ ≤ 4 := by
  have hb : ‖w.put i m.L * w.put j m.L‖ ≤ 2 := by
    apply (norm_mul_le _ _).trans
    apply le_trans _ m.lower
    rw [sq]
    exact mul_le_mul (NonUnitalStarAlgHom.norm_apply_le _ _)
      (NonUnitalStarAlgHom.norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)
  rw [swap_eq m w h]
  apply (norm_mul_le _ _).trans
  have h₂ := (norm_mul_le _ _).trans (mul_le_mul hb (norm_bare m w h)
    (norm_nonneg _) (by norm_num))
  exact (mul_le_mul h₂ hb (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem expand_column (U : Mat d) (a b : d) :
    ∑ c, U c a • e c b = U * e a b := by
  simp_rw [← e_mul_mul_e _ _ _ _ U]
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_e, one_mul]

private theorem exchange_row (h : i ≠ j) (U : Mat d) (a b : d) :
    (∑ c, w.put i (m.tangent (e b c)) * w.put j (m.tangent (e c b))) *
      w.put i (m.transfer (U * e a a * star U)) =
    star (w.put i (m.tangent (U * e a b))) * w.put j (m.tangent (U * e a b)) := by
  rw [← map_star, m.star_tangent, star_mul, star_e, Finset.sum_mul]
  conv_rhs => rhs; rw [← expand_column, map_sum, map_sum]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [(w.disjoint h.symm _ _).right_comm, ← map_mul, m.right_action,
    ← mul_assoc, ← mul_assoc, e_mul_mul_e, smul_mul_assoc,
    map_smul, map_smul, smul_mul_assoc, map_smul, map_smul, mul_smul_comm]

/-- A matrix-unit form of the partial trace identity for each selected column.
The projection acts on i, the first site of the ordered pair. -/
theorem exchange (h : i ≠ j) (U : Mat d) (a : d) :
    ∑ b, star (w.put i (m.tangent (U * e a b))) * w.put j (m.tangent (U * e a b)) =
      swap m w i j * w.put i (m.transfer (U * e a a * star U)) := by
  unfold swap
  rw [Finset.sum_mul]
  exact sum_congr rfl fun b _ => (exchange_row m w h U a b).symm


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
