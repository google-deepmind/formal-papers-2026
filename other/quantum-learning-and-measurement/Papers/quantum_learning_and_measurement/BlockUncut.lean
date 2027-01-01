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

public import Papers.quantum_learning_and_measurement.BlockActive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Coherent information without a spectral cut

For large blocks, keep every coordinate and expand the full Gram sum.
Each distinct pair now appears as a single swap, with no spectral
projector. This yields the separate dimension-dependent bound.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Coherent

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype I]
  (m : Model D d) (w : Wires I D A) (ψ : State A)

theorem entries :
    (Matrix.trace (score m w ψ * score m w ψ)).re =
      ∑ a : d, ∑ b : d, ‖moment m w ψ (e a b)‖ ^ 2 := by
  have h : IsSelfAdjoint (score m w ψ) := (score_hermitian _ _ _).eq
  conv_lhs => arg 1; arg 1; lhs; rw [← h.star_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, star_eq_conjTranspose,
    conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum, score, of_apply,
    ← Complex.ofReal_pow, Complex.ofReal_re]

theorem row (a : d) :
    ∑ b : d, ‖moment m w ψ (e a b)‖ ^ 2 ≤ ∑ i, ∑ j, gram m w ψ 1 a i j := by
  simp only [moment_apply]
  apply (sum_le_sum fun b _ => ψ.jensen (∑ i, w.put i (m.tangent (e a b)))).trans
  simp only [star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, gram, one_mul]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

omit [Fintype I] in
theorem gram_swap (i j : I) : ∑ a : d, gram m w ψ 1 a i j = ψ.R (swap m w i j) := by
  simp only [swap, map_sum, gram, one_mul, ← map_star, m.star_tangent, star_e]
  exact sum_comm

theorem uncut :
    (Matrix.trace (score m w ψ * score m w ψ)).re ≤
      ∑ i, ∑ j, ψ.R (swap m w i j) := by
  rw [entries]
  apply (sum_le_sum fun a _ => row m w ψ a).trans
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => (gram_swap m w ψ i j).le

omit [Fintype I] in
theorem diagonal (i : I) :
    ψ.R (swap m w i i) ≤ 4 * (Fintype.card d : ℝ) := by
  rw [← gram_swap]
  have h := sum_le_sum (s := univ) fun a _ =>
    diagonal_cost m w ψ i 1 (by rw [star_one, one_mul]) a
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm (Fintype.card d : ℝ) 4, gram] using h

variable {m w ψ} {u : Finset I}

omit [Fintype I] in
theorem silent (h : Active.Silent m w ψ u) (i j : I) (hi : i ≠ j)
    (hu : i ∉ u ∨ j ∉ u) : ψ.R (swap m w i j) = 0 := by
  simp only [State.R_eq, swap, map_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  rcases hu with h₁ | h₂
  · rw [(w.disjoint hi _ _).eq, h.pair j i h₁ hi.symm, Complex.zero_re]
  · rw [h.pair i j h₂ hi, Complex.zero_re]

theorem uncut_live (h : Active.Silent m w ψ u) :
    (Matrix.trace (score m w ψ * score m w ψ)).re ≤
      ∑ i ∈ u, ∑ j ∈ u, ψ.R (swap m w i j) := by
  rw [← h.score_eq]
  have hh := uncut m (Active.restrictWires u w) ψ
  rw [show (∑ i : u, ∑ j : u, ψ.R (swap m (Active.restrictWires u w) i j)) =
      ∑ i ∈ u, ∑ j ∈ u, ψ.R (swap m w i j) from by
    change (∑ i : u, ∑ j : u, ψ.R (swap m w i j)) = _
    simp only [univ_eq_attach]
    rw [← sum_attach u (fun i => ∑ j ∈ u, ψ.R (swap m w i j))]
    exact sum_congr rfl fun i _ => sum_attach u (fun j => ψ.R (swap m w i j))] at hh
  exact hh

end Coherent


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
