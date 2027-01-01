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
# Hermitian coordinates

Parseval holds for every Hilbert–Schmidt orthonormal system of d² Hermitian
matrices. We also construct such a system with no chosen order on the indices.
The coefficient c = (1+i)/2 mixes each matrix unit with its transpose.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D κ : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [Fintype κ] [DecidableEq κ]

/-- Fields of `Coordinates` for hermitian coordinates: `H`, `self`, `orth`, `size`. -/
structure Coordinates (d κ : Type*) [Fintype d] [DecidableEq d] [Fintype κ] [DecidableEq κ] where
  /-- `Coordinates.H` has type `κ → Mat d`. -/
  H : κ → Mat d
  /-- `Coordinates.self` has type `∀ k, IsSelfAdjoint (H k)`. -/
  self : ∀ k, IsSelfAdjoint (H k)
  /-- `Coordinates.orth` has type `∀ a b, Matrix.trace (H a * H b) = if a = b then 1 else 0`. -/
  orth : ∀ a b, Matrix.trace (H a * H b) = if a = b then 1 else 0
  /-- `Coordinates.size` has type `Fintype.card κ = Fintype.card d ^ 2`. -/
  size : Fintype.card κ = Fintype.card d ^ 2

omit [DecidableEq d] in
theorem trace_real {B C : Mat d} (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C) :
    ((Matrix.trace (B * C)).re : ℂ) = Matrix.trace (B * C) := by
  rw [← Complex.conj_eq_iff_re, ← Complex.star_def, ← trace_conjTranspose,
    ← star_eq_conjTranspose, star_mul, hB.star_eq, hC.star_eq, trace_mul_comm]

namespace Coordinates

variable (q : Coordinates d κ)

theorem recover (z : κ → ℂ) (a : κ) :
    Matrix.trace (q.H a * ∑ b, z b • q.H b) = z a := by
  simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, q.orth, smul_eq_mul,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]

theorem independent : LinearIndependent ℂ q.H := by
  rw [Fintype.linearIndependent_iff]
  intro z hz a
  rw [← q.recover z a, hz, mul_zero, trace_zero]

theorem resolution (Y : Mat d) :
    ∑ a, Matrix.trace (q.H a * Y) • q.H a = Y := by
  have hs : Fintype.card κ = Module.finrank ℂ (Mat d) := by
    rw [q.size, Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  have h := q.independent.span_eq_top_of_card_eq_finrank' hs
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (show Y ∈ Submodule.span ℂ (Set.range q.H) by rw [h]; exact Submodule.mem_top)
  simp only [q.recover]

theorem parseval {Y : Mat d} (hY : IsSelfAdjoint Y) :
    ∑ a, (Matrix.trace (q.H a * Y)).re ^ 2 = (Matrix.trace (Y * Y)).re := by
  have h : ∑ a, (Matrix.trace (q.H a * Y)) ^ 2 = Matrix.trace (Y * Y) := by
    conv_rhs => arg 1; lhs; rw [← q.resolution Y]
    simp only [Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, sq]
  rw [← h, Complex.re_sum]
  refine sum_congr rfl fun a _ => ?_
  have hc := trace_real (q.self a) hY
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re
    ((Complex.ofReal_pow _ _).trans (congrArg (fun z : ℂ => z ^ 2) hc)))

/-- `c` is given by `(1 + Complex.I) / 2`. -/
def c : ℂ := (1 + Complex.I) / 2

/-- `unit` is given by `c • e a.1 a.2 + star c • e a.2 a.1`. -/
def unit (a : d × d) : Mat d := c • e a.1 a.2 + star c • e a.2 a.1

omit [Fintype d] in
theorem unit_self (a : d × d) : IsSelfAdjoint (unit a) := by
  unfold IsSelfAdjoint unit
  rw [star_add, star_smul, star_smul, star_star, star_e, star_e, add_comm]

private theorem c_cancel : c * c + star c * star c = 0 := by
  simp only [c, Complex.star_def, map_div₀, map_add, map_one, map_ofNat, Complex.conj_I]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

private theorem c_one : c * star c + star c * c = 1 := by
  simp only [c, Complex.star_def, map_div₀, map_add, map_one, map_ofNat, Complex.conj_I]
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq

theorem unit_orth (a b : d × d) :
    Matrix.trace (unit a * unit b) = if a = b then 1 else 0 := by
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  simp only [unit, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, e, trace_add, trace_smul,
    trace_single_mul, single_apply, smul_eq_mul, Prod.mk.injEq]
  simp only [show k = j ∧ l = i ↔ l = i ∧ k = j from and_comm,
    show k = i ∧ l = j ↔ i = k ∧ j = l by grind,
    show l = j ∧ k = i ↔ i = k ∧ j = l by grind]
  split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add] <;>
    first | exact c_one | exact c_cancel | linear_combination c_cancel + c_one

/-- `canonical` in hermitian coordinates. -/
def canonical (d : Type*) [Fintype d] [DecidableEq d] : Coordinates d (d × d) where
  H := unit
  self := unit_self
  orth := unit_orth
  size := by rw [Fintype.card_prod, sq]

end Coordinates

/-- Hilbert–Schmidt trace scaling of an actual two-sign embedding, including
strict isometries into odd-dimensional last outputs. -/
theorem Split.paired_trace (J : Matrix D (Bool × d) ℂ) (hJ : Jᴴ * J = 1)
    (Z : Mat Bool) (hz : IsSelfAdjoint Z) (hzz : Z * Z = 1) (B C : Mat d) :
    let s := Split.ofIsometry J hJ Z hz hzz
    Matrix.trace (s.signed B * s.signed C) = 2 * Matrix.trace (B * C) := by
  intro s
  rw [s.pair]
  change Matrix.trace (J * ((1 : Mat Bool) ⊗ₖ (B * C)) * Jᴴ) = _
  rw [trace_mul_cycle, hJ, Matrix.one_mul, trace_kronecker, trace_one]
  norm_num


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
