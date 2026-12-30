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

public import Papers.quantum_learning_and_measurement.BlockExpected

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The ignored-device extension of a terminal readout

Unconsumed inputs enter as the product of their normalized traces. This
changes nothing on deterministic devices and preserves positivity on every
joint Choi matrix. A zero-last-trace insertion vanishes at any such slot.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Registers

variable {I D M : Type*} [Fintype D] [Fintype M]

/-- `ignored` is given by `∏ i ∈ s, Matrix.trace (x i) / (Fintype.card D : ℂ)`. -/
def ignored (s : Finset I) (x : I → Mat D) : ℂ :=
  ∏ i ∈ s, Matrix.trace (x i) / (Fintype.card D : ℂ)

variable [Fintype I] [DecidableEq I] [Nonempty D]

theorem tensor_trace (s : Finset I) (x : I → Mat D) :
    Matrix.trace (tensor s x) = (Fintype.card (I → D) : ℂ) * ignored s x := by
  let f : I → D → ℂ := fun i j => if i ∈ s then x i j j else 1
  have h₁ (a : I → D) : tensor s x a a = ∏ i, f i (a i) := by
    simp only [f, tensor_apply, prod_ite_mem, univ_inter]
  have h₂ (i : I) : ∑ j, f i j = (Fintype.card D : ℂ) *
      (if i ∈ s then Matrix.trace (x i) / (Fintype.card D : ℂ) else 1) := by
    have hd : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases hi : i ∈ s
    · simp only [f, hi, ↓reduceIte, mul_div_cancel₀ _ hd]
      rfl
    · simp [f, hi]
  simp only [Matrix.trace, diag_apply, h₁, ← Fintype.prod_sum f, h₂, prod_mul_distrib,
    prod_const, prod_ite_mem, univ_inter, card_univ, Fintype.card_fun, Nat.cast_pow, ignored]

variable [DecidableEq D] [DecidableEq M]

omit [DecidableEq D] [DecidableEq I] [DecidableEq M] in
theorem Carries.finishEarly {s : Finset I} {ρ : (I → Mat D) → Mat M}
    (h : Carries s ρ) {E : Mat M} (he : 0 ≤ E) :
    ∃ f : Mat (I → D) →ₚ[ℂ] ℂ,
      ∀ x, f (tensor univ x) = ignored s x * Matrix.trace (E * ρ x) := by
  classical
  obtain ⟨Φ, hΦ⟩ := h
  let n := Fintype.card (I → D)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : 0 ≤ (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.nonneg_iff]
    simp [inv_nonneg]
  have hE : 0 ≤ (n : ℂ)⁻¹ • ((1 : Mat (I → D)) ⊗ₖ E) :=
    ((Matrix.PosSemidef.one.kronecker (Matrix.nonneg_iff_posSemidef.mp he)).smul hc).nonneg
  refine ⟨(outcome hE).comp Φ, fun x => ?_⟩
  change Matrix.trace ((n : ℂ)⁻¹ • ((1 : Mat (I → D)) ⊗ₖ E) * Φ (tensor univ x)) = _
  rw [hΦ, smul_mul_assoc, ← mul_kronecker_mul, one_mul, trace_smul, smul_eq_mul,
    trace_kronecker, tensor_trace, mul_assoc, inv_mul_cancel_left₀ hn]

end Registers

namespace Last

open Registers

variable {B P R I : Type*} [Fintype B] [Fintype P] [Fintype R]

theorem traceOut_trace (M : Mat (B × P)) :
    Matrix.trace (traceOut M) = Matrix.trace M := by
  simp only [Matrix.trace, diag_apply, traceOut, of_apply, Fintype.sum_prod_type]
  rw [sum_comm]

theorem zero_channel_trace {X : Mat (B × P)} (hx : traceOut X = 0) (ρ : Mat (P × R)) :
    Matrix.trace (channel X ρ) = 0 := by
  have htrace (p q : P) : ∑ b, X (b, p) (b, q) = 0 := by
    change traceOut X p q = _
    rw [hx, Matrix.zero_apply]
  simp only [Matrix.trace, diag_apply, Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  simp only [channel, of_apply, ← Finset.mul_sum]
  rw [sum_comm]
  conv_lhs => rhs; arg 2; ext p; rw [sum_comm]
  simp only [← Finset.sum_mul, htrace, zero_mul, sum_const_zero, mul_zero]

theorem ignored_zero {s : Finset I} {x : Input I B P} {i : I} (hi : i ∈ s)
    (hx : traceOut (x i) = 0) : ignored s x = 0 := by
  apply prod_eq_zero hi
  rw [← traceOut_trace, hx, trace_zero, zero_div]

variable [DecidableEq P] [Nonempty B] [Nonempty P]

theorem ignored_one {s : Finset I} {x : Input I B P}
    (hx : ∀ i ∈ s, Device (x i)) : ignored s x = 1 := by
  apply prod_eq_one
  intro i hi
  have h : (Fintype.card (B × P) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_eq_one_iff_eq h).mpr
  rw [← traceOut_trace, (hx i hi).2, trace_smul, trace_one, smul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
