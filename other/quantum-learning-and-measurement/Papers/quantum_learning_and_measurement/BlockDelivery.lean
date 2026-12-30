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

public import Papers.quantum_learning_and_measurement.BlockPositive

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A coherent delivery uses a positive map on every joint input

In tensor coordinates, summing over the matched prefix index is implemented
by a single rectangular matrix. The updated diagram is exactly the product
over the remaining labels tensored with the new laboratory memory.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Registers

variable {T M N I D B P R : Type*} [Fintype T] [Fintype M] [DecidableEq M]

/-- `collect` is given by `Matrix.of fun a b => ∑ p, if g a p = b then 1 else 0`. -/
def collect (g : N → T → M) : Matrix N M ℂ :=
  Matrix.of fun a b => ∑ p, if g a p = b then 1 else 0

theorem left_entry (g : N → T → M) (X : Mat M) (a : N) (b : M) :
    (collect g * X) a b = ∑ p, X (g a p) b := by
  rw [Matrix.mul_apply]
  simp only [collect, of_apply, Finset.sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem collect_entry (g : N → T → M) (X : Mat M) (a b : N) :
    (collect g * X * (collect g)ᴴ) a b = ∑ p, ∑ q, X (g a p) (g b q) := by
  rw [Matrix.mul_apply]
  simp only [left_entry, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [conjTranspose_apply, collect, of_apply, star_sum, Finset.mul_sum]
  rw [sum_comm]
  simp [mul_ite]

variable [DecidableEq I]

theorem tensor_remove {i : I} {s : Finset I} (hi : i ∈ s) (x : I → Mat D)
    (a b : I → D) (c d : D) :
    tensor s x (Function.update a i c) (Function.update b i d) =
      tensor (s.erase i) x a b * x i c d := by
  rw [tensor_apply, tensor_apply, ← prod_erase_mul _ _ hi,
    Function.update_self, Function.update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1, Function.update_of_ne (mem_erase.mp hj).1]

variable [Fintype I] [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R]

/-- Abbreviation for `I → B × P`. -/
abbrev Joint (I B P : Type*) := I → B × P

/-- `matchPrefix` is given by `(Function.update r.1 i (r.2.1, p), p, r.2.2)`. -/
def matchPrefix (B P R : Type*) (i : I) (r : Joint I B P × B × R) (p : P) :
    Joint I B P × P × R := (Function.update r.1 i (r.2.1, p), p, r.2.2)

theorem link_entry {i : I} {s : Finset I} (hi : i ∈ s) (x : I → Mat (B × P))
    (ρ : Mat (P × R)) (a b : Joint I B P × B × R) :
    let K := collect (matchPrefix B P R i)
    (K * (tensor s x ⊗ₖ ρ) * Kᴴ) a b =
      tensor (s.erase i) x a.1 b.1 *
        ∑ p, ∑ q, x i (a.2.1, p) (b.2.1, q) * ρ (p, a.2.2) (q, b.2.2) := by
  intro K
  rw [show K = _ from rfl, collect_entry]
  simp only [kroneckerMap_apply, matchPrefix, tensor_remove hi, Finset.mul_sum, mul_assoc]

/-- `link` has type `Mat (Joint I B P × P × R) →ₚ[ℂ] Mat (Joint I B P × B × R)` in A coherent
delivery uses a positive map on every joint input. -/
def link (B P R : Type*) [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
    [Fintype R] [DecidableEq R] (i : I) :
    Mat (Joint I B P × P × R) →ₚ[ℂ] Mat (Joint I B P × B × R) :=
  scaleSandwich (Fintype.card B : ℂ)⁻¹
    (by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.nonneg_iff]; simp [inv_nonneg])
    (collect (matchPrefix B P R i))

theorem link_tensor {i : I} {s : Finset I} (hi : i ∈ s) (x : I → Mat (B × P))
    (ρ : Mat (P × R)) :
    link B P R i (tensor s x ⊗ₖ ρ) =
      tensor (s.erase i) x ⊗ₖ Last.channel (x i) ρ := by
  let K := collect (matchPrefix B P R i)
  change (Fintype.card B : ℂ)⁻¹ • (K * _ * Kᴴ) = _
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, link_entry hi, kroneckerMap_apply, Last.channel, of_apply]
  exact mul_left_comm _ _ _

omit [DecidableEq B] [DecidableEq P] [DecidableEq R] [Fintype R] in
theorem Carries.deliver [Finite R] {i : I} {s : Finset I} {ρ : (I → Mat (B × P)) → Mat (P × R)}
    (h : Carries s ρ) (hi : i ∈ s) :
    Carries (s.erase i) (fun x => Last.channel (x i) (ρ x)) := by
  classical
  let _ := Fintype.ofFinite R
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨(link B P R i).comp Φ, fun x => ?_⟩
  change link B P R i (Φ (tensor univ x)) = _
  rw [hΦ, link_tensor hi]

end Registers


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
