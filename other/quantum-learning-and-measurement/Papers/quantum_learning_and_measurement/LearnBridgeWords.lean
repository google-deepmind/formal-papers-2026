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

public import Papers.quantum_learning_and_measurement.LearnBridgeIndependent
public import Papers.quantum_learning_and_measurement.LearnBridgeSphere

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Counting the occurrences of a projected direction

The outcome set S comprises the tensor positions at which the
binary projection succeeded. Forgetting all except its cardinality
gives the binomial count.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {t : ℕ} {Q ρ : Mat D} {s : ℝ}

/-- `word` is given by `fun j => if j ∈ S then Q else 1-Q`. -/
def word (Q : Mat D) (S : Finset (Fin t)) : Fin t → Mat D :=
  fun j => if j ∈ S then Q else 1-Q

/-- `sector` is given by `batch (word Q S)`. -/
def sector (Q : Mat D) (S : Finset (Fin t)) := batch (word Q S)

theorem sector_proj (hq : IsStarProjection Q) (S : Finset (Fin t)) :
    IsStarProjection (sector Q S) := by
  have hh : ∀ j, IsStarProjection (word Q S j) := by
    intro j
    unfold word
    split
    · exact hq
    · exact hq.one_sub
  constructor
  · unfold IsIdempotentElem sector
    rw [← batch_mul]
    exact congrArg batch (funext fun j => (hh j).isIdempotentElem)
  · unfold IsSelfAdjoint sector
    rw [star_eq_conjTranspose, ← batch_star]
    exact congrArg batch (funext fun j => (hh j).isSelfAdjoint.isHermitian.eq)

theorem prod_by_membership {R : Type*} [CommMonoid R]
    (f g : Fin t → R) (S : Finset (Fin t)) :
    (∏ j, if j ∈ S then f j else g j) = (∏ j ∈ S, f j) * (∏ j ∈ Sᶜ, g j) := by
  rw [← prod_mul_prod_compl S]
  congr 1
  · exact prod_congr rfl (fun j hj => ite_eq_left hj)
  · exact prod_congr rfl (fun j hj => ite_eq_right (mem_compl.mp hj))

omit [Fintype D] in
theorem turn_decomp (Q : Mat D) (z : ℂ) : turn Q z = z • Q + (1-Q) := by
  rw [turn, sub_smul, one_smul]
  abel

omit [Fintype D] in
theorem copies_count (Q : Mat D) (z : ℝ) (t : ℕ) :
    copies t (turn Q z) =
      ∑ S : Finset (Fin t), (z ^ S.card) • sector Q S := by
  ext v w
  simp only [copies_apply, turn_decomp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply]
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro S _
  rw [sector, batch, of_apply, Complex.real_smul, Complex.ofReal_pow,
    prod_mul_distrib, prod_const]
  have h (j : Fin t) : word Q S j (v j) (w j) =
      if j ∈ S then Q (v j) (w j) else (1-Q) (v j) (w j) := by
    unfold word
    split <;> rfl
  simp_rw [h]
  rw [prod_by_membership, mul_assoc]

omit [Fintype D] in
theorem sector_sum (Q : Mat D) (t : ℕ) : ∑ S : Finset (Fin t), sector Q S = 1 := by
  simpa [turn] using (copies_count Q 1 t).symm

theorem sector_weight (hq : IsStarProjection Q) (hρ : Mixed ρ) (S : Finset (Fin t)) :
    mass (sector Q S) (copies t ρ) =
      (mass Q ρ)^S.card * (1-mass Q ρ)^(t-S.card) := by
  have he : Matrix.trace (Q * ρ) = (mass Q ρ : ℂ) :=
    (real_trace hq.isSelfAdjoint hρ.1.isSelfAdjoint).symm
  have he' : Matrix.trace ((1-Q)*ρ) = ((1-mass Q ρ : ℝ) : ℂ) := by
    rw [sub_mul, one_mul, trace_sub, hρ.2, he, Complex.ofReal_sub, Complex.ofReal_one]
  have hh : copies t ρ = batch (fun _ => ρ) := rfl
  rw [mass, hh, sector, ← batch_mul, batch_trace]
  simp only [word, ite_mul, apply_ite Matrix.trace, he, he']
  rw [prod_by_membership, prod_const, prod_const, card_compl, Fintype.card_fin,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
