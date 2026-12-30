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

public import Papers.quantum_learning_and_measurement.UnitaryChannel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent channel normalization and conditional effects

The joint effects are constrained only by positivity and normalization
on all independent choices of channels. Freezing every other call at its
nominal unitary gives an ordinary normalized one-channel effect.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder ComplexConjugate Matrix.Norms.L2Operator

/-- Abbreviation for `Fin m → n × n`. -/
abbrev Slots (m : ℕ) (n : Type) := Fin m → n × n

variable {m p : ℕ} {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]

/-- Fields of `JointTester` for independent channel normalization and conditional effects:
`positive`, `normalized`. -/
structure JointTester (H : Ω → Mat (Slots m n)) : Prop where
  /-- `JointTester.positive` has type `∀ ω, (H ω).PosSemidef`. -/
  positive : ∀ ω, (H ω).PosSemidef
  /-- `JointTester.normalized` in independent channel normalization and conditional effects. -/
  normalized : ∀ C : Fin m → Mat (n × n), (∀ b, Channel (C b)) →
    ((∑ ω, H ω) * Phase.tensor C).trace = 1

/-- `outputLaw` is given by `rp (H ω) (copies m (choiOp (f θ)))`. -/
def outputLaw (H : Ω → Mat (Slots m n)) (f : (Fin p → ℝ) → Mat n) (θ : Fin p → ℝ)
    (ω : Ω) : ℝ := rp (H ω) (copies m (choiOp (f θ)))

/-- `productKet` is given by `fun s => ∏ j, choiKet U (s j)`. -/
def productKet (m : ℕ) (U : Mat n) : Slots m n → ℂ := fun s => ∏ j, choiKet U (s j)

omit [Fintype n] [DecidableEq n] in
lemma product_outer (m : ℕ) (U : Mat n) :
    copies m (choiOp U) = vecMulVec (productKet m U) (star (productKet m U)) := by
  ext s t
  simp [copies_apply, choiOp, vecMulVec, productKet, Finset.prod_mul_distrib]

variable {H : Ω → Mat (Slots m n)} {f : (Fin p → ℝ) → Mat n}
    {A : Option (Fin p) → Mat n}

theorem output_nonneg (ht : JointTester H) (θ : Fin p → ℝ) (ω : Ω) :
    0 ≤ outputLaw H f θ ω :=
  rp_nonneg (ht.positive ω) (copies_psd m (posSemidef_vecMulVec_self_star _))

theorem output_normalized (ht : JointTester H) (hf : Sensor f A) (θ : Fin p → ℝ) :
    ∑ ω, outputLaw H f θ ω = 1 := by
  have he : ((∑ ω, H ω) * copies m (choiOp (f θ))).trace = 1 :=
    ht.normalized _ (fun _ => unitary_channel _ (hf.unitary θ))
  rw [Matrix.sum_mul, Matrix.trace_sum] at he
  simpa only [outputLaw, rp, Complex.re_sum, Complex.one_re] using congrArg Complex.re he

theorem output_complex (ht : JointTester H) (θ : Fin p → ℝ) (ω : Ω) :
    star (productKet m (f θ)) ⬝ᵥ (H ω *ᵥ productKet m (f θ)) = (outputLaw H f θ ω : ℂ) := by
  rw [← trace_outer, ← product_outer]
  exact (trace_re_eq (ht.positive ω) (copies_psd m (posSemidef_vecMulVec_self_star _))).symm

/-- Insert a single free Choi vector, fixing the other slots at U. -/
def attachSlot (b : Fin m) (U : Mat n) : Matrix (Slots m n) (n × n) ℂ :=
  Matrix.of fun s a => if s b = a then ∏ j ∈ Finset.univ.erase b, choiKet U (s j) else 0

lemma attach_apply (b : Fin m) (U : Mat n) (x : n × n → ℂ) (s : Slots m n) :
    (attachSlot b U *ᵥ x) s =
      (∏ j ∈ Finset.univ.erase b, choiKet U (s j)) * x (s b) := by
  simp [attachSlot, mulVec, dotProduct, ite_mul]

lemma attach_nominal (b : Fin m) (U : Mat n) :
    attachSlot b U *ᵥ choiKet U = productKet m U := by
  funext s
  rw [attach_apply, productKet, mul_comm]
  exact Finset.mul_prod_erase _ (fun j => choiKet U (s j)) (Finset.mem_univ b)

lemma attach_tensor (b : Fin m) (U : Mat n) (C : Mat (n × n)) :
    attachSlot b U * C * (attachSlot b U)ᴴ =
      Phase.tensor (Function.update (fun _ => choiOp U) b C) := by
  ext s t
  rw [Phase.tensor, Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
    Function.update_self]
  have he : (∏ j ∈ Finset.univ.erase b, Function.update (fun _ => choiOp U) b C j (s j) (t j)) =
      ∏ j ∈ Finset.univ.erase b, choiOp U (s j) (t j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  simp only [Matrix.mul_apply, attachSlot, Matrix.of_apply, Matrix.conjTranspose_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, apply_ite star,
    star_zero, mul_ite, mul_zero, choiOp, vecMulVec_apply, Pi.star_apply, star_prod,
    Finset.prod_mul_distrib]
  ring

/-- The same density represents every pair of complex amplitudes in the
chosen slot. The joint tester need not factor in any causal order. -/
theorem conditional_density [Nonempty n] (ht : JointTester H) (b : Fin m) {U : Mat n}
    (hU : Uᴴ * U = 1) :
    ∃ ρ : Mat n, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (attachSlot b U)ᴴ * (∑ ω, H ω) * attachSlot b U = carry n ρᵀ := by
  apply single_slot_density
  · exact (Matrix.posSemidef_sum _ fun ω _ => ht.positive ω).conjTranspose_mul_mul_same _
  intro C hC
  let B := attachSlot b U
  let T := ∑ ω, H ω
  change (Bᴴ * T * B * C).trace = 1
  rw [Matrix.mul_assoc Bᴴ, Matrix.mul_assoc Bᴴ, trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc B C, attach_tensor]
  apply ht.normalized
  intro j
  by_cases he : j = b
  · simpa [he] using hC
  rw [Function.update_of_ne he]
  exact unitary_channel _ hU

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
