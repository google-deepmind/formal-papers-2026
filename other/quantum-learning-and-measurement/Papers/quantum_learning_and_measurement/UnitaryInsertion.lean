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

public import Papers.quantum_learning_and_measurement.UnitaryTester
public import Papers.quantum_learning_and_measurement.UnitaryAverage

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One averaged input for all signal coordinates

The insertion matrix includes the nominal unitary as column zero.
Compressing each conditioned tester to those columns gives an exact
single-input Gram matrix. Averaging the inputs then dominates the Gram
matrix of the averaged insertions in the joint tester.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix QuantumLearning.CombFactor
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {m p : ℕ} {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω]

lemma sandwich_entry {α β γ : Type} [Fintype α] (X : Matrix α β ℂ)
    (T : Mat α) (Y : Matrix α γ ℂ) (i : β) (j : γ) :
    (Xᴴ * T * Y) i j = star (fun a => X a i) ⬝ᵥ (T *ᵥ fun a => Y a j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  rfl

/-- `ketColumns` is given by `Matrix.of fun a i => choiKet (A i) a`. -/
def ketColumns (A : Option (Fin p) → Mat n) : Matrix (n × n) (Option (Fin p)) ℂ :=
  Matrix.of fun a i => choiKet (A i) a

/-- `insertColumns` is given by `attachSlot b (A none) * ketColumns A`. -/
def insertColumns (A : Option (Fin p) → Mat n) (b : Fin m) :
    Matrix (Slots m n) (Option (Fin p)) ℂ := attachSlot b (A none) * ketColumns A

/-- `meanColumns` in one averaged input for all signal coordinates. -/
def meanColumns (m : ℕ) (A : Option (Fin p) → Mat n) :
    Matrix (Slots m n) (Option (Fin p)) ℂ := matrixMean (m := m) (insertColumns A)

variable {H : Ω → Mat (Slots m n)} {A : Option (Fin p) → Mat n}

lemma insert_entry (A : Option (Fin p) → Mat n) (b : Fin m) (s : Slots m n)
    (i : Option (Fin p)) :
    insertColumns A b s i =
      (∏ j ∈ Finset.univ.erase b, choiKet (A none) (s j)) * choiKet (A i) (s b) :=
  attach_apply b (A none) (choiKet (A i)) s

lemma mean_nominal (hm : 0 < m) (A : Option (Fin p) → Mat n) :
    (fun s => meanColumns m A s none) = productKet m (A none) := by
  have he (b : Fin m) (s : Slots m n) :
      insertColumns A b s none = productKet m (A none) s :=
    congrFun (attach_nominal b (A none)) s
  funext s
  simp only [meanColumns, matrixMean, Matrix.smul_apply, Matrix.sum_apply, he,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]

theorem slot_gram [Nonempty n] (ht : JointTester H) (hu : (A none)ᴴ * A none = 1)
    (b : Fin m) :
    ∃ ρ : Mat n, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (insertColumns A b)ᴴ * (∑ ω, H ω) * insertColumns A b = Q A ρ := by
  obtain ⟨ρ, hρ, htr, he⟩ := conditional_density ht b hu
  refine ⟨ρ, hρ, htr, ?_⟩
  let B := attachSlot b (A none)
  let J := ketColumns A
  calc
    _ = Jᴴ * (Bᴴ * (∑ ω, H ω) * B) * J := by
      simp only [insertColumns, B, J, conjTranspose_mul, Matrix.mul_assoc]
    _ = Q A ρ := by
      rw [he]
      ext i j
      rw [sandwich_entry]
      exact density_pairing ρ (A i) (A j)

/-- A single density matrix serves the nominal vector and every parameter,
without restricting the product-normalized tester to an order. -/
theorem input_density [Nonempty n] (hm : 0 < m) (ht : JointTester H)
    (hu : (A none)ᴴ * A none = 1) :
    ∃ ρ : Mat n, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (Q A ρ - (meanColumns m A)ᴴ * (∑ ω, H ω) * meanColumns m A).PosSemidef := by
  choose ρ hρ htr he using slot_gram ht hu
  refine ⟨matrixMean ρ, matrixMean_positive hm ρ hρ, matrixMean_trace hm ρ htr, ?_⟩
  rw [Q_matrixMean]
  simp_rw [← he]
  exact mean_gram_bound hm (Matrix.posSemidef_sum _ fun ω _ => ht.positive ω) _

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
