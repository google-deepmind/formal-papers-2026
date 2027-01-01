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

public import Papers.quantum_learning_and_measurement.BlockBell

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The operation of appending a fresh entangled pair

One half goes to the stored register and one to the testing laboratory.
Existing registers can be arbitrarily entangled with each other. The map
is an isometry and preserves trace.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

namespace Last

variable {A B P R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]

/-- `amplitude` is given by `if z.1 = z.2 then ((Real.sqrt (Fintype.card B) : ℂ))⁻¹ else 0`. -/
def amplitude (B : Type*) [Fintype B] [DecidableEq B] (z : B × B) : ℂ :=
  if z.1 = z.2 then ((Real.sqrt (Fintype.card B) : ℂ))⁻¹ else 0

theorem amplitude_bell (z w : B × B) :
    amplitude B z * star (amplitude B w) = bell B z w := by
  obtain ⟨b, c⟩ := z
  obtain ⟨e, f⟩ := w
  rw [bell_entry]
  simp only [amplitude, apply_ite star, star_zero, Complex.star_def,
    map_inv₀, Complex.conj_ofReal]
  split_ifs
  · rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), invCard,
      Complex.ofReal_natCast]
  all_goals simp

/-- Regroup the two old registers and the two new ones. -/
def regroup (A R B : Type*) : ((A × B) × (R × B)) ≃ ((A × R) × (B × B)) where
  toFun i := ((i.1.1, i.2.1), (i.1.2, i.2.2))
  invFun j := ((j.1.1, j.2.1), (j.1.2, j.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- `addPair` is given by `Matrix.of fun i j => amplitude B ((regroup A R B i).2) * (1 : Mat (A ×
R)) ((regroup A R B i).1) j`. -/
def addPair (A R B : Type*) [Fintype B] [DecidableEq B] [DecidableEq A] [DecidableEq R] :
    Matrix ((A × B) × (R × B)) (A × R) ℂ :=
  Matrix.of fun i j => amplitude B ((regroup A R B i).2) *
    (1 : Mat (A × R)) ((regroup A R B i).1) j

theorem addPair_iso (A R B : Type*) [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R] [Nonempty B] :
    (addPair A R B)ᴴ * addPair A R B = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  let g := fun u : (A × R) × (B × B) =>
    bell B u.2 u.2 * ((1 : Mat (A × R)) a u.1 * (1 : Mat (A × R)) u.1 b)
  have hh : ∑ i, (addPair A R B)ᴴ a i * (addPair A R B) i b =
      ∑ i, g (regroup A R B i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [conjTranspose_apply, addPair, of_apply, of_apply, star_mul,
      ← Matrix.conjTranspose_apply (1 : Mat (A × R)), conjTranspose_one]
    simp only [g, ← amplitude_bell]
    ring
  rw [hh, Equiv.sum_comp, Fintype.sum_prod_type]
  have h : ∑ z, bell B z z = 1 := bell_trace B
  change ∑ x, ∑ z, bell B z z * ((1 : Mat (A × R)) a x * (1 : Mat (A × R)) x b) = _
  simp only [← Finset.sum_mul, h, one_mul, ← Matrix.mul_apply]

/-- `paired` is given by `addPair A R B * ρ * (addPair A R B)ᴴ`. -/
def paired (B : Type*) [Fintype B] [DecidableEq B] (ρ : Mat (A × R)) :
    Mat ((A × B) × (R × B)) := addPair A R B * ρ * (addPair A R B)ᴴ

theorem paired_entry (ρ : Mat (A × R)) (i j : (A × B) × (R × B)) :
    paired B ρ i j = ρ (i.1.1, i.2.1) (j.1.1, j.2.1) * bell B (i.1.2, i.2.2) (j.1.2, j.2.2) := by
  rw [paired, Matrix.mul_apply]
  have h (k : A × R) :
      (addPair A R B * ρ) i k = amplitude B (i.1.2, i.2.2) * ρ (i.1.1, i.2.1) k := by
    rw [Matrix.mul_apply]
    change ∑ j, amplitude B (i.1.2, i.2.2) * (1 : Mat (A × R)) (i.1.1, i.2.1) j *
      ρ j k = _
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
      mem_univ, ↓reduceIte]
  simp_rw [h]
  have h' (k : A × R) :
      (addPair A R B)ᴴ k j =
        star (amplitude B (j.1.2, j.2.2)) * (1 : Mat (A × R)) k (j.1.1, j.2.1) := by
    rw [conjTranspose_apply, addPair, of_apply, star_mul,
      ← Matrix.conjTranspose_apply (1 : Mat (A × R)), conjTranspose_one, mul_comm]
    rfl
  simp only [h', Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ↓reduceIte, ← amplitude_bell]
  ring

theorem paired_bell (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    paired B (bell A) = bell (A × B) := by
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩
  rw [paired_entry, bell_entry, bell_entry, bell_entry]
  simp only [Prod.mk.injEq, invCard_prod]
  split_ifs <;> simp_all

end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
