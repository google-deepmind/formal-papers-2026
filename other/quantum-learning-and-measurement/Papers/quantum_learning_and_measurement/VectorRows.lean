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

public import Papers.quantum_learning_and_measurement.VectorLabels

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fisher information of the complete readout record
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {α : Type} [Fintype α] [DecidableEq α]

/-- Matrix row for an individual, recorded readout outcome. -/
def readRow (y : Option α) : Matrix Unit (Option α) ℝ :=
  Matrix.of fun _ t => readBasis α y t

theorem rows_complete (α : Type) [Fintype α] [DecidableEq α] :
    (∑ y : Option α, (readRow y)ᵀ * readRow y) = 1 := by
  refine Eq.trans ?_ (read_orthogonal α)
  ext a b
  rw [Matrix.sum_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Matrix.mul_apply,readRow]

theorem row_action (y : Option α) (x : Option α → ℝ) :
    readRow y *ᵥ x = fun _ => (readBasis α *ᵥ x) y := by
  rfl

theorem row_info {a : ℝ} (ha : 0 < a) (h : 0 < Fintype.card α)
    (x z : Option α → ℝ) :
    (∑ y, (2 * (a * (readBasis α *ᵥ basis none) y) * (a * (readBasis α *ᵥ x) y)) *
       (2 * (a * (readBasis α *ᵥ basis none) y) * (a * (readBasis α *ᵥ z) y)) /
       (a * (readBasis α *ᵥ basis none) y)^2) = 4 * a^2 * (x ⬝ᵥ z) := by
  rw [← read_inner x z,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hn := read_nonzero h y
  field_simp
  ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] [AddGroup ι]
variable {S : Finset ι} {s r i : ι} {j : ℕ}

variable {H : Type} [Fintype H] {l : H → ι} {u : H → ℝ}

theorem record_information (hs : 0 < S.card) (hu : Balanced l u) (j : ℕ) (i t : ι) :
    ∑ h, 4 * u h ^ 2 * (tangent S j (l h) i ⬝ᵥ tangent S j (l h) t) =
      if i = t then 4 * f (Fintype.card ι) S.card j / Fintype.card ι else 0 := by
  simp_rw [mul_assoc,← Finset.mul_sum]
  rw [hu.mean (fun s => tangent S j s i ⬝ᵥ tangent S j s t)]
  have h := tangent_sum hs j i t
  simp_rw [read_inner] at h
  rw [h]
  split <;> ring

end Phase.VectorMemory


end

end Papers.quantum_learning_and_measurement
