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

public import Papers.quantum_learning_and_measurement.LearnBridgeDiagonalBranch

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact displacement formula including the common time-ordering phase
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

variable {G B C : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Receiver

variable (R : Receiver ι H G)
variable {P Q : Spectrum ι M} {p : ℕ} {d : ℝ}
  {f g : List (Stamp ι) → ℂ} {l r : List (Stamp ι)}

open QuantumLearning.Stationary.Dual
variable {x y : H} {u v : Path ι} {α : Type} [Fintype α]
variable (P : Spectrum ι M) (u v : Path ι)

theorem piece_eval (a b : Bool) :
    (∫ z, R.piece P u v a b z ∂law) =
      ∑ i, ∑ j, ((R.strength i * R.strength j : ℝ) : ℂ) *
        insertPair P (a,i) (b,j) (u.monomial v) [] := by
  have hi (i j : ι) (_ : j ∈ univ) : Integrable (fun z =>
      ((R.strength i * R.strength j : ℝ) : ℂ) *
      integrand P (a,i) (b,j) (u.monomial v) [] z) law :=
    ((u.monomial_test v).integrable P _ _ _).const_mul _
  unfold piece
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ (hi i)]
  exact sum_congr rfl fun i _ => by rw [integral_finsetSum _ (hi i)]; simp only [integral_const_mul,
      insertPair]

theorem exponent_pieces : R.exponent P u v =
    ∑ a, ∑ b, ∫ z, R.piece P u v a b z ∂law := by
  simp only [exponent,advance,charge,Fintype.sum_prod_type,R.piece_eval]
  exact sum_congr rfl fun a _ => sum_comm

theorem exponent_formula : R.exponent P u v =
    -conj (u.phase P R.strength) - v.phase P R.strength +
      inner ℂ (u.shift P R.strength) (v.shift P R.strength) := by
  rw [R.exponent_pieces,← u.corner_split]
  simp only [Fintype.sum_bool,R.left_left,R.left_right,R.right_left,R.right_right,
    integral_neg,integral_conj,Path.phase,Path.corner]
  ring

theorem exponent_diag : R.exponent P u u = 0 := by
  rw [R.exponent_formula,Path.phase,← u.corner_split]
  ring


end Receiver
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
