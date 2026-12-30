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

public import Papers.quantum_learning_and_measurement.LearnBridgeReadoutSetup
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positivity of the coherent-vector kernel on every finite family
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
open InnerProductSpace

namespace Readout

variable {G : ℝ} {P Q : Spectrum ι M}
  {α : Type} [Fintype α]

open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (v : α → H) (w : α → ℂ)

/-- `gramPower` is given by `Matrix.of fun i j => (inner ℂ (v i) (v j)) ^ n`. -/
def gramPower (n : ℕ) : Matrix α α ℂ :=
  Matrix.of fun i j => (inner ℂ (v i) (v j)) ^ n

omit [Fintype α] in
theorem gramPower_pos (n : ℕ) : (gramPower v n).PosSemidef := by
  induction n with
  | zero =>
    have h : gramPower v 0 = Matrix.gram ℂ (fun _ => (1:ℂ)) := by
      ext i j
      simp [gramPower,Matrix.gram_apply]
    rw [h]
    exact Matrix.posSemidef_gram _ _
  | succ n ih =>
    have h : gramPower v (n+1) = (gramPower v n).hadamard (Matrix.gram ℂ v) := by
      ext i j
      simp [gramPower,Matrix.gram_apply,pow_succ]
    rw [h]
    exact ih.hadamard (Matrix.posSemidef_gram _ _)

theorem power_pos (n : ℕ) : 0 ≤ ∑ i, ∑ j, conj (w i) * w j *
    (inner ℂ (v i) (v j)) ^ n := by
  refine ((gramPower_pos v n).dotProduct_mulVec_nonneg w).trans_eq ?_
  simp only [dotProduct,Matrix.mulVec_apply,gramPower,Matrix.row,mul_sum,Matrix.of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change conj (w i) * _ = _
  ring

theorem exp_pos : 0 ≤ ∑ i, ∑ j, conj (w i) * w j *
    Complex.exp (inner ℂ (v i) (v j)) := by
  let f (i j : α) (n : ℕ) := conj (w i) * w j *
    ((inner ℂ (v i) (v j))^n / (n.factorial : ℂ))
  let a (i j : α) := conj (w i) * w j * Complex.exp (inner ℂ (v i) (v j))
  have hh (i j : α) : HasSum (f i j) (a i j) := by
    dsimp only [a]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (inner ℂ (v i) (v j))).mul_left (conj (w i)*w j)
  have he (i : α) : HasSum (fun n => ∑ j, f i j n) (∑ j, a i j) :=
    hasSum_sum (s := univ) (f := f i) (a := a i) (fun j _ => hh i j)
  refine HasSum.nonneg ?_ (hasSum_sum (s := univ)
    (f := fun i n => ∑ j, f i j n) (a := fun i => ∑ j, a i j) (fun i _ => he i))
  intro n
  simp only [f,← mul_div_assoc,← sum_div]
  exact div_nonneg (power_pos v w n) (Nat.cast_nonneg _)


end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
