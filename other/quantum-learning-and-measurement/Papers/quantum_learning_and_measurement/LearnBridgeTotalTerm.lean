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

public import Papers.quantum_learning_and_measurement.LearnBridgeLastPartition

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Hermitian transfer and opposite phases at the last insertion
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- `Bath.full` in hermitian transfer and opposite phases at the last insertion. -/
def Bath.full (S : Bath H 1) : Setting H H where
  system := S
  accept := ContinuousLinearMap.id ℂ H
  small := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)

theorem Bath.evolve_snoc (M : Bath E a) (K : Letters q) (j : Fin 3) (x : Times q) (t : ℝ) :
    M.evolve (snoc K j) (snoc x t) = M.field j t (M.evolve K x) := by
  rw [evolve,insertions,List.ofFn_succ',List.concat_eq_append,List.foldl_append]
  simp only [snoc,Fin.snoc_castSucc,Fin.snoc_last,List.foldl_cons,List.foldl_nil]
  rfl

theorem Bath.moment_shift (M : Bath E a) (K : Letters q) (J : Letters p) (j : Fin 3)
    (x : Times q) (y : Times p) (t : ℝ) :
    M.moment (snoc K j) J (snoc x t,y) = M.moment K (snoc J j) (x,snoc y t) := by
  simp only [moment,evolve_snoc,hermitian]

theorem Bath.full_weight (S : Bath H 1) (K : Letters q) (J : Letters p) (x : Times q × Times p) :
    S.full.weight.eval K J x =
      Complex.I^q * (-Complex.I)^p * S.moment K J x := by
  rw [Setting.weight_value, Setting.output,Setting.output,inner_smul_left,inner_smul_right]
  simp only [map_pow,map_neg,Complex.conj_I,neg_neg,← mul_assoc]
  rfl

namespace LastTime

/-- `density` is given by `M.moment K J z * S.full.weight.eval K J z`. -/
def density (S : Bath H 1) (M : Bath E a) (K : Letters q) (J : Letters p)
    (z : Times q × Times p) := M.moment K J z * S.full.weight.eval K J z

theorem density_shift (S : Bath H 1) (M : Bath E a) (K : Letters q) (J : Letters p) (j : Fin 3)
    (x : Times q) (y : Times p) (t : ℝ) :
    density S M (snoc K j) J (snoc x t,y) = -density S M K (snoc J j) (x,snoc y t) := by
  rw [density,density,Bath.full_weight,Bath.full_weight,M.moment_shift,S.moment_shift,
    pow_succ,pow_succ]
  ring


end LastTime
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
