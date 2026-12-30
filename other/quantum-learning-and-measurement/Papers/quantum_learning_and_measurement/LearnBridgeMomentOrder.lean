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

public import Papers.quantum_learning_and_measurement.LearnBridgeMicroscopic
public import Papers.quantum_learning_and_measurement.LearnBridgeTwoSimplexes

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A pair of time-ordered lists as one matrix coefficient
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n : ℕ} {T a δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `matrixOrder` is given by `Fin.append K (fun i => J i.rev)`. -/
def matrixOrder (K : Letters q) (J : Letters p) : Letters (q+p) :=
  Fin.append K (fun i => J i.rev)

namespace Bath

variable (M : Bath E a) (K : Letters q) (J : Letters p)

theorem split_insertions (x : Times (q + p)) :
    M.insertions (matrixOrder K J) x =
      M.insertions K (splitTimes q p x).1 ++ (M.insertions J (splitTimes q p x).2).reverse := by
  unfold insertions
  rw [← reverse_ofFn, ← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := q) (n := p)).surjective i
  cases i with
  | inl i =>
    simp only [finSumFinEquiv_apply_left, matrixOrder, Fin.append_left, split_left]
  | inr i =>
    simp only [finSumFinEquiv_apply_right, matrixOrder, Fin.append_right, split_right,
      Fin.rev_rev]

theorem moment_amp (x : Times (q + p)) :
    M.moment K J (splitTimes q p x) =
      amp (M.couplings (matrixOrder K J)) M.e M.e x := by
  rw [amp, M.ofFn_act, M.split_insertions, List.foldr_append, List.foldr_reverse, M.transfer]
  rfl

theorem moment_norm (ha : 0 ≤ a) (x : Times q × Times p) :
    ‖M.moment K J x‖ ≤ a^(q+p) := by
  obtain ⟨t,rfl⟩ := (splitTimes q p).surjective x
  rw [M.moment_amp]
  exact amp_size ha (M.couplings_limited _) M.unit.le M.unit.le _

theorem moment_measurable (ha : 0 < a) : Measurable (M.moment K J) := by
  have he : M.moment K J =
      amp (M.couplings (matrixOrder K J)) M.e M.e ∘ (splitTimes q p).symm := by
    funext x
    simpa using M.moment_amp K J ((splitTimes q p).symm x)
  rw [he]
  exact (amp_measurable ha (M.couplings_limited _) (M.couplings_strong _) _ _).comp
    (splitTimes q p).symm.measurable

end Bath


end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
