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

public import Papers.quantum_learning_and_measurement.LearnBridgeTransferSigns

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Independent signed shifts defeat every scalar product test
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace QuantumLearning.ProductTest.Sharp

variable {n : ℕ} {I : Type*} [DecidableEq I] [Fintype I] [AddGroup I]

/-- `chain` is given by `fun _ => shift`. -/
def chain (I : Type*) [Fintype I] [AddGroup I] (n : ℕ) :
    Chain (fun _ : Fin n => X I) (fun _ => V I) :=
  fun _ => shift

/-- `probes` is given by `fun _ : Fin n => flat (X I)`. -/
def probes (I : Type*) [Fintype I] [DecidableEq I] [AddGroup I] (n : ℕ) :=
  fun _ : Fin n => flat (X I)

/-- `score` is given by `(cube (probes I n)).avg (fun x => coefficient (chain I n) v w x * test g
x)`. -/
def score (v w : V I) (g : Fin n → X I → ℝ) :=
  (cube (probes I n)).avg (fun x => coefficient (chain I n) v w x * test g x)

theorem score_succ (v w : V I) (g : Fin (n + 1) → X I → ℝ) :
    score v w g = score (output v (g 0)) w (fun i : Fin n => g i.succ) := by
  rw [score, score, cube_cons, Law.comm]
  apply Law.avg_congr
  intro y
  change (flat (X I)).avg _ = ⟪output v (g 0),run (chain I n) w y⟫ * _
  rw [output_inner, ← Law.right]
  apply Law.avg_congr
  intro x
  rw [coefficient, run_cons, test, Fin.prod_univ_succ]
  rw [show rest (chain I (n+1)) = chain I n from rfl]
  simp only [Fin.cons_zero, Fin.cons_succ, test, chain]
  ring

theorem score_bound (v w : V I) {g : Fin n → X I → ℝ} (hg : ∀ i x, |g i x| ≤ 1) :
    |score v w g| ≤ level I ^ n * ‖v‖ * ‖w‖ := by
  induction n generalizing v with
  | zero =>
    simp only [score, coefficient, run, test, Fin.prod_univ_zero, mul_one, Law.const,
      pow_zero, one_mul]
    exact abs_real_inner_le_norm _ _
  | succ n ih =>
    rw [score_succ]
    have h : 0 ≤ level I := level_pos.le
    refine (ih _ (fun i => hg i.succ)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left (output_bound v (hg 0)) (pow_nonneg h n)).trans_eq ?_
    rw [pow_succ, mul_assoc]


end QuantumLearning.ProductTest.Sharp
end

end Papers.quantum_learning_and_measurement
