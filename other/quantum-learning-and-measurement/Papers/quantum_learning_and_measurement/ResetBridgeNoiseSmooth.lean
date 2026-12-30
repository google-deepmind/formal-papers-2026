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

public import Papers.quantum_learning_and_measurement.ResetBridgeNoiseAngle

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Pair averaging cannot lower the gain and strictly lowers the tie breaker
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.GuardedPhase.Visibility

variable {v t : ℝ} {m : ℕ}

namespace Angle
open Finset Real

variable {ι : Type} [DecidableEq ι] {i j : ι} {a b : ι → ℝ} {S : Finset ι}


/-- `blend` is given by `if k=i ∨ k=j then (a i+a j)/2 else a k`. -/
def blend (a : ι → ℝ) (i j k : ι) :=
  if k=i ∨ k=j then (a i+a j)/2 else a k

theorem feasible (ha : a ∈ region ι v) (i j : ι) :
    blend a i j ∈ region ι v := by
  intro k
  rw [blend]
  split
  · exact ⟨by linarith only [(ha i).1,(ha j).1],by linarith only [(ha i).2,(ha j).2]⟩
  · exact ha k

lemma unchanged (hi : i ∉ S) (hj : j ∉ S) (a : ι → ℝ) :
    ∀ k ∈ S, blend a i j k = a k := by
  intro k hk
  rw [blend,ite_eq_right]
  rintro (rfl|rfl)
  · exact hi hk
  · exact hj hk

theorem pair_gain (hv : 0 ≤ v) (ha : a ∈ region ι v)
    (hi : i ∉ S) (hj : j ∉ S) (hn : i ≠ j) :
    gain (insert i (insert j S)) a ≤ gain (insert i (insert j S)) (blend a i j) := by
  rw [pair hi hj hn,pair hi hj hn,retained_congr (unchanged hi hj a),
    gain_congr (unchanged hi hj a)]
  have he : blend a i j i + blend a i j j = a i+a j := by simp [blend]
  rw [he]
  apply add_le_add_right
  refine mul_le_mul_of_nonneg_right ?_ (gain_nonneg hv ha _)
  simpa [blend] using midpoint (a i) (a j)

theorem pair_drop (hi : i ∉ S) (hj : j ∉ S) (hn : i ≠ j) (h : a i ≠ a j) :
    squareSum (insert i (insert j S)) (blend a i j) <
      squareSum (insert i (insert j S)) a := by
  have he : i ∉ insert j S := by simp [hi,hn]
  have hc : ∑ k ∈ S, blend a i j k ^ 2 = ∑ k ∈ S, a k ^ 2 :=
    sum_congr rfl fun k hk => congrArg (·^2) (unchanged hi hj a k hk)
  rw [squareSum,squareSum,sum_insert he,sum_insert hj,sum_insert he,sum_insert hj,hc]
  simp only [blend,or_true,true_or,↓reduceIte]
  nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

variable [Fintype ι]

theorem average_pair (hv : 0 ≤ v) (ha : a ∈ region ι v) (h : a i ≠ a j) :
    gain univ a ≤ gain univ (blend a i j) ∧
      squareSum univ (blend a i j) < squareSum univ a := by
  have hn : i ≠ j := fun e => h (congrArg a e)
  let s := (univ.erase i).erase j
  have hi : i ∉ s := by simp [s]
  have hj : j ∉ s := by simp [s]
  have he : insert i (insert j s) = univ := by
    rw [show s = _ from rfl,insert_erase (by simp [hn.symm] : j ∈ univ.erase i),
      insert_erase (mem_univ _)]
  rw [← he]
  exact ⟨pair_gain hv ha hi hj hn,pair_drop hi hj hn h⟩

end Angle
end QuantumLearning.GuardedPhase.Visibility

end

end Papers.quantum_learning_and_measurement
