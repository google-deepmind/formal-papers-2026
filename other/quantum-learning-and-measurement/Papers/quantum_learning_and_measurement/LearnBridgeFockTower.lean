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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockMajorant

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A cutoff system with particle-number filtration
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
open QuantumLearning.Control.Volterra
open QuantumLearning.Control.Series (bound)
variable {a b c t r : ℝ}

/-- Tower in A cutoff system with particle-number filtration. -/
structure Tower (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : ℝ) where
  /-- `Tower.clip` has type `ℕ → Op H`. -/
  clip : ℕ → Op H
  /-- `Tower.idem` has type `∀ q, clip q * clip q = clip q`. -/
  idem : ∀ q, clip q * clip q = clip q
  /-- `Tower.contract` has type `∀ q, ‖clip q‖ ≤ 1`. -/
  contract : ∀ q, ‖clip q‖ ≤ 1
  /-- `Tower.dense` has type `∀ v, Tendsto (fun q => clip q v) atTop (𝓝 v)`. -/
  dense : ∀ v, Tendsto (fun q => clip q v) atTop (𝓝 v)
  /-- `Tower.drive` has type `ℕ → ℝ → Op H`. -/
  drive : ℕ → ℝ → Op H
  /-- `Tower.rate` has type `0 ≤ a`. -/
  rate : 0 ≤ a
  /-- `Tower.bounded` has type `∀ k, Generator (drive k) (a * √(k:ℝ))`. -/
  bounded : ∀ k, Generator (drive k) (a * √(k:ℝ))
  /-- `Tower.skew` has type `∀ k, Skew (drive k)`. -/
  skew : ∀ k, Skew (drive k)
  /-- `Tower.step` has type `∀ q k t, clip (q+1) * (drive k t * clip q) = drive k t * clip q`.
  -/
  step : ∀ q k t, clip (q+1) * (drive k t * clip q) = drive k t * clip q
  /-- `Tower.size` has type `∀ q k t, ‖drive k t * clip q‖ ≤ a * √(q+1:ℝ)`. -/
  size : ∀ q k t, ‖drive k t * clip q‖ ≤ a * √(q+1:ℝ)
  /-- `Tower.stable` has type `∀ q k t, q < k → drive k t * clip q = drive (q+1) t * clip q`. -/
  stable : ∀ q k t, q < k → drive k t * clip q = drive (q+1) t * clip q

namespace Tower
variable (T : Tower H a)

/-- `piece` is given by `iter (T.drive k) 0 n t * T.clip q`. -/
def piece (k q n : ℕ) (t : ℝ) := iter (T.drive k) 0 n t * T.clip q

theorem piece_zero (k q : ℕ) (t : ℝ) : T.piece k q 0 t = T.clip q := by
  rw [piece,iter_zero,one_mul]

theorem piece_int (k q n : ℕ) (t : ℝ) :
    IntegrableOn (fun s => T.drive k s * T.piece k q n s) (Set.Ico 0 t) := by
  simp only [piece,← mul_assoc]
  exact ((T.bounded k).integrable 0 t n).mul_const _

theorem piece_next (k q n : ℕ) (t : ℝ) :
    T.piece k q (n+1) t = ∫ s in Set.Ico 0 t, T.drive k s * T.piece k q n s := by
  simp only [piece,iter,← mul_assoc]
  rw [integral_mul_const_of_integrable ((T.bounded k).integrable 0 t n)]

theorem piece_support (k q n : ℕ) (t : ℝ) :
    T.clip (q+n) * T.piece k q n t = T.piece k q n t := by
  induction n generalizing t with
  | zero => rw [Nat.add_zero,piece_zero,T.idem]
  | succ n ih =>
    rw [piece_next,← integral_const_mul_of_integrable (T.piece_int k q n t)]
    refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
    have he := congrArg (fun A => A * T.piece k q n s) (T.step (q+n) k s)
    simpa only [Nat.add_assoc,mul_assoc,ih] using he

theorem piece_stable (h : q + n ≤ k) (h' : q + n ≤ l) (t : ℝ) :
    T.piece k q n t = T.piece l q n t := by
  induction n generalizing t with
  | zero => rw [piece_zero,piece_zero]
  | succ n ih =>
    rw [piece_next,piece_next]
    refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
    rw [ih (by omega) (by omega)]
    have he := congrArg (fun A => A * T.piece l q n s)
      ((T.stable (q+n) k s (by omega)).trans (T.stable (q+n) l s (by omega)).symm)
    simpa only [mul_assoc,T.piece_support] using he


end Tower
end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
