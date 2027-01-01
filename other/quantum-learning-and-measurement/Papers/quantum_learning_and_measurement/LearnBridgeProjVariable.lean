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

public import Papers.quantum_learning_and_measurement.LearnBridgeProjCenter

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Variance-sensitive orthogonal projection of independent full input vectors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Project
open ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p : ℕ}

open scoped Classical in
/-- `centeredCost` is given by `(2^(2*j) * 2) * K j`. -/
def centeredCost (K : ℕ → ℝ) (j : ℕ) := (2^(2*j) * 2) * K j

open scoped Classical in
/-- `noiseCost` is given by `count ι ^ (j+1) * momentCost (centeredCost K) j`. -/
def noiseCost (ι : Type) [Fintype ι] (K : ℕ → ℝ) (j : ℕ) :=
  count ι ^ (j+1) * momentCost (centeredCost K) j

open scoped Classical in
theorem centeredCost_nn {K : ℕ → ℝ} (hK : ∀ j, 0 ≤ K j) (j : ℕ) :
    0 ≤ centeredCost K j :=
  mul_nonneg (by positivity) (hK _)

open scoped Classical in
theorem noiseCost_nn (ι : Type) [Fintype ι] {K : ℕ → ℝ} (hK : ∀ j, 0 ≤ K j) (j : ℕ) :
    0 ≤ noiseCost ι K j :=
  mul_nonneg (pow_nonneg (count_nn _) _) (momentCost_nn (centeredCost_nn hK) _)

open scoped Classical in
/-- `random` is given by `project s (fun i => F (w i) - Original.mean (L i) F) a`. -/
def random (L : Index ℓ → Law X) (F : X → Feature ι)
    (s : ℝ) (a : Index ℓ) (w : Index ℓ → X) :=
  project s (fun i => F (w i) - Original.mean (L i) F) a

open scoped Classical in
theorem variable_bound [Nonempty ι] (L : Index ℓ → Law X) (F : X → Feature ι)
    (U : Index ℓ → Feature ι) (K : ℕ → ℝ) (W : Index ℓ → ℝ)
    (hK : ∀ j, 0 ≤ K j) (hW : ∀ i, 0 ≤ W i)
    (h : ∀ i j, (L i).avg (fun x => Original.size (F x - U i) ^ (2 * j)) ≤ K j * W i ^ j)
    (s : ℝ) (a : Index ℓ) (j : ℕ) :
    (independent L).avg (fun w => Original.size (random L F s a w) ^ (2*j)) ≤
      noiseCost ι K j * (∑ i, entry s a i ^ 2 * W i)^j := by
  rw [noiseCost,mul_assoc]
  refine axis_total _ _ _ fun c => ?_
  let f (i : Index ℓ) := fluctuation (L i) F c (entry s a i)
  have hm (i : Index ℓ) (j : ℕ) :
      Samples.moment (L i) (f i) (2*j) ≤
        centeredCost K j * (entry s a i ^ 2 * W i)^j := by
    refine (fluctuation_bound (L i) F c (entry s a i) (U i) j).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h i j) (by positivity : 0 ≤ (2:ℝ)^(2*j) * 2))
      (by positivity : 0 ≤ (entry s a i ^ 2)^j)).trans_eq ?_
    rw [centeredCost,mul_pow]
    ring
  have hz (i : Index ℓ) : (L i).avg (f i) = 0 := fluctuation_zero _ _ _ _
  have hb := centered_bound (centeredCost_nn hK)
    (fun i => mul_nonneg (sq_nonneg _) (hW i)) hz hm j
  simp only [random,axis_project]
  exact hb


end Project
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
