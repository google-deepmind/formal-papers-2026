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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshFactor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every continuous criterion has a positive least-cost fit on a fixed mesh
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum

variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

open scoped Classical in
/-- Abbreviation for `A → ι → Fiber ι`. -/
abbrev Grid (A : Finset ℝ) (ι : Type) := A → ι → Fiber ι

open scoped Classical in
/-- `burden` is given by `∑ a : A, profile s a.val * energy (X a)`. -/
def burden (s : ℝ) (X : Grid A ι) :=
  ∑ a : A, profile s a.val * energy (X a)

open scoped Classical in
/-- `feasible` is given by `{X : Grid A ι | burden s X ≤ M}`. -/
def feasible (A : Finset ℝ) (ι : Type) [Fintype ι] (M s : ℝ) :=
  {X : Grid A ι | burden s X ≤ M}

open scoped Classical in
/-- `coefficient` is given by `∑ a : A, (weight n a.val:ℂ) * inner ℂ (X a i) (X a j)`. -/
def coefficient (X : Grid A ι) (i j : ι) (n : ℤ) :=
  ∑ a : A, (weight n a.val:ℂ) * inner ℂ (X a i) (X a j)

open scoped Classical in
/-- `covariance` is given by `∑ a : A, wave (-a.val) t * inner ℂ (X a i) (X a j)`. -/
def covariance (X : Grid A ι) (i j : ι) (t : ℝ) :=
  ∑ a : A, wave (-a.val) t * inner ℂ (X a i) (X a j)

open scoped Classical in
theorem continuous_burden (A : Finset ℝ) (ι : Type) [Fintype ι] (s : ℝ) :
    Continuous (burden (A := A) (ι := ι) s) := by
  unfold burden energy
  fun_prop

open scoped Classical in
theorem continuous_coefficient (A : Finset ℝ) (i j : ι) (n : ℤ) :
    Continuous (fun X : Grid A ι => coefficient X i j n) := by
  unfold coefficient
  fun_prop

open scoped Classical in
theorem energy_le (X : Grid A ι) (s : ℝ) :
    ∑ a, energy (X a) ≤ burden s X :=
  sum_le_sum fun a _ => le_mul_of_one_le_left (energy_nn _) (profile_one s a.val)

open scoped Classical in
theorem radius {X : Grid A ι} (hx : X ∈ feasible A ι M s) : ‖X‖ ≤ √M := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  have he : ‖X a i‖^2 ≤ energy (X a) :=
    single_le_sum (f := fun k => ‖X a k‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact Real.le_sqrt_of_sq_le (he.trans
    ((single_le_sum (f := fun b => energy (X b)) (fun _ _ => energy_nn _) (mem_univ a)).trans
      ((energy_le X s).trans hx)))

open scoped Classical in
theorem compact (A : Finset ℝ) (ι : Type) [Fintype ι] (M s : ℝ) :
    IsCompact (feasible A ι M s) :=
  (isCompact_closedBall 0 (√M)).of_isClosed_subset
    (isClosed_le (continuous_burden A ι s) continuous_const)
      (fun _ hx => by simpa only [Metric.mem_closedBall,dist_zero_right] using radius hx)

open scoped Classical in
theorem minimize (hm : 0 ≤ M) (s : ℝ) {f : Grid A ι → ℝ} (hf : Continuous f) :
    ∃ X ∈ feasible A ι M s, ∀ Y ∈ feasible A ι M s, f X ≤ f Y := by
  have hz : (0 : Grid A ι) ∈ feasible A ι M s := by
    simpa [feasible,burden,energy] using hm
  obtain ⟨X,hX,h⟩ := (compact A ι M s).exists_isMinOn ⟨0,hz⟩ hf.continuousOn
  exact ⟨X,hX,fun _ hY => h hY⟩


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
