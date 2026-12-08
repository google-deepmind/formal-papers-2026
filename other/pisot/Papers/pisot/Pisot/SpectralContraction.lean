/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import Papers.pisot.Pisot.SpectralGeometric
public import Mathlib.Analysis.SpecificLimits.Normed

public section

/-! # Absolute summability of native stable rows

The common geometric rate for the actual non-Perron eigenspaces controls the
entrywise ℓ¹ norm of the row powers. Testing the row on any fixed column
vector preserves absolute summability.
-/

noncomputable section
open scoped BigOperators Matrix

namespace Papers.pisot.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- The entrywise ℓ¹ norm of the actual row power is summable in the level. -/
theorem summable_stable_row_powers (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (f q : Letter → ℝ) (hf0 : f ≠ 0)
    (hf : ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f)
    (hq : q ⬝ᵥ f = 0) :
    Summable (fun n : ℕ ↦ ∑ i, |(q ᵥ* ((incidence σ).map (Int.castRingHom ℝ)) ^ n) i|) := by
  obtain ⟨ρ, hρ, hlt, hrows⟩ := native_stable_row_geometric_rate σ β hP
  obtain ⟨C, _, hC⟩ := hrows f q hf0 hf hq
  exact Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
    hC ((summable_geometric_of_lt_one hρ.le hlt).mul_left C)

/-- Every real row annihilating a nonzero right Perron vector has absolutely
summable scalar iterates on every vector. -/
theorem summable_stable_row_mulVec (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (f q : Letter → ℝ) (hf0 : f ≠ 0)
    (hf : ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f)
    (hq : q ⬝ᵥ f = 0) (v : Letter → ℝ) :
    Summable (fun n : ℕ ↦ |q ⬝ᵥ ((((incidence σ).map (Int.castRingHom ℝ)) ^ n).mulVec v)|) := by
  let r (n : ℕ) := q ᵥ* ((incidence σ).map (Int.castRingHom ℝ)) ^ n
  have hrow : Summable (fun n ↦ ∑ i, |r n i|) := summable_stable_row_powers σ β hP f q hf0 hf hq
  have hcoord (i : Letter) : Summable (fun n ↦ |r n i|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun n ↦ Finset.single_le_sum (f := fun j ↦ |r n j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) hrow
  simp only [Matrix.dotProduct_mulVec]
  change Summable (fun n ↦ |∑ i, r n i * v i|)
  apply Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun n ↦ Finset.abs_sum_le_sum_abs (fun i ↦ r n i * v i) Finset.univ)
  apply summable_sum
  intro i _
  simpa only [abs_mul] using (hcoord i).mul_right |v i|


end Papers.pisot.Pisot.Native
