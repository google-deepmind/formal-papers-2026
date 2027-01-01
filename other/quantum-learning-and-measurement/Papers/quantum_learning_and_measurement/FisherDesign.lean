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

public import Papers.quantum_learning_and_measurement.FisherQuotient

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact one-copy semidefinite program

Every finite measurement supplies a feasible program block with exactly
its information as objective. This uses the reported branch score and its
second moment, and is valid with the zero-branch convention. The reverse
bound follows from the previously proved estimate on all program blocks.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k Ω : Type*} [Fintype n] [Fintype Ω]
  {H : Ω → Mat n} {F X D K Y : Mat n}

omit [Fintype n] in
lemma reported_block [Finite n] (hf : F.PosSemidef) (a : ℝ) :
    (fromBlocks F (a • F) (a • F) ((a ^ 2) • F)).PosSemidef := by
  let _ := Fintype.ofFinite n
  classical
  have hp := hf.mul_mul_conjTranspose_same
    (fromRows (1 : Mat n) (a • (1 : Mat n)))
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
    conjTranspose_one, conjTranspose_smul, star_trivial, conjTranspose_one, one_mul,
    Matrix.smul_mul, one_mul, mul_one, mul_one, Matrix.mul_smul, mul_one,
    Matrix.mul_smul, mul_one, smul_smul, ← sq] at hp
  exact hp

omit [Fintype n] in
lemma reported_sum [Finite n] (hH : ∀ y, (H y).PosSemidef) (f : Ω → ℝ) :
    (fromBlocks (∑ y, H y) (∑ y, f y • H y) (∑ y, f y • H y)
      (∑ y, (f y ^ 2) • H y)).PosSemidef := by
  let _ := Fintype.ofFinite n
  classical
  let R := fun y => fromBlocks (H y) (f y • H y) (f y • H y) ((f y ^ 2) • H y)
  have hp : ∀ y, (R y).PosSemidef := by
    exact fun y => reported_block (hH y) _
  convert effects_psd hp using 1
  ext (i|i) (j|j) <;>
    simp only [R, Matrix.sum_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂]

lemma score_objective (d p : ℝ) : 2 * (d/p * d) - (d/p) ^ 2 * p = d ^ 2 / p := by
  by_cases hp : p = 0
  · simp [hp]
  · field_simp
    ring

/-- Use the outcome score as the real number reported on each branch. -/
theorem measurement_program (hH : ∀ y, (H y).PosSemidef) (X D : Mat n) :
    ∃ K Y : Mat n, (fromBlocks (∑ y, H y) K K Y).PosSemidef ∧
      firstObjective X D K Y = oneFisher H X D := by
  let f := fun y => rp (H y) D / rp (H y) X
  refine ⟨_,_,reported_sum hH f,?_⟩
  rw [firstObjective, rp_sum, rp_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, oneFisher]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [rp_smul, rp_smul, rp_comm D, rp_comm X]
  exact score_objective _ _

variable [DecidableEq n] {V : Submodule ℝ (Mat n)}

/-- Feasible objectives with the tester total restricted to a chosen set. -/
def programValues (T : Set (Mat n)) (X D : Mat n) : Set ℝ :=
  {j | ∃ F ∈ T, ∃ K Y : Mat n, (fromBlocks F K K Y).PosSemidef ∧
    j = firstObjective X D K Y}

theorem oneValues_subset (V : Submodule ℝ (Mat n)) (X D : Mat n) :
    oneValues V X D ⊆ programValues {F | tester V F} X D := by
  rintro _ ⟨m,G,hG,ht,rfl⟩
  obtain ⟨K,Y,hk,he⟩ := measurement_program hG X D
  exact ⟨_,ht,K,Y,hk,he.symm⟩

variable [Nonempty n] [Fintype k] {U : Matrix n k ℂ}

/-- The one-copy information supremum is exactly the value of the first
semidefinite program. Both off-diagonal blocks are K and positivity forces
K and Y to be Hermitian. -/
theorem first_program (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    IsLUB (programValues {F | tester V F} X D) (jOne V X D) := by
  constructor
  · rintro _ ⟨F,hf,K,Y,hp,rfl⟩
    exact program_bound hv hX had hf hp
  · intro b hb
    exact csSup_le (oneValues_nonempty hv X D)
      (fun _ h => hb (oneValues_subset V X D h))

theorem first_program_eq (hv : traceless V) (hX : X = U * Uᴴ)
    (had : ∃ W : Matrix n k ℂ, D = W * Uᴴ + U * Wᴴ) :
    jOne V X D = sSup (programValues {F | tester V F} X D) :=
  (first_program hv hX had).sSup_eq.symm


end Phase.Metrology
end

end Papers.quantum_learning_and_measurement
