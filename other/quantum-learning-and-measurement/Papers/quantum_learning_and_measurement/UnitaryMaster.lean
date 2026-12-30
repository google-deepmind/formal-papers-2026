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

public import Papers.quantum_learning_and_measurement.UnitaryInsertion

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The joint Gram matrix from positive tester effects

Each outcome contributes the positive Gram form of one effect on
two groups of columns. The second group is common to all outcomes.
The lower-right block can then be enlarged by a positive residual.
-/

noncomputable section
namespace Phase.UnitaryMemory
open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

variable {α β γ Ω : Type} [Fintype α] [Fintype Ω]

theorem block_sum_gram (H : Ω → Mat α) (h : ∀ ω, (H ω).PosSemidef)
    (X : Ω → Matrix α β ℂ) (Z : Matrix α γ ℂ) :
    (fromBlocks (∑ ω, (X ω)ᴴ * H ω * X ω) (∑ ω, (X ω)ᴴ * H ω * Z)
      (∑ ω, (X ω)ᴴ * H ω * Z)ᴴ (Zᴴ * (∑ ω, H ω) * Z)).PosSemidef := by
  have hh := Matrix.posSemidef_sum Finset.univ
    (fun ω _ => (h ω).conjTranspose_mul_mul_same (fromCols (X ω) Z))
  convert hh using 1
  simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul,
    Matrix.mul_sum, Matrix.sum_mul, conjTranspose_sum, conjTranspose_mul,
    conjTranspose_conjTranspose, fun ω => (h ω).isHermitian.eq]
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply, Matrix.mul_assoc]

theorem enlarge_bottom [Finite γ]
    {V : Mat β} {L : Matrix β γ ℂ} {D K : Mat γ}
    (h : (fromBlocks V L Lᴴ D).PosSemidef) (he : (K - D).PosSemidef) :
    (fromBlocks V L Lᴴ K).PosSemidef := by
  classical
  let _ := Fintype.ofFinite γ
  have hz := he.mul_mul_conjTranspose_same (fromRows (0 : Matrix β γ ℂ) (1 : Mat γ))
  have hr : (fromBlocks (0 : Mat β) 0 0 (K - D)).PosSemidef := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul,
      fromRows_mul_fromCols] at hz
    simpa using hz
  simpa only [fromBlocks_add, add_zero, show D + (K - D) = K by abel] using h.add hr

/-- A centered real estimator encoded by columns parallel to the nominal
amplitude, before applying the outcome effect. -/
def estimateColumns {r : ℕ} (x : α → ℂ) (Y : Fin r → Ω → ℝ) (ω : Ω) :
    Matrix α (Fin r) ℂ := Matrix.of fun s a => (Y a ω : ℂ) * x s

omit [Fintype Ω] in
lemma estimate_cross {r : ℕ} (x : α → ℂ) (Y : Fin r → Ω → ℝ) (ω : Ω)
    (D : Mat α) (Z : Matrix α γ ℂ) (a : Fin r) (i : γ) :
    ((estimateColumns x Y ω)ᴴ * D * Z) a i =
      (Y a ω : ℂ) * (star x ⬝ᵥ (D *ᵥ fun s => Z s i)) := by
  rw [sandwich_entry]
  change star ((Y a ω : ℂ) • x) ⬝ᵥ (D *ᵥ fun s => Z s i) = _
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]

omit [Fintype Ω] in
lemma estimate_second {r : ℕ} (x : α → ℂ) (Y : Fin r → Ω → ℝ) (ω : Ω)
    (D : Mat α) (a b : Fin r) :
    ((estimateColumns x Y ω)ᴴ * D * estimateColumns x Y ω) a b =
      (star x ⬝ᵥ (D *ᵥ x)) * (Y a ω : ℂ) * (Y b ω : ℂ) := by
  rw [estimate_cross]
  change (Y a ω : ℂ) * (star x ⬝ᵥ (D *ᵥ ((Y b ω : ℂ) • x))) = _
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
