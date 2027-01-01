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

public import Papers.quantum_learning_and_measurement.VectorStep

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A real projective readout with no dark outcomes
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {α : Type} [Fintype α] [DecidableEq α]

/-- `ramp` in A real projective readout with no dark outcomes. -/
def ramp (α : Type) : Option α → ℝ
  | none => 1
  | some _ => 2

theorem ramp_norm (α : Type) [Fintype α] :
    ramp α ⬝ᵥ ramp α = 4 * (Fintype.card α : ℝ) + 1 := by
  simp [dotProduct,Fintype.sum_option,ramp]
  ring

/-- `readBasis` is given by `1 - (2/(4*(Fintype.card α : ℝ)+1)) • vecMulVec (ramp α) (ramp α)`. -/
def readBasis (α : Type) [Fintype α] [DecidableEq α] : Matrix (Option α) (Option α) ℝ :=
  1 - (2/(4*(Fintype.card α : ℝ)+1)) • vecMulVec (ramp α) (ramp α)

theorem read_orthogonal (α : Type) [Fintype α] [DecidableEq α] :
    (readBasis α)ᵀ * readBasis α = 1 := by
  unfold readBasis
  rw [transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec,
    sub_mul,mul_sub,mul_sub,one_mul,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul,
    vecMulVec_mul_vecMulVec,ramp_norm]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,Pi.smul_apply]
  field_simp
  ring

theorem read_nonzero (h : 0 < Fintype.card α) (y : Option α) :
    (readBasis α *ᵥ basis none) y ≠ 0 := by
  have h' : (1:ℝ) ≤ Fintype.card α := by exact_mod_cast h
  cases y with
  | none =>
    simp [mulVec,dotProduct,basis,readBasis,vecMulVec_apply,ramp]
    field_simp
    linarith
  | some i =>
    simpa [mulVec, dotProduct, basis, readBasis, vecMulVec_apply, ramp, Matrix.one_apply] using
      (by positivity : (4 : ℝ) * Fintype.card α + 1 ≠ 0)

theorem read_inner (x z : Option α → ℝ) :
    (readBasis α *ᵥ x) ⬝ᵥ (readBasis α *ᵥ z) = x ⬝ᵥ z := by
  rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,read_orthogonal,
    one_mulVec,dotProduct_comm]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [AddGroup ι]
variable {S : Finset ι} {s r i : ι} {j : ℕ}

theorem retained_inner (S : Finset ι) (j : ℕ) (s i l : ι) :
    tangent S j s i ⬝ᵥ tangent S j s l =
      if i = l then level (Fintype.card ι) S.card j ^ 2 * mark S s i else 0 := by
  by_cases h : i = l
  · subst l
    rw [ite_eq_left rfl]
    have hm := addr_mask S s (some i)
    simp only [mask] at hm
    rw [← hm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [tangent,basis]
    split <;> simp [sq]
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases ht : addr S s t = some i
  · simp [tangent,basis,ht,h]
  simp [tangent,basis,ht]

theorem tangent_sum (hs : 0 < S.card) (j : ℕ) (i l : ι) :
    ∑ s : ι, (readBasis S *ᵥ tangent S j s i) ⬝ᵥ
      (readBasis S *ᵥ tangent S j s l) =
      if i = l then f (Fintype.card ι) S.card j else 0 := by
  simp_rw [read_inner,retained_inner]
  by_cases h : i = l
  · simp only [h,ite_true,← Finset.mul_sum,label_sum,level_sq _ _ hs]
    field_simp
  simp [h]

end Phase.VectorMemory



end

end Papers.quantum_learning_and_measurement
