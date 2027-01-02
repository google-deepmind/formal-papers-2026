/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ColumnDeletionInterlacing
public import Mathlib.Probability.Moments.Covariance
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Coordinates for deleting a rank-one cross-covariance in Appendix B -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix

variable {p : ℕ}
local notation "X" => Fin (p + 1)

/-- An invertible change of coordinates in X can send the nonzero factor `u` to the first
coordinate vector under the transpose action appropriate to column transformations of data. -/
theorem exists_isUnit_transpose_mulVec_eq_first (u : X → ℝ) (hu : u ≠ 0) :
    ∃ A : Matrix X X ℝ, IsUnit A ∧ Aᵀ *ᵥ u = Pi.single 0 1 := by
  let w : X → ℝ := Pi.single 0 1
  have hw : w ≠ 0 := by
    intro h
    simpa [w] using congrFun h 0
  let eu := LinearEquiv.toSpanNonzeroSingleton ℝ _ u hu
  let ew := LinearEquiv.toSpanNonzeroSingleton ℝ _ w hw
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (eu.symm.trans ew)
  have hgen : g (eu 1) = (ew 1 : X → ℝ) := by
    simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using (hg (eu 1)).symm
  have hgu : g u = w := by simpa [eu, ew] using hgen
  refine ⟨g.toLinearMap.toMatrix'ᵀ, (isUnit_transpose _).mpr ?_, ?_⟩
  · apply mulVec_injective_iff_isUnit.mp
    intro x y h
    apply g.injective
    simpa using h
  · rw [transpose_transpose, LinearMap.toMatrix'_mulVec]
    exact hgu

/-- For any fixed A with Aᵀu=e₁, the transformed cross block is supported in row one. -/
theorem rankOne_crossBlock_after_transform {q : ℕ}
    (S : Matrix (X ⊕ Fin q) (X ⊕ Fin q) ℝ) (u : X → ℝ) (v : Fin q → ℝ)
    (hxy : S.toBlocks₁₂ = vecMulVec u v) (A : Matrix X X ℝ) (hAu : Aᵀ *ᵥ u = Pi.single 0 1) :
    let U := fromBlocks A 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)
    (Uᵀ * S * U).toBlocks₁₂ = vecMulVec (Pi.single 0 1) v := by
  intro U
  calc
    (Uᵀ * S * U).toBlocks₁₂ = Aᵀ * S.toBlocks₁₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks S]
      simp [U, fromBlocks_transpose, fromBlocks_multiply]
    _ = _ := by rw [hxy, mul_vecMulVec, hAu]

/-- Choose A using u alone. For every cross block `u vᵀ`, changing X by A and keeping Y
fixed gives cross block `e₁ vᵀ`. Deleting the first X column with the embedding from the
interlacing theorem then gives a zero cross block in the reduced joint covariance. -/
theorem exists_rankOne_signal_coordinates_delete_first (u : X → ℝ) (hu : u ≠ 0) :
    ∃ A : Matrix X X ℝ, IsUnit A ∧ Aᵀ *ᵥ u = Pi.single 0 1 ∧
      ∀ {q : ℕ} (v : Fin q → ℝ) (S : Matrix (X ⊕ Fin q) (X ⊕ Fin q) ℝ),
        S.toBlocks₁₂ = vecMulVec u v →
        let U := fromBlocks A 0 0 (1 : Matrix (Fin q) (Fin q) ℝ)
        let T := Uᵀ * S * U
        let e := keepAfterDeletingXColumn (q := q) (0 : X)
        T.toBlocks₁₂ = vecMulVec (Pi.single 0 1) v ∧ (T.submatrix e e).toBlocks₁₂ = 0 := by
  obtain ⟨A, hA, huA⟩ := exists_isUnit_transpose_mulVec_eq_first u hu
  refine ⟨A, hA, huA, ?_⟩
  intro q v S hxy U T e
  have hblock : T.toBlocks₁₂ = vecMulVec (Pi.single 0 1) v :=
    rankOne_crossBlock_after_transform S u v hxy A huA
  refine ⟨hblock, ?_⟩
  ext i j
  change T.toBlocks₁₂ ((0 : X).succAbove i) j = 0
  rw [hblock]
  simp [vecMulVec_apply]

open MeasureTheory ProbabilityTheory

/-- For square-integrable random coordinates, the entries left after deleting the first
transformed X coordinate have zero covariance with every Y coordinate. -/
theorem covariance_delete_first_eq_zero_of_rankOne
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {q : ℕ}
    (x : Ω → X → ℝ) (y : Ω → Fin q → ℝ)
    (hx : ∀ k, MemLp (fun ω ↦ x ω k) 2 P) (hy : ∀ j, MemLp (fun ω ↦ y ω j) 2 P)
    (u : X → ℝ) (v : Fin q → ℝ)
    (hxy : ∀ k j, cov[fun ω ↦ x ω k, fun ω ↦ y ω j; P] = u k * v j)
    (A : Matrix X X ℝ) (hAu : Aᵀ *ᵥ u = Pi.single 0 1) (i : Fin p) (j : Fin q) :
    cov[fun ω ↦ (Aᵀ *ᵥ x ω) ((0 : X).succAbove i), fun ω ↦ y ω j; P] = 0 := by
  let a := (0 : X).succAbove i
  calc
    _ = ∑ k, cov[fun ω ↦ A k a * x ω k, fun ω ↦ y ω j; P] :=
      covariance_fun_sum_left (fun k ↦ (hx k).const_mul (A k a)) (hy j)
    _ = (Aᵀ *ᵥ u) a * v j := by
      simp only [covariance_const_mul_left, hxy, ← mul_assoc, Finset.sum_mul,
        Matrix.mulVec, dotProduct, transpose_apply]
    _ = 0 := by simp [hAu, a]

end Papers.arxiv_2612_50207
