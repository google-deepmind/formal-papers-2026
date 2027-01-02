/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.SignedSampleSchurRoot
import Mathlib.Tactic

/-! # Nullity of the sample Schur complement -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix SphericalDesign Module

variable {p q r : ℕ}

/-- Projection to the first block identifies the two kernels when the second pivot is invertible. -/
private theorem nullity_fromBlocks (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
    (C : Matrix (Fin q) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ) (hD : IsUnit D) :
    finrank ℝ (LinearMap.ker (fromBlocks A B C D).mulVecLin) =
      finrank ℝ (LinearMap.ker (A - B * D⁻¹ * C).mulVecLin) := by
  let K := fromBlocks A B C D
  let H := A - B * D⁻¹ * C
  let solve := fun x : Fin p → ℝ ↦ -(D⁻¹ *ᵥ (C *ᵥ x))
  have hdet := D.isUnit_iff_isUnit_det.mp hD
  have hk (z : (Fin p ⊕ Fin q) → ℝ) :
      K *ᵥ z = 0 ↔ H *ᵥ (z ∘ Sum.inl) = 0 ∧ z ∘ Sum.inr = solve (z ∘ Sum.inl) := by
    rw [show K = fromBlocks A B C D from rfl, fromBlocks_mulVec]
    constructor
    · intro hz
      have h₁ : A *ᵥ (z ∘ Sum.inl) + B *ᵥ (z ∘ Sum.inr) = 0 :=
        funext fun i ↦ congrFun hz (.inl i)
      have h₂ : C *ᵥ (z ∘ Sum.inl) + D *ᵥ (z ∘ Sum.inr) = 0 :=
        funext fun j ↦ congrFun hz (.inr j)
      have hsol : z ∘ Sum.inr = solve (z ∘ Sum.inl) := by
        have hd : D *ᵥ (z ∘ Sum.inr) = -(C *ᵥ (z ∘ Sum.inl)) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]
          exact h₂
        simpa only [solve, mulVec_neg, mulVec_mulVec, D.nonsing_inv_mul hdet, one_mulVec] using
          congrArg (D⁻¹ *ᵥ ·) hd
      refine ⟨?_, hsol⟩
      rw [hsol] at h₁
      simpa only [H, solve, sub_eq_add_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_neg]
        using h₁
    · rintro ⟨hh, hs⟩
      rw [hs]
      have hu : A *ᵥ (z ∘ Sum.inl) + B *ᵥ solve (z ∘ Sum.inl) = 0 := by
        simpa only [H, solve, sub_eq_add_neg, add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_neg]
          using hh
      have hv : C *ᵥ (z ∘ Sum.inl) + D *ᵥ solve (z ∘ Sum.inl) = 0 := by
        simp only [solve, mulVec_neg, mulVec_mulVec, D.mul_nonsing_inv_cancel_left C hdet,
          add_neg_cancel]
      funext i
      cases i with
      | inl i => exact congrFun hu i
      | inr j => exact congrFun hv j
  let proj : LinearMap.ker K.mulVecLin →ₗ[ℝ] LinearMap.ker H.mulVecLin :=
    { toFun := fun z ↦ ⟨z.1 ∘ Sum.inl, ((hk z.1).mp z.2).1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply (LinearEquiv.ofBijective proj ?_).finrank_eq
  constructor
  · intro z w heq
    have he : z.1 ∘ Sum.inl = w.1 ∘ Sum.inl := congrArg Subtype.val heq
    have hf := ((hk z.1).mp z.2).2.trans ((congrArg solve he).trans ((hk w.1).mp w.2).2.symm)
    apply Subtype.ext
    exact funext fun i ↦ Sum.rec (fun j ↦ congrFun he j) (fun j ↦ congrFun hf j) i
  · intro x
    let z : (Fin p ⊕ Fin q) → ℝ := Sum.elim x.1 (solve x.1)
    exact ⟨⟨z, (hk z).mpr ⟨x.2, rfl⟩⟩, rfl⟩

/-- At every positive level, including a repeated root, the full shifted pencil and the
sample Schur complement have the same nullity. The Gram divisor may differ from the row count. -/
theorem signedSampleSchur_shift_nullity (n : ℕ) (X : Matrix (Fin r) (Fin p) ℝ)
    (Y : Matrix (Fin r) (Fin q) ℝ) (x : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (hn : 0 < n) :
    finrank ℝ (LinearMap.ker (bulkShiftedPencil n (fromCols X Y) x y t).mulVecLin) =
      finrank ℝ (LinearMap.ker (signedSampleSchur n X Y x y t).mulVecLin) := by
  let W := fromCols X Y
  let S := bulkGram n W
  let K := bulkShiftedPencil n W x y t
  have hS : S.PosSemidef := by
    simpa only [S, bulkGram, conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self W).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n:ℝ)⁻¹)
  have hD : K.toBlocks₂₂.PosDef := (ridgeSchurOrder S hS x hy ht).1
  have h := nullity_fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂ hD.isUnit
  rw [fromBlocks_toBlocks] at h
  have hformula : K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₂₁ =
      signedSampleSchur n X Y x y t := samplePencil_schurComplement_eq_signedSampleSchur n X Y x hy ht hn
  exact h.trans (congrArg (fun A : Matrix (Fin p) (Fin p) ℝ ↦ finrank ℝ (LinearMap.ker A.mulVecLin))
    hformula)

end Papers.arxiv_2612_50207
