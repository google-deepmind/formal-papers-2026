/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianSchurMoments
public import Papers.arxiv_2612_50207.GaussianCenteringContrast
import Mathlib.Tactic

/-! # The empirical spherical pencil in signal and bulk coordinates -/

@[expose] public section
namespace Papers.arxiv_2612_50207
namespace SphericalDesign
open Matrix WithLp
variable {p q n r : ℕ}
local notation "I" => Fin (p+1) ⊕ Fin (q+1)
local notation "K" => Fin p ⊕ Fin q

/-- The first coordinate of each view comes first; the other coordinates retain their order. -/
def order (p q : ℕ) : Fin 2 ⊕ (Fin p ⊕ Fin q) ≃ Fin (p+1) ⊕ Fin (q+1) where
  toFun := Sum.elim ![Sum.inl 0, Sum.inr 0] (Sum.map Fin.succ Fin.succ)
  invFun := Sum.elim (Fin.cases (.inl 0) (fun k ↦ .inr (.inl k)))
    (Fin.cases (.inl 1) (fun k ↦ .inr (.inr k)))
  left_inv := by rintro (i | (i | i)); · fin_cases i <;> rfl
                 all_goals rfl
  right_inv := by rintro (i|i) <;> refine Fin.cases ?_ (fun _ ↦ ?_) i <;> rfl

/-- An orthogonal coordinate frame with prescribed first column exists for every unit direction. -/
theorem exists_frame (u : EuclideanSpace ℝ (Fin (p+1))) (hu : ‖u‖ = 1) :
    ∃ A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ, Aᵀ*A = 1 ∧ Aᵀ *ᵥ u = Pi.single 0 1 := by
  let b := EuclideanSpace.basisFun (Fin (p+1)) ℝ
  let Q := (ℝ ∙ (b 0-u))ᗮ.reflection
  let A := b.toBasis.toMatrix (b.map Q)
  have hQ : Q (b 0) = u := Submodule.reflection_sub ((b.orthonormal.1 0).trans hu.symm)
  have hA : Aᵀ*A = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      b.toMatrix_orthonormalBasis_conjTranspose_mul_self (b.map Q)
  have hcol : A *ᵥ Pi.single 0 1 = ofLp u := by
    rw [mulVec_single_one]
    exact congrArg ofLp hQ
  exact ⟨A, hA, by rw [← hcol, mulVec_mulVec, hA, one_mulVec]⟩

/-- Block diagonal change of coordinates acting separately on the two views. -/
def frame {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ := fromBlocks A 0 0 B

/-- The observation-space form has diagonal blocks tI and off-diagonal blocks −I. -/
def observationForm (r : ℕ) (t : ℝ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
  fromBlocks (t • 1) (-1) (-1) (t • 1)

/-- Block diagonal design with both views scaled by the inverse square root of n. -/
noncomputable def viewDesign {a b : ℕ} (n : ℕ)
    (W : Matrix (Fin r) (Fin a ⊕ Fin b) ℝ) :
    Matrix (Fin r ⊕ Fin r) (Fin a ⊕ Fin b) ℝ :=
  (Real.sqrt n)⁻¹ • fromBlocks W.toCols₁ 0 0 W.toCols₂

/-- Ridge penalties on the two feature blocks. -/
def penalty (a b : ℕ) (x y : ℝ) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ :=
  frame (x • 1) (y • 1)

/-- The sample divisor is independent of the number of contrast rows. -/
theorem pencil_design {a b : ℕ} (n : ℕ) (W : Matrix (Fin r) (Fin a ⊕ Fin b) ℝ)
    (x y t : ℝ) :
    let S := (n:ℝ)⁻¹ • (Wᵀ*W)
    t • ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y - ridgeCrossMatrix S =
      t • penalty a b x y + (viewDesign n W)ᵀ*observationForm r t*viewDesign n W := by
  obtain ⟨X,Y,h⟩ : ∃ X Y, W = fromCols X Y := ⟨_,_, (fromCols_toCols W).symm⟩
  subst W
  intro S
  simp only [S, ridgeMatrix, ridgeCrossMatrix, viewDesign, observationForm, penalty, frame,
    transpose_fromCols, fromRows_mul_fromCols, fromBlocks_smul, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_smul,
    Matrix.mul_neg,
    smul_zero, toCols₁_fromCols, toCols₂_fromCols]
  ext (i|i) (j|j) <;>
    simp [fromBlocks, smul_add, smul_smul, ← sq, inv_pow, Real.sq_sqrt, smul_eq_mul] <;>
      ring_nf <;> simp [inv_pow] <;> ring

private theorem design_rotate {a b : ℕ} (n : ℕ) (W : Matrix (Fin r) (Fin a ⊕ Fin b) ℝ)
    (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    viewDesign n (W*frame A B) = viewDesign n W * frame A B := by
  obtain ⟨X,Y,rfl⟩ : ∃ X Y, W = fromCols X Y := ⟨_,_, (fromCols_toCols W).symm⟩
  simp [viewDesign, frame, fromCols_mul_fromBlocks, fromBlocks_multiply, Matrix.smul_mul]

private theorem penalty_rotate {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℝ)
    (B : Matrix (Fin b) (Fin b) ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) (x y : ℝ) :
    (frame A B)ᵀ * penalty a b x y * frame A B = penalty a b x y := by
  simp [frame, penalty, fromBlocks_transpose, fromBlocks_multiply,
    Matrix.mul_smul, hA, hB]

/-- The scaled, padded bulk columns used in the observation-space Schur formula. -/
noncomputable def bulk (n : ℕ) (W : Matrix (Fin r) I ℝ) :=
  (viewDesign n W).submatrix id (fun k : K ↦ order p q (.inr k))

/-- The two signal columns of the scaled design. -/
noncomputable def signals (n : ℕ) (W : Matrix (Fin r) I ℝ) :=
  (viewDesign n W).submatrix id (fun k : Fin 2 ↦ order p q (.inl k))

/-- Diagonal penalty on the two signal coordinates at level t. -/
def signalPenalty (t x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![t*x,t*y]

private theorem penalty_split (t x y : ℝ) :
    (t • penalty (p+1) (q+1) x y).submatrix (order p q) (order p q) =
      fromBlocks (signalPenalty t x y) 0 0 (t • penalty p q x y) := by
  ext a b
  rcases a with a | (i|i) <;> rcases b with b | (j|j)
  all_goals try fin_cases a
  all_goals try fin_cases b
  all_goals simp [order, penalty, signalPenalty, frame, Matrix.one_apply,
    smul_eq_mul, fromBlocks, submatrix, mul_ite, Ne.symm (Fin.succ_ne_zero _)]

private theorem split_product {s a k : Type*} [Fintype s] (E : Matrix s s ℝ)
    (D : Matrix s a ℝ) (Z : Matrix s k ℝ) :
    (fromCols D Z)ᵀ * E * fromCols D Z =
      fromBlocks (Dᵀ*E*D) (Dᵀ*E*Z) (Zᵀ*E*D) (Zᵀ*E*Z) := by
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]

/-- Exact empirical shifted pencil for data with the indicated original scatter.
For known means W is the residual data; for sample centering it is the unscaled contrast data. -/
theorem empiricalShiftedBlocks_eq {n r : ℕ} (T : Matrix (Fin n) I ℝ) (W : Matrix (Fin r) I ℝ)
    (hscatter : Tᵀ*T = Wᵀ*W) (A : Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
    (B : Matrix (Fin (q+1)) (Fin (q+1)) ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) (x y t : ℝ) :
    let U := frame A B
    let D := signals n (W*U)
    let Z := bulk n (W*U)
    let E := observationForm r t
    empiricalShiftedBlocks T x y t U (order p q) =
      fromBlocks (signalPenalty t x y+Dᵀ*E*D) (Dᵀ*E*Z) (Zᵀ*E*D)
        (t • penalty p q x y+Zᵀ*E*Z) := by
  intro U D Z E
  have hp := pencil_design n W x y t
  have he : Uᵀ * (t • ridgeMatrix (empiricalGram T).toBlocks₁₁ (empiricalGram T).toBlocks₂₂ x y -
      ridgeCrossMatrix (empiricalGram T)) * U =
      t • penalty (p+1) (q+1) x y + (viewDesign n (W*U))ᵀ*E*viewDesign n (W*U) := by
    simp only [empiricalGram, hscatter, hp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, U, E, penalty_rotate A B hA hB, design_rotate, transpose_mul,
      Matrix.mul_assoc]
  let V := viewDesign n (W*U)
  have hv : V.submatrix id (order p q) = fromCols D Z := by ext i (j|j) <;> rfl
  have hs : (Vᵀ*E*V).submatrix (order p q) (order p q) =
      (V.submatrix id (order p q))ᵀ*E*(V.submatrix id (order p q)) := by
    ext i j
    simp [Matrix.mul_apply, submatrix]
  simp only [empiricalShiftedBlocks, he, submatrix_add]
  change _ + (Vᵀ*E*V).submatrix (order p q) (order p q) = _
  rw [hs, hv, split_product, penalty_split t x y, fromBlocks_add]
  simp

end SphericalDesign
end Papers.arxiv_2612_50207
