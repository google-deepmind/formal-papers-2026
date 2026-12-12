/-
Copyright (c) 2026 the Omega Institute and Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.OrthogonalReadout

/-!
# Zero gain under pinching of the Gram matrix

Adapted from the author's Lean companion to arXiv:2611.30220v1 and the Omega Institute's
Apache-2.0 subentropy library.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_30220.Measurement

open Matrix Representations Pinching Quadratic
open scoped BigOperators ComplexOrder MatrixOrder

private theorem hermitian_eq_of_quadratics {D : Type*} [Fintype D] [DecidableEq D]
    {A C : Matrix D D ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (h : ∀ z, gaussianQuadratic A z = gaussianQuadratic C z) : A = C := by
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hC
  apply Matrix.toEuclideanLin.injective
  apply (ext_inner_map _ _).mp
  intro z
  rw [hS z z, hT z z, ← hS.coe_re_inner_self_apply z, ← hT.coe_re_inner_self_apply z]
  apply congrArg (fun t : ℝ ↦ (t : ℂ))
  exact (div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp (h z)

variable {X B : Type*} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

/-- Zero pinching gain makes each off-diagonal block vanish. -/
theorem offDiagonal_of_zero_gain (i₀ : X × B) (G : Matrix (X × B) (X × B) ℂ)
    (hG : G.PosSemidef) (ht : G.trace = 1) (hz : gain G = 0) (x y : X) (hxy : x ≠ y)
    (b c : B) : G (x, b) (y, c) = 0 := by
  let s (j : X) := decide (j = x)
  have he : signUnitary s * G * (signUnitary s).conjTranspose = G := by
    apply hermitian_eq_of_quadratics (hG.mul_mul_conjTranspose_same _).isHermitian hG.isHermitian
    intro z
    have hid : signUnitary (B := B) (fun _ : X ↦ false) = 1 := Matrix.diagonal_one
    have ha t : 0 ≤ orbit G z t := quadratic_nonnegative (hG.mul_mul_conjTranspose_same _) z
    simpa only [orbit, hid, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] using
      orbit_constant_of_zero_gap (orbit G z) ha (orbit_gap_zero_of_gain_zero i₀ G hG ht hz z)
        s (fun _ ↦ false)
  have h := congrArg (fun T : Matrix (X × B) (X × B) ℂ ↦ T (x, b) (y, c)) he
  have hn : -G (x, b) (y, c) = G (x, b) (y, c) := by
    simpa [sign_conjugate_entries, s, blockSign, hxy.symm] using h
  exact CharZero.eq_neg_self_iff.mp hn.symm

/-- Orthogonality follows for the positive-prior signals without imposing any condition on the
states assigned prior zero. -/
theorem orthogonal_of_zero (p : X → ℝ)
    (hp : p ∈ Set.range (simplexCoordinates X)) (ρ : X → Matrix B B ℂ)
    (hρ : ∀ x, (ρ x).PosSemidef ∧ (ρ x).trace = 1)
    (hz : conditionalQ (fun x ↦ p x • ρ x) = 0) : orthogonalSupports p ρ := by
  let A x := p x • ρ x
  let R x := signalRoot (A x)
  obtain ⟨hp_nonneg, hp_sum⟩ := mem_simplexWeights.mp hp
  have hA x : (A x).PosSemidef := (hρ x).1.smul (hp_nonneg x)
  have ht : (∑ x, A x).trace = 1 := by
    simp only [A, Matrix.trace_sum, Matrix.trace_smul, fun x ↦ (hρ x).2, Complex.real_smul,
      mul_one, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
  let G := (rowRoot A).conjTranspose * rowRoot A
  have htG : G.trace = 1 := by
    dsimp only [G]
    rw [Matrix.trace_mul_comm, row_average A hA, ht]
  have hzG : gain G = 0 := (conditional_eq_gain A hA).symm.trans hz
  intro x y hxy hx hy
  have hB : Nonempty B := by
    by_contra! he
    have : IsEmpty B := he
    simp [Matrix.trace] at ht
  have hstar (j : X) : (R j).conjTranspose = R j := (CFC.sqrt_nonneg (A j)).isSelfAdjoint.star_eq
  have hsquare (j : X) : R j * R j = A j := by
    have h : R j * (R j).conjTranspose = A j := root_contract (A j) (hA j)
    rwa [hstar] at h
  have hr : R x * R y = 0 := by
    rw [← hstar x]
    ext b c
    exact offDiagonal_of_zero_gain (x, Classical.choice hB) G
      (Matrix.posSemidef_conjTranspose_mul_self _) htG hzG x y hxy b c
  have hscaled : p x • (p y • (ρ x * ρ y)) = 0 := by
    calc
      _ = (p x • ρ x) * (p y • ρ y) := by rw [Matrix.smul_mul, Matrix.mul_smul]
      _ = (R x * R x) * (R y * R y) := by rw [hsquare x, hsquare y]
      _ = R x * ((R x * R y) * R y) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hr, Matrix.zero_mul, Matrix.mul_zero]
  have hprod : ρ x * ρ y = 0 :=
    (smul_eq_zero.mp ((smul_eq_zero.mp hscaled).resolve_left hx.ne')).resolve_left hy.ne'
  have hlin := congrArg Matrix.toEuclideanLin hprod
  rw [Matrix.toLpLin_mul_same, map_zero] at hlin
  apply Submodule.isOrtho_iff_inner_eq.mpr
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hρ x).1.isHermitian
  rw [hsym u _]
  change inner ℂ u (((ρ x).toEuclideanLin ∘ₗ (ρ y).toEuclideanLin) v) = 0
  simp [hlin]

end Papers.arxiv_2611_30220.Measurement
