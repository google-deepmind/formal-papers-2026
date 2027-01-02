/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! # Posterior second moments under an absolute spectral gap -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem posterior_quadratic_le_of_support (K C : Matrix ι ι ℝ) (hK : K.IsHermitian)
    {c : ℝ} (hc : 0 < c) (x : EuclideanSpace ℝ ι)
    (hsupport : ∀ i, ⟪hK.eigenvectorBasis i, x⟫_ℝ = 0 ∨ c ≤ |hK.eigenvalues i|) :
    x.ofLp ⬝ᵥ (C *ᵥ x.ofLp) ≤ ‖K * C‖ / c * ‖x‖ ^ 2 := by
  let B := hK.eigenvectorBasis
  let s := hK.eigenvalues
  let d : EuclideanSpace ℝ ι := toLp 2 (fun i ↦ B.repr x i / s i)
  let y := B.repr.symm d
  have hcoord (i : ι) : B.repr x i = 0 ∨ c ≤ |s i| := by
    simpa only [B, s, OrthonormalBasis.repr_apply_apply] using hsupport i
  have hd (i : ι) : d i * s i = B.repr x i := by
    change B.repr x i / s i * s i = _
    rcases hcoord i with h | h
    · simp [h]
    · exact div_mul_cancel₀ _ (abs_pos.mp (hc.trans_le h))
  have hinv : toEuclideanCLM (𝕜 := ℝ) K y = x := by
    rw [show y = ∑ i, d i • B i from (B.sum_repr_symm d).symm, map_sum, ← B.sum_repr x]
    apply Finset.sum_congr rfl
    intro i _
    have he : toEuclideanCLM (𝕜 := ℝ) K (B i) = s i • B i :=
      congrArg (toLp 2) (hK.mulVec_eigenvectorBasis i)
    rw [map_smul, he, smul_smul, hd]
  have hbound : ‖c • d‖ ≤ ‖B.repr x‖ := by
    apply HasSolidNorm.solid
    intro i
    change |c * (B.repr x i / s i)| ≤ |B.repr x i|
    rw [abs_mul, abs_of_pos hc, abs_div]
    rcases hcoord i with h | h
    · simp [h]
    · calc
        c * (|B.repr x i| / |s i|) ≤ |s i| * (|B.repr x i| / |s i|) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := mul_div_cancel₀ _ (hc.trans_le h).ne'
  have hy : ‖y‖ ≤ ‖x‖ / c := by
    rw [le_div_iff₀ hc, show ‖y‖ = ‖d‖ from B.repr.symm.norm_map d, mul_comm]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc, LinearIsometryEquiv.norm_map]
      using hbound
  let z := toEuclideanCLM (𝕜 := ℝ) C x
  have hs : ⟪toEuclideanCLM (𝕜 := ℝ) K y, z⟫_ℝ = ⟪y, toEuclideanCLM (𝕜 := ℝ) K z⟫_ℝ :=
    (isSymmetric_toEuclideanLin_iff.mpr hK) y z
  have hkc : toEuclideanCLM (𝕜 := ℝ) K z = toEuclideanCLM (𝕜 := ℝ) (K * C) x := by
    rw [map_mul]; rfl
  rw [← inner_toEuclideanCLM C x x]
  change ⟪x, z⟫_ℝ ≤ _
  calc
    ⟪x, z⟫_ℝ = ⟪y, toEuclideanCLM (𝕜 := ℝ) (K * C) x⟫_ℝ := by
      simpa only [hinv, hkc] using hs
    _ ≤ ‖y‖ * ‖toEuclideanCLM (𝕜 := ℝ) (K * C) x‖ := real_inner_le_norm _ _
    _ ≤ (‖x‖ / c) * (‖K * C‖ * ‖x‖) := mul_le_mul hy
      ((toEuclideanCLM (𝕜 := ℝ) (K * C)).le_opNorm x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- If the whole spectrum is separated from zero, every second moment is bounded by
the residual operator norm divided by the gap, times the squared length of the test vector. -/
theorem posterior_quadratic_le_of_full_gap (K C : Matrix ι ι ℝ) (hK : K.IsHermitian)
    {c : ℝ} (hc : 0 < c) (hgap : ∀ i, c ≤ |hK.eigenvalues i|) (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ (C *ᵥ x.ofLp) ≤ ‖K * C‖ / c * ‖x‖ ^ 2 :=
  posterior_quadratic_le_of_support K C hK hc x fun i ↦ Or.inr (hgap i)

/-- An absolute spectral gap on the orthogonal complement of a specified unit
eigenvector controls the quadratic form there, including repeated eigenvalues. -/
theorem posterior_quadratic_le_of_distinguished (K C : Matrix ι ι ℝ) (hK : K.IsHermitian)
    {c : ℝ} (hc : 0 < c) (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) (r : ℝ)
    (he : K *ᵥ w.ofLp = r • w.ofLp)
    (hgap : ∀ (s : ℝ) (z : EuclideanSpace ℝ ι), z ≠ 0 → ⟪w, z⟫_ℝ = 0 →
      K *ᵥ z.ofLp = s • z.ofLp → c ≤ |s|)
    (x : EuclideanSpace ℝ ι) (hx : ⟪w, x⟫_ℝ = 0) :
    x.ofLp ⬝ᵥ (C *ᵥ x.ofLp) ≤ ‖K * C‖ / c * ‖x‖ ^ 2 := by
  apply posterior_quadratic_le_of_support K C hK hc x
  intro i
  let b := hK.eigenvectorBasis i
  let s := hK.eigenvalues i
  by_cases hg : c ≤ |s|
  · exact Or.inr hg
  left
  change ⟪b, x⟫_ℝ = 0
  have hb : toEuclideanCLM (𝕜 := ℝ) K b = s • b :=
    congrArg (toLp 2) (hK.mulVec_eigenvectorBasis i)
  have hw' : toEuclideanCLM (𝕜 := ℝ) K w = r • w := congrArg (toLp 2) he
  let a := ⟪w, b⟫_ℝ
  have heq : r * a = s * a := by
    have h : ⟪toEuclideanCLM (𝕜 := ℝ) K w, b⟫_ℝ = ⟪w, toEuclideanCLM (𝕜 := ℝ) K b⟫_ℝ :=
      (isSymmetric_toEuclideanLin_iff.mpr hK) w b
    simpa only [hw', hb, real_inner_smul_left, real_inner_smul_right] using h
  let z := b - a • w
  have hz : ⟪w, z⟫_ℝ = 0 := by
    simp [z, inner_sub_right, real_inner_smul_right, hw, a]
  have hz' : toEuclideanCLM (𝕜 := ℝ) K z = s • z := by
    dsimp only [z]
    rw [map_sub, map_smul, hb, hw', smul_sub, smul_smul, smul_smul,
      mul_comm a r, heq]
  have hzero : z = 0 := by
    by_contra h
    exact hg (hgap s z h hz (congrArg ofLp hz'))
  have hspan : b = a • w := sub_eq_zero.mp hzero
  rw [hspan, real_inner_smul_left, hx, mul_zero]

end Papers.arxiv_2612_50207
