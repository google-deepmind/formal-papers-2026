/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeMatrixBounds
public import Papers.arxiv_2612_50207.ShiftedInverseSqrt
import Mathlib.Tactic

/-! # Operator norm bounds for the inverse square root of the ridge metric -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {p q : ℕ}
local notation "X" => Matrix (Fin p) (Fin p) ℝ
local notation "Y" => Matrix (Fin q) (Fin q) ℝ
local notation "I" => Fin p ⊕ Fin q

/-- The inverse square root of the ridge normalization matrix in the whitened pencil. -/
noncomputable def ridgeWhitening (Sxx : X) (Syy : Y) (x y : ℝ) : Matrix I I ℝ :=
  CFC.sqrt ((ridgeMatrix Sxx Syy x y)⁻¹)

theorem blockDiag_nonneg {A : X} {D : Y} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    0 ≤ fromBlocks A 0 0 D := by
  apply PosSemidef.nonneg
  have ha := (Matrix.nonneg_iff_posSemidef.mp hA)
  have hd := (Matrix.nonneg_iff_posSemidef.mp hD)
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (ha.isHermitian.fromBlocks (by simp) hd.isHermitian) fun v ↦ ?_
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
  simpa using add_nonneg (ha.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
    (hd.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

/-- Positive ridge penalties allow whitening separately in the two views. -/
theorem ridgeWhitening_eq_fromBlocks (Sxx : X) (Syy : Y)
    (hSxx : Sxx.PosSemidef) (hSyy : Syy.PosSemidef) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ridgeWhitening Sxx Syy x y =
      fromBlocks (CFC.sqrt ((Sxx + x • 1)⁻¹)) 0 0 (CFC.sqrt ((Syy + y • 1)⁻¹)) := by
  let A := Sxx + x • 1
  let D := Syy + y • 1
  have ha : A.PosDef := PosDef.posSemidef_add hSxx (PosDef.one.smul hx)
  have hd : D.PosDef := PosDef.posSemidef_add hSyy (PosDef.one.smul hy)
  have hInv : (fromBlocks A 0 0 D)⁻¹ = fromBlocks A⁻¹ 0 0 D⁻¹ := by
    apply Matrix.inv_eq_right_inv
    simp [fromBlocks_multiply, mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp ha.isUnit),
      mul_nonsing_inv _ (D.isUnit_iff_isUnit_det.mp hd.isUnit)]
  change CFC.sqrt ((fromBlocks A 0 0 D)⁻¹) = _
  rw [hInv]
  apply CFC.sqrt_unique _ (blockDiag_nonneg (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _))
  change fromBlocks (CFC.sqrt A⁻¹) 0 0 (CFC.sqrt D⁻¹) * _ = _
  simp [fromBlocks_multiply, CFC.sqrt_mul_sqrt_self _ ha.posSemidef.inv.nonneg,
    CFC.sqrt_mul_sqrt_self _ hd.posSemidef.inv.nonneg, A, D]

theorem blockNormSq (v : I → ℝ) :
    ‖toLp 2 v‖ ^ 2 = ‖toLp 2 (v ∘ Sum.inl)‖ ^ 2 + ‖toLp 2 (v ∘ Sum.inr)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Function.comp_apply]

theorem blockDiag_norm_le (A : X) (D : Y) {c : ℝ} (ha : ‖A‖ ≤ c) (hd : ‖D‖ ≤ c) :
    ‖fromBlocks A 0 0 D‖ ≤ c := by
  have hc := (norm_nonneg A).trans ha
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro w
  let u := ofLp w ∘ Sum.inl
  let v := ofLp w ∘ Sum.inr
  have h₁ : ‖toLp 2 (A *ᵥ u)‖ ≤ c * ‖toLp 2 u‖ :=
    (A.l2_opNorm_mulVec (toLp 2 u)).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h₂ : ‖toLp 2 (D *ᵥ v)‖ ≤ c * ‖toLp 2 v‖ :=
    (D.l2_opNorm_mulVec (toLp 2 v)).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  change ‖toLp 2 ((fromBlocks A 0 0 D) *ᵥ ofLp w)‖ ≤ c * ‖w‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [blockNormSq, mul_pow, ← toLp_ofLp 2 w, blockNormSq (ofLp w), mul_add]
  simpa [fromBlocks_mulVec, Function.comp_def, u, v, mul_pow] using
    add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)

/-- Lower bounds on both penalties give a uniform bound on the whitening matrix. -/
theorem ridgeWhitening_opNorm_le (Sxx : X) (Syy : Y) (hSxx : Sxx.PosSemidef)
    (hSyy : Syy.PosSemidef) {ℓ x y : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) :
    ‖ridgeWhitening Sxx Syy x y‖ ≤ 1 / Real.sqrt ℓ := by
  rw [ridgeWhitening_eq_fromBlocks Sxx Syy hSxx hSyy (hℓ.trans_le hx) (hℓ.trans_le hy)]
  exact blockDiag_norm_le _ _ (shiftedInverseSqrt_norm_le Sxx hSxx hℓ hx)
    (shiftedInverseSqrt_norm_le Syy hSyy hℓ hy)

/-- Changing both penalties changes whitening by at most the larger marginal shift
times the inverse-square-root Lipschitz constant on the positive half-line above ℓ. -/
theorem ridgeWhitening_sub_opNorm_le (Sxx : X) (Syy : Y) (hSxx : Sxx.PosSemidef)
    (hSyy : Syy.PosSemidef) {ℓ x y x' y' : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y)
    (hx' : ℓ ≤ x') (hy' : ℓ ≤ y') :
    ‖ridgeWhitening Sxx Syy x y - ridgeWhitening Sxx Syy x' y'‖ ≤
      max |x-x'| |y-y'| / (2*ℓ*Real.sqrt ℓ) := by
  rw [ridgeWhitening_eq_fromBlocks Sxx Syy hSxx hSyy (hℓ.trans_le hx) (hℓ.trans_le hy),
    ridgeWhitening_eq_fromBlocks Sxx Syy hSxx hSyy (hℓ.trans_le hx') (hℓ.trans_le hy')]
  have hsub (A A' : X) (D D' : Y) :
      fromBlocks A 0 0 D - fromBlocks A' 0 0 D' = fromBlocks (A-A') 0 0 (D-D') := by
    ext (i|i) (j|j) <;> simp
  rw [hsub]
  apply blockDiag_norm_le
  · exact (shiftedInverseSqrt_sub_norm_le Sxx hSxx hℓ hx hx').trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (shiftedInverseSqrt_sub_norm_le Syy hSyy hℓ hy hy').trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

end Papers.arxiv_2612_50207
