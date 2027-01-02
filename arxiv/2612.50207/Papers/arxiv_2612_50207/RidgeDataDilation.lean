/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.RidgeWhiteningBounds
public import Papers.arxiv_2612_50207.ShiftedInverseSqrt
import Mathlib.Tactic

/-! # Rectangular ridge whitening by symmetric dilation -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {r p : ℕ}
local notation "I" => Fin r ⊕ Fin p
local notation "Rect" => Matrix (Fin r) (Fin p) ℝ

/-- Symmetric dilation, with the rectangular matrix in its upper right block. -/
def ridgeDataDilation (W : Rect) : Matrix I I ℝ :=
  fromBlocks 0 W Wᵀ 0

/-- Right whitening of a rectangular data matrix by its penalized Gram matrix. -/
noncomputable def ridgeDataWhitening (W : Rect) (l : ℝ) : Rect :=
  W * CFC.sqrt ((Wᵀ * W + l • 1)⁻¹)

theorem ridgeDataDilation_isHermitian (W : Rect) : (ridgeDataDilation W).IsHermitian := by
  exact IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero

/-- The scalar ridge function on the dilation whitens each singular value. -/
theorem ridgeDataDilation_cfc (W : Rect) {l : ℝ} (hl : 0 < l) :
    cfc (fun a : ℝ ↦ a / Real.sqrt (a^2 + l)) (ridgeDataDilation W) =
      ridgeDataDilation (ridgeDataWhitening W l) := by
  let D := ridgeDataDilation W
  let f := fun a : ℝ ↦ a / Real.sqrt (a^2 + l)
  let g := fun a : ℝ ↦ (Real.sqrt (a + l))⁻¹
  have hD : IsSelfAdjoint D := ridgeDataDilation_isHermitian W
  have hsq : (D^2).PosSemidef := by
    simpa only [pow_two, (show Dᴴ = D from hD)] using posSemidef_conjTranspose_mul_self D
  have hcont : Continuous (fun a : ℝ ↦ g (a^2)) := by
    apply Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_id.pow 2 |>.add continuous_const))
    intro a
    exact (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg a) hl)).ne'
  have hg : ContinuousOn g ((fun a : ℝ ↦ a^2) '' spectrum ℝ D) := by
    apply ((Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousOn).inv₀
    rintro _ ⟨a, _, rfl⟩
    exact (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg a) hl)).ne'
  have hfunc : cfc f D = D * CFC.sqrt ((D^2 + l • 1)⁻¹) := by
    change cfc (fun a : ℝ ↦ a * g (a^2)) D = _
    rw [cfc_mul (fun a : ℝ ↦ a) (fun a ↦ g (a^2)) D continuous_id.continuousOn
      hcont.continuousOn, cfc_id' ℝ D hD, cfc_comp_pow g 2 D hg hD,
      shifted_invSqrt_eq_cfc (D^2) hsq hl]
  have hsplit : D^2 + l • 1 = ridgeMatrix (W * Wᵀ) (Wᵀ * W) l l := by
    dsimp only [D, ridgeDataDilation, ridgeMatrix]
    rw [pow_two, fromBlocks_multiply]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  have hr : (Wᵀ * W).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self W
  have hc : (W * Wᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose W
  have hwhite := ridgeWhitening_eq_fromBlocks _ _ hc hr hl hl
  change CFC.sqrt _ = _ at hwhite
  rw [hsplit, hwhite] at hfunc
  let M := cfc f D
  have hM : M.IsHermitian := cfc_predicate f D
  have entries : M = fromBlocks 0 (ridgeDataWhitening W l)
      (Wᵀ * CFC.sqrt ((W*Wᵀ + l • 1)⁻¹)) 0 := by
    simpa [M, D, ridgeDataDilation, ridgeDataWhitening, fromBlocks_multiply] using hfunc
  change M = _
  ext (i|i) (j|j)
  · simp [entries, ridgeDataDilation]
  · simp [entries, ridgeDataDilation]
  · have hsym := hM.apply (Sum.inl j) (Sum.inr i)
    simpa [entries, ridgeDataDilation] using hsym
  · simp [entries, ridgeDataDilation]

end Papers.arxiv_2612_50207
