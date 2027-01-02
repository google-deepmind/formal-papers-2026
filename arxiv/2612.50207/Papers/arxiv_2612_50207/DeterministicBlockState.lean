/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeterministicBlockAlgebra
import Mathlib.Tactic

/-! # The limiting normalized trace on the deterministic blocks -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Matrix
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The two sample coordinates have unit multiplicity and the feature coordinates
have limiting multiplicities g and k relative to the sample size. -/
noncomputable def noiseBlockLimitTrace (g k : ℝ) (a : NoiseBlock 𝕜) : 𝕜 :=
  (a.1.trace + (g : 𝕜) * a.2.1 + (k : 𝕜) * a.2.2) / (2 + (g : 𝕜) + (k : 𝕜))

private theorem block_normalizer_pos {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    0 < (2 + (g : 𝕜) + (k : 𝕜) : 𝕜) :=
  add_pos (add_pos (by norm_num) (RCLike.ofReal_pos.mpr hg)) (RCLike.ofReal_pos.mpr hk)

/-- The limiting trace is normalized at the identity. -/
theorem noiseBlockLimitTrace_one {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    noiseBlockLimitTrace g k (1 : NoiseBlock 𝕜) = 1 := by
  change ((1 : Matrix (Fin 2) (Fin 2) 𝕜).trace + (g : 𝕜) * 1 + (k : 𝕜) * 1) / _ = 1
  simpa using div_self (block_normalizer_pos (𝕜 := 𝕜) hg hk).ne'

/-- The limit is a linear functional on the entire block algebra. -/
noncomputable def noiseBlockLimitTraceLinear (g k : ℝ) : NoiseBlock 𝕜 →ₗ[𝕜] 𝕜 where
  toFun := noiseBlockLimitTrace g k
  map_add' a b := by
    simp [noiseBlockLimitTrace, Matrix.trace_add]
    ring
  map_smul' t a := by
    simp [noiseBlockLimitTrace, Matrix.trace_smul]
    ring

/-- Cyclicity holds for every pair of deterministic blocks. -/
theorem noiseBlockLimitTrace_mul_comm (g k : ℝ) (a b : NoiseBlock 𝕜) :
    noiseBlockLimitTrace g k (a*b) = noiseBlockLimitTrace g k (b*a) := by
  change ((a.1*b.1).trace + (g : 𝕜)*(a.2.1*b.2.1) + (k : 𝕜)*(a.2.2*b.2.2)) / _ = _
  rw [Matrix.trace_mul_comm a.1 b.1, mul_comm a.2.1 b.2.1, mul_comm a.2.2 b.2.2]
  rfl

/-- The limiting trace takes nonnegative real values on squares. -/
theorem noiseBlockLimitTrace_star_mul_self_nonneg {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (a : NoiseBlock 𝕜) : 0 ≤ noiseBlockLimitTrace g k (star a * a) := by
  change 0 ≤ ((a.1ᴴ*a.1).trace + (g:𝕜)*(star a.2.1*a.2.1) + (k:𝕜)*(star a.2.2*a.2.2)) / _
  rw [div_eq_mul_inv]
  exact mul_nonneg (add_nonneg (add_nonneg (posSemidef_conjTranspose_mul_self a.1).trace_nonneg
    (mul_nonneg (RCLike.ofReal_nonneg.mpr hg.le) (star_mul_self_nonneg _)))
    (mul_nonneg (RCLike.ofReal_nonneg.mpr hk.le) (star_mul_self_nonneg _)))
    (RCLike.inv_pos_of_pos (block_normalizer_pos hg hk)).le

/-- Positive limiting aspect ratios give a faithful trace, including on both
feature summands. -/
theorem noiseBlockLimitTrace_star_mul_self_eq_zero_iff {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (a : NoiseBlock 𝕜) : noiseBlockLimitTrace g k (star a * a) = 0 ↔ a = 0 := by
  constructor
  · intro h
    change ((a.1ᴴ*a.1).trace + (g:𝕜)*(star a.2.1*a.2.1) + (k:𝕜)*(star a.2.2*a.2.2)) / _ = 0 at h
    have hn := (div_eq_zero_iff.mp h).resolve_right (block_normalizer_pos hg hk).ne'
    have hA := (posSemidef_conjTranspose_mul_self a.1).trace_nonneg
    have hg' : 0 < (g : 𝕜) := RCLike.ofReal_pos.mpr hg
    have hk' : 0 < (k : 𝕜) := RCLike.ofReal_pos.mpr hk
    have hX := mul_nonneg hg'.le (star_mul_self_nonneg a.2.1)
    have hY := mul_nonneg hk'.le (star_mul_self_nonneg a.2.2)
    obtain ⟨hAX,hY₀⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg hA hX) hY).mp hn
    obtain ⟨hA₀,hX₀⟩ := (add_eq_zero_iff_of_nonneg hA hX).mp hAX
    exact Prod.ext (trace_conjTranspose_mul_self_eq_zero_iff.mp hA₀) (Prod.ext
      (by simpa using (mul_eq_zero.mp hX₀).resolve_left hg'.ne')
      (by simpa using (mul_eq_zero.mp hY₀).resolve_left hk'.ne'))
  · rintro rfl
    simp [noiseBlockLimitTrace]

open scoped MatrixOrder in
/-- The limiting trace is positive in the product of the matrix and scalar orders. -/
theorem noiseBlockLimitTrace_nonneg {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (a : NoiseBlock 𝕜) (ha : 0 ≤ a) : 0 ≤ noiseBlockLimitTrace g k a := by
  unfold noiseBlockLimitTrace
  rw [div_eq_mul_inv]
  exact mul_nonneg (add_nonneg (add_nonneg (Matrix.nonneg_iff_posSemidef.mp ha.1).trace_nonneg
    (mul_nonneg (RCLike.ofReal_nonneg.mpr hg.le) ha.2.1))
    (mul_nonneg (RCLike.ofReal_nonneg.mpr hk.le) ha.2.2))
    (RCLike.inv_pos_of_pos (block_normalizer_pos hg hk)).le

open scoped MatrixOrder in
/-- A positive block has zero limiting trace exactly when the block itself is zero.
The matrix summand carries the Löwner order. -/
theorem noiseBlockLimitTrace_eq_zero_iff_of_nonneg {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (a : NoiseBlock 𝕜) (ha : 0 ≤ a) : noiseBlockLimitTrace g k a = 0 ↔ a = 0 := by
  have hA : a.1.PosSemidef := Matrix.nonneg_iff_posSemidef.mp ha.1
  have hg' : 0 < (g : 𝕜) := RCLike.ofReal_pos.mpr hg
  have hk' : 0 < (k : 𝕜) := RCLike.ofReal_pos.mpr hk
  have hX := mul_nonneg hg'.le ha.2.1
  have hY := mul_nonneg hk'.le ha.2.2
  constructor
  · intro h
    have hn := (div_eq_zero_iff.mp h).resolve_right (block_normalizer_pos hg hk).ne'
    obtain ⟨hAX,hY₀⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg hA.trace_nonneg hX) hY).mp hn
    obtain ⟨hA₀,hX₀⟩ := (add_eq_zero_iff_of_nonneg hA.trace_nonneg hX).mp hAX
    exact Prod.ext (hA.trace_eq_zero_iff.mp hA₀) (Prod.ext
      ((mul_eq_zero.mp hX₀).resolve_left hg'.ne') ((mul_eq_zero.mp hY₀).resolve_left hk'.ne'))
  · rintro rfl
    simp [noiseBlockLimitTrace]

end Papers.arxiv_2612_50207.SphericalDesign
