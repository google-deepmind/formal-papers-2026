/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.DeterministicBlockNorm
public import Papers.arxiv_2612_50207.DeterministicBlockState
import Mathlib.Tactic

/-! # Strong convergence of the deterministic blocks in the Gaussian noise pencil -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The ordinary trace counts one copy of the two-by-two matrix per sample
coordinate and one copy of each scalar per feature coordinate. -/
theorem noiseBlockMatrix_trace (m p q : ℕ) (a : NoiseBlock 𝕜) :
    (noiseBlockMatrix m p q a).trace = m * a.1.trace + p * a.2.1 + q * a.2.2 := by
  classical
  simp [noiseBlockMatrix, Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.fromBlocks, smul_eq_mul]
  ring

private theorem dim_pos_eventually (d : ℕ → ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hd : Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 γ)) :
    ∀ᶠ n in atTop, 0 < d n := by
  filter_upwards [hd.eventually_const_lt hγ] with n hn
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at hn

private theorem dim_ratio_cast (d : ℕ → ℕ) {a : ℝ}
    (h : Tendsto (fun n ↦ (d n : ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (d n : 𝕜)/n) atTop (𝓝 (a : 𝕜)) := by
  simpa only [Function.comp_def, RCLike.ofReal_div, RCLike.ofReal_natCast] using
    ((RCLike.continuous_ofReal (K := 𝕜)).tendsto a).comp h

/-- The normalized GOE has dimension 2m+p+q. The factor for its rectangular
corners tends to the same value when the independent rows are sample contrasts. -/
theorem noiseCornerScale_tendsto (p q : ℕ → ℕ) {g k : ℝ}
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) :
    Tendsto (fun n ↦ Real.sqrt ((bulkRowCount c n : ℝ) + bulkRowCount c n +
      (p n + (q n : ℝ))) / Real.sqrt n) atTop (𝓝 (Real.sqrt (2+g+k))) := by
  have hm := bulkRowCount_div_tendsto_one c
  have h := ((hm.add hm).add (hp.add hq)).sqrt
  convert h using 1
  · funext n
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    ring
  · ring_nf

/-- Limiting proportion of feature coordinates in the padded GOE matrix.
It is strictly positive under the proportional dimension assumptions. -/
theorem noiseFeatureFraction_tendsto (p q : ℕ → ℕ) {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool) :
    0 < (g+k)/(2+g+k) ∧ Tendsto (fun n ↦ ((p n : ℝ) + q n) /
      ((bulkRowCount c n : ℝ) + bulkRowCount c n + (p n + (q n : ℝ))))
      atTop (𝓝 ((g+k)/(2+g+k))) := by
  have hm := bulkRowCount_div_tendsto_one c
  have hd : 1+1+(g+k) ≠ 0 := by positivity
  have h := (hp.add hq).div ((hm.add hm).add (hp.add hq)) hd
  rw [show 1+1+(g+k) = 2+g+k by ring] at h
  refine ⟨by positivity, h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Pi.div_apply, ← add_div, div_div_div_cancel_right₀ hn']

/-- Normalized trace and operator norm converge jointly on the deterministic
block algebra. The block element may depend on n and converge in norm. -/
theorem noiseBlockMatrix_strong_convergence (m p q : ℕ → ℕ) {g k : ℝ}
    (hg : 0 < g) (hk : 0 < k)
    (hm : Tendsto (fun n ↦ (m n : ℝ)/n) atTop (𝓝 1))
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k))
    {a : ℕ → NoiseBlock 𝕜} {b : NoiseBlock 𝕜} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n ↦ (noiseBlockMatrix (m n) (p n) (q n) (a n)).trace /
      ((m n : 𝕜) + m n + (p n + (q n : 𝕜)))) atTop (𝓝 (noiseBlockLimitTrace g k b)) ∧
    Tendsto (fun n ↦ ‖noiseBlockMatrix (m n) (p n) (q n) (a n)‖) atTop (𝓝 ‖b‖) := by
  have hM : Tendsto (fun n ↦ (m n : 𝕜)/n) atTop (𝓝 1) := by
    simpa only [RCLike.ofReal_one] using (dim_ratio_cast (𝕜 := 𝕜) m hm)
  have hP := dim_ratio_cast (𝕜 := 𝕜) p hp
  have hQ := dim_ratio_cast (𝕜 := 𝕜) q hq
  have hA : Tendsto (fun n ↦ (a n).1.trace) atTop (𝓝 b.1.trace) := by
    exact ((continuous_fst.matrix_trace).tendsto b).comp ha
  have hx : Tendsto (fun n ↦ (a n).2.1) atTop (𝓝 b.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto b).comp ha
  have hy : Tendsto (fun n ↦ (a n).2.2) atTop (𝓝 b.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto b).comp ha
  have hden : (1:𝕜)+1+((g:𝕜)+k) ≠ 0 := by
    have hpos : 0 < 1+1+(g+k) := by linarith
    simpa only [RCLike.ofReal_add, RCLike.ofReal_one] using
      (RCLike.ofReal_ne_zero.mpr hpos.ne' : ((1+1+(g+k):ℝ):𝕜) ≠ 0)
  constructor
  · have h := (((hM.mul hA).add (hP.mul hx)).add (hQ.mul hy)).div
      ((hM.add hM).add (hP.add hQ)) hden
    rw [one_mul, show (1:𝕜)+1+((g:𝕜)+k) = 2+(g:𝕜)+k by ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hne : (n:𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Pi.div_apply, noiseBlockMatrix_trace, div_mul_eq_mul_div, ← add_div,
      div_div_div_cancel_right₀ hne]
  · apply ha.norm.congr'
    filter_upwards [dim_pos_eventually m zero_lt_one hm, dim_pos_eventually p hg hp,
      dim_pos_eventually q hk hq] with n hm' hp' hq'
    exact (noiseBlockMatrix_norm (m n) (p n) (q n) hm' hp' hq' (a n)).symm

private theorem polynomial_tendsto {ι : Type*} {a : ℕ → ι → NoiseBlock 𝕜}
    {b : ι → NoiseBlock 𝕜} (ha : ∀ i, Tendsto (fun n ↦ a n i) atTop (𝓝 (b i)))
    (P : FreeAlgebra 𝕜 ι) :
    Tendsto (fun n ↦ FreeAlgebra.lift 𝕜 (a n) P) atTop (𝓝 (FreeAlgebra.lift 𝕜 b P)) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 i => simpa using ha i
  | mul u v hu hv => simpa only [map_mul] using hu.mul hv
  | add u v hu hv => simpa only [map_add] using hu.add hv

/-- Converging scalar coefficients or block generators may be included in
the polynomial. Each polynomial is fixed as the dimensions grow. -/
theorem noiseBlockPolynomial_strong_convergence_of_tendsto (p q : ℕ → ℕ) {g k : ℝ}
    (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool)
    {ι : Type*} {a : ℕ → ι → NoiseBlock 𝕜} {b : ι → NoiseBlock 𝕜}
    (ha : ∀ i, Tendsto (fun n ↦ a n i) atTop (𝓝 (b i))) (P : FreeAlgebra 𝕜 ι) :
    let m := bulkRowCount c
    let A (n : ℕ) := FreeAlgebra.lift 𝕜
      (fun i ↦ noiseBlockMatrix (m n) (p n) (q n) (a n i)) P
    Tendsto (fun n ↦ (A n).trace / ((m n : 𝕜) + m n + (p n + (q n : 𝕜))))
      atTop (𝓝 (noiseBlockLimitTrace g k (FreeAlgebra.lift 𝕜 b P))) ∧
    Tendsto (fun n ↦ ‖A n‖) atTop (𝓝 ‖FreeAlgebra.lift 𝕜 b P‖) := by
  dsimp only
  simpa only [noiseBlockMatrix_polynomial] using
    (noiseBlockMatrix_strong_convergence (bulkRowCount c) p q hg hk
      (bulkRowCount_div_tendsto_one c) hp hq (polynomial_tendsto ha P))

/-- Strong convergence of every noncommutative polynomial in the four
projections, the sample-coordinate isometry and its adjoint. The result
holds for complex coefficients and for both choices of Gaussian rows. -/
theorem noiseBlockPolynomial_strong_convergence (p q : ℕ → ℕ) {g k : ℝ}
    (hg : 0 < g) (hk : 0 < k)
    (hp : Tendsto (fun n ↦ (p n : ℝ)/n) atTop (𝓝 g))
    (hq : Tendsto (fun n ↦ (q n : ℝ)/n) atTop (𝓝 k)) (c : Bool)
    (P : FreeAlgebra 𝕜 NoiseBlockGenerator) :
    let b := FreeAlgebra.lift 𝕜 (noiseBlockGenerator 𝕜) P
    let m := bulkRowCount c
    let A (n : ℕ) := FreeAlgebra.lift 𝕜
      (fun i ↦ noiseBlockMatrix (m n) (p n) (q n) (noiseBlockGenerator 𝕜 i)) P
    Tendsto (fun n ↦ (A n).trace / ((m n : 𝕜) + m n + (p n + (q n : 𝕜))))
      atTop (𝓝 (noiseBlockLimitTrace g k b)) ∧
    Tendsto (fun n ↦ ‖A n‖) atTop (𝓝 ‖b‖) := by
  exact noiseBlockPolynomial_strong_convergence_of_tendsto (𝕜 := 𝕜) p q hg hk hp hq c
    (a := fun _ ↦ noiseBlockGenerator 𝕜) (b := noiseBlockGenerator 𝕜)
    (fun _ ↦ tendsto_const_nhds) P

end Papers.arxiv_2612_50207.SphericalDesign
