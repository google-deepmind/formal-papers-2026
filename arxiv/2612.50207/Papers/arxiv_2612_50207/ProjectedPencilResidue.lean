/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.FittedSignalProjection
public import Papers.arxiv_2612_50207.SimpleLeadingDirection
import Mathlib.Tactic

/-! # The projected residue at an isolated leading ridge root -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter Matrix Set WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator Topology

namespace OrderedPencilBasis

variable {d : Type*} [Fintype d] [DecidableEq d] {C B : Matrix d d ℝ}

omit [DecidableEq d] in
private theorem bilinear_outer_sum {N : Type*} [Fintype N]
    (c : N → ℝ) (v : N → d → ℝ) (x y : d → ℝ) :
    x ⬝ᵥ ((∑ j, c j • vecMulVec (v j) (v j)) *ᵥ y) =
      ∑ j, c j * ((x ⬝ᵥ v j) * (y ⬝ᵥ v j)) := by
  simp only [Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, vecMulVec_mulVec,
    dotProduct_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [op_smul_eq_mul, dotProduct_comm (v j) y]

/-- Multiplication by the distance to a simple leading root extracts its
projected eigenvector outer product. The error at an exterior test point is
bounded using the next root and the two inverse-metric quadratic forms. -/
theorem projected_resolvent_residue_bound (F : OrderedPencilBasis C B)
    (k : Fin (Fintype.card d)) {a t : ℝ} (hgap : ∀ j ≠ k, F.root j ≤ a)
    (ha : a < F.root k) (ht : F.root k < t) (x y : d → ℝ) :
    |(t - F.root k) * (x ⬝ᵥ ((t • B - C)⁻¹ *ᵥ y)) - (x ⬝ᵥ F.basis k) * (y ⬝ᵥ F.basis k)| ≤
      ((t - F.root k) / (t - a)) * ((x ⬝ᵥ (B⁻¹ *ᵥ x)) + (y ⬝ᵥ (B⁻¹ *ᵥ y))) / 2 := by
  classical
  let M := (t - F.root k) / (t-a)
  let v (j) := (x ⬝ᵥ F.basis j) * (y ⬝ᵥ F.basis j)
  let c (j) := if j = k then 0 else (t - F.root k) / (t - F.root j)
  have hr (j) : F.root j < t := by
    by_cases h : j = k
    · simpa only [h] using ht
    · exact (hgap j h).trans_lt (ha.trans ht)
  have hM : 0 ≤ M := div_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr (ha.trans ht).le)
  have hc (j) : 0 ≤ c j ∧ c j ≤ M := by
    by_cases h : j = k
    · simpa only [c, ite_eq_left h, le_refl, true_and] using hM
    · rw [show c j = _ from ite_eq_right h]
      exact ⟨div_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr (hr j).le),
        div_le_div_of_nonneg_left (sub_nonneg.mpr ht.le) (sub_pos.mpr (ha.trans ht))
          (sub_le_sub_left (hgap j h) _)⟩
  have hsum : (t - F.root k) * (x ⬝ᵥ ((t • B - C)⁻¹ *ᵥ y)) - v k =
      ∑ j, c j * v j := by
    rw [F.shifted_inverse_eq_sum (fun j ↦ (hr j).ne'), bilinear_outer_sum, Finset.mul_sum]
    have oneTerm : v k = ∑ j, if j = k then v j else 0 := by simp
    rw [oneTerm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = k
    · subst j
      simp [c, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr ht).ne',
        v]
    · simp only [c, ite_eq_right h, sub_zero, div_eq_mul_inv, mul_assoc, v]
  have diag (z : d → ℝ) : z ⬝ᵥ (B⁻¹ *ᵥ z) = ∑ j, (z ⬝ᵥ F.basis j)^2 := by
    rw [F.metric_inverse_eq_sum]
    simpa only [one_smul, one_mul, sq] using bilinear_outer_sum (fun _ ↦ 1) F.basis z z
  change |(t - F.root k) * _ - v k| ≤ M * _ / 2
  rw [hsum, diag x, diag y, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (hc j).1]
  have hxy : |v j| ≤ ((x ⬝ᵥ F.basis j)^2 + (y ⬝ᵥ F.basis j)^2) / 2 := by
    rw [show |v j| = |x ⬝ᵥ F.basis j| * |y ⬝ᵥ F.basis j| from abs_mul _ _]
    nlinarith only [sq_nonneg (|x ⬝ᵥ F.basis j| - |y ⬝ᵥ F.basis j|),
      sq_abs (x ⬝ᵥ F.basis j), sq_abs (y ⬝ᵥ F.basis j)]
  exact ((mul_le_mul_of_nonneg_right (hc j).2 (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hxy hM)).trans_eq (by ring)

/-- The real exterior residue of each projected resolvent entry is the
corresponding product of coordinates of the metric-normalized leading vector. -/
theorem tendsto_projected_resolvent_residue (F : OrderedPencilBasis C B)
    (k : Fin (Fintype.card d)) {a : ℝ} (hgap : ∀ j ≠ k, F.root j ≤ a)
    (ha : a < F.root k) (x y : d → ℝ) :
    Tendsto (fun t : ℝ ↦ (t - F.root k) * (x ⬝ᵥ ((t • B - C)⁻¹ *ᵥ y)))
      (𝓝[>] (F.root k)) (𝓝 ((x ⬝ᵥ F.basis k) * (y ⬝ᵥ F.basis k))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K := ((x ⬝ᵥ (B⁻¹ *ᵥ x)) + (y ⬝ᵥ (B⁻¹ *ᵥ y))) / 2
  have hlim : Tendsto (fun t : ℝ ↦ (t - F.root k)/(t-a) * K) (𝓝[>] (F.root k)) (𝓝 0) := by
    simpa only [id_eq, Pi.div_apply, sub_self, zero_div, zero_mul] using
      (((tendsto_id.sub_const (F.root k)).div (tendsto_id.sub_const a)
        (sub_ne_zero.mpr ha.ne')).mul_const K).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlim.eventually_lt_const hε] with t ht he
  rw [Real.dist_eq]
  exact (F.projected_resolvent_residue_bound k hgap ha ht x y).trans_lt
    (by simpa only [K, mul_div_assoc] using he)

end OrderedPencilBasis

variable {p q n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
local notation "I" => Fin p ⊕ Fin q

/-- For a ridge CCA pencil, the error of each entry of the signal Schur inverse
after rescaling is uniform in the sample size. The two test directions are
unit columns of the orthogonal frame, and the smaller ridge penalty bounds
the inverse metric. This statement applies to every normalized leading fit. -/
theorem empirical_projected_resolvent_residue_bound (Z : Matrix (Fin n) I ℝ)
    (U : Matrix I I ℝ) (e : Fin 2 ⊕ κ ≃ I) (hU : Uᵀ * U = 1)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {dim : 2 ≤ Fintype.card I} {w : I → ℝ}
    (hw : IsNormalizedLeadingRidgeDirection (empiricalGram Z) dim (x,y) w)
    {a t : ℝ} (h₂ : selectedRidgeRoot x y ((1 : Fin 2).castLE dim) (empiricalGram Z) ≤ a)
    (ha : a < selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram Z))
    (ht : selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram Z) < t)
    (i j : Fin 2) :
    let s := selectedRidgeRoot x y ((0 : Fin 2).castLE dim) (empiricalGram Z)
    let R := (signalSchurComplement (empiricalShiftedBlocks Z x y t U e))⁻¹
    let l := fun k : Fin 2 ↦ (Uᵀ *ᵥ w) (e (Sum.inl k))
    |(t-s) * R i j - l i * l j| ≤ ((t-s)/(t-a)) * (1/min x y) := by
  intro s R l
  let S := empiricalGram Z
  let B := ridgeMatrix S.toBlocks₁₁ S.toBlocks₂₂ x y
  let C := ridgeCrossMatrix S
  let H := t • B - C
  let f := (0 : Fin 2).castLE dim
  let f₂ := (1 : Fin 2).castLE dim
  let z (m : Fin 2) := U.col (e (Sum.inl m))
  have hS := empiricalGram_posSemidef Z
  obtain ⟨F, hr, _⟩ := selectedRidgeBasis_spec S hS hx hy
  have hs : F.root f = s := hr f
  have hs₂ : F.root f₂ ≤ a := (hr f₂).trans_le h₂
  have hg : F.root f₂ < F.root f := hs₂.trans_lt (ha.trans_eq hs.symm)
  have he : C *ᵥ w = F.root f • (B *ᵥ w) := hs.symm ▸ hw.2
  have hne : w ≠ 0 := by
    intro h
    have hn := hw.1
    rw [h] at hn
    simp at hn
  obtain ⟨r,_,hrw⟩ := F.exists_nonzero_smul_leading_of_eigen dim hg w hne he
  have hrsq : r * r = 1 := by
    have hn := hw.1
    rw [hrw, mulVec_smul, dotProduct_smul, smul_dotProduct, F.orth, ite_eq_left rfl] at hn
    simpa only [smul_eq_mul, mul_one] using hn
  have hprod : l i * l j = (z i ⬝ᵥ F.basis f) * (z j ⬝ᵥ F.basis f) := by
    change (z i ⬝ᵥ w) * (z j ⬝ᵥ w) = _
    rw [hrw, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    linear_combination (z i ⬝ᵥ F.basis f) * (z j ⬝ᵥ F.basis f) * hrsq
  have hH : H.PosDef := F.exterior_shift_posDef (by omega) (hs.trans_lt ht)
  have hU' := mul_eq_one_comm.mp hU
  have hinj : Function.Injective U.mulVec := by
    intro v w heq
    simpa only [mulVec_mulVec, hU, one_mulVec] using congrArg Uᵀ.mulVec heq
  have hpos : (Uᵀ * H * U).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul_mul_same hinj
  have hblock := signal_inverse_block_eq_schur_inverse _ (hpos.submatrix e.injective)
  have hrot : (Uᵀ * H * U)⁻¹ = Uᵀ * H⁻¹ * U := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv hU, inv_eq_left_inv hU',
      Matrix.mul_assoc]
  have hentry : R i j = z i ⬝ᵥ (H⁻¹ *ᵥ z j) := by
    change ((signalSchurComplement ((Uᵀ * H * U).submatrix e e))⁻¹) i j = _
    rw [← hblock, inv_submatrix_equiv, hrot, Matrix.mul_assoc]
    rfl
  have hnorm : ‖B⁻¹‖ ≤ 1/min x y :=
    (posDef_and_inverse_norm_of_lower_bound B (lt_min hx hy)
      (ridgeMatrix_lower_bound _ _ (hS.submatrix Sum.inl) (hS.submatrix Sum.inr)
        (min_le_left x y) (min_le_right x y))).2
  have hquad (m : Fin 2) : z m ⬝ᵥ (B⁻¹ *ᵥ z m) ≤ 1/min x y := by
    have hz : z m ⬝ᵥ z m = 1 := by
      change (Uᵀ * U) (e (Sum.inl m)) (e (Sum.inl m)) = 1
      rw [hU, one_apply_eq]
    have hu : ‖toLp 2 (z m)‖ = 1 := by
      rw [dot_self_eq_normSq] at hz
      nlinarith only [hz, norm_nonneg (toLp 2 (z m))]
    let v := toLp 2 (z m)
    calc
      z m ⬝ᵥ (B⁻¹ *ᵥ z m) = inner ℝ v (toEuclideanCLM (𝕜 := ℝ) B⁻¹ v) :=
        (inner_toEuclideanCLM B⁻¹ v v).symm
      _ ≤ ‖v‖ * ‖toEuclideanCLM (𝕜 := ℝ) B⁻¹ v‖ := real_inner_le_norm _ _
      _ ≤ 1/min x y := by
        rw [show ‖v‖ = 1 from hu, one_mul]
        have h := (toEuclideanCLM (𝕜 := ℝ) B⁻¹).le_opNorm v
        rw [show ‖v‖ = 1 from hu, mul_one, l2_opNorm_toEuclideanCLM] at h
        exact h.trans hnorm
  have hgap (j) (hj : j ≠ f) : F.root j ≤ a := by
    apply (F.decreasing (show f₂ ≤ j from ?_)).trans hs₂
    change 1 ≤ j.val
    by_contra! h
    exact hj (Fin.ext (by change j.val = 0; omega))
  have hb := F.projected_resolvent_residue_bound f hgap (ha.trans_eq hs.symm) (hs.trans_lt ht)
    (z i) (z j)
  rw [hs] at hb
  rw [hentry, hprod]
  apply hb.trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hquad i, hquad j])
    (div_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr (ha.trans ht).le))

end Papers.arxiv_2612_50207
