/-
Copyright (c) 2026 Muhammad Nadir Shah Khan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammad Nadir Shah Khan
-/
module

/- Source paper attribution (adapted work):
Adapted from Muhammad Nadir Shah Khan's “A Lean-verified norm limit for a random
principal Fourier submatrix” (CC BY 4.0). The proof code is licensed under Apache 2.0.
Source: https://claude.ai/artifact/CGCA72AQ9DErRmjm2F6Jqw
Source license: https://creativecommons.org/licenses/by/4.0/
-/

public import Papers.fourier_ten_percent.FourierCriticalDensity
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Norm of the sum of two range projections and its principal-compression specialization. -/

namespace Papers.fourier_ten_percent

public noncomputable section

namespace FourierProjectionPair
open ContinuousLinearMap
open scoped InnerProductSpace
variable {E W V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private def join (J : E →L[ℂ] V) (K : W →L[ℂ] V) : WithLp 2 (E × W) →L[ℂ] V :=
  (J.coprod K).comp (WithLp.prodContinuousLinearEquiv 2 ℂ E W).toContinuousLinearMap

omit [CompleteSpace E] [CompleteSpace W] [CompleteSpace V] in
private theorem join_apply (J : E →L[ℂ] V) (K : W →L[ℂ] V) (w : WithLp 2 (E × W)) :
    join J K w = J w.fst + K w.snd := rfl

private theorem join_adjoint (J : E →L[ℂ] V) (K : W →L[ℂ] V) (x : V) :
    adjoint (join J K) x = WithLp.toLp 2 (adjoint J x, adjoint K x) := by
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left, join_apply,inner_add_right, WithLp.prod_inner_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, adjoint_inner_left]

private theorem join_norm_add (J : E →L[ℂ] V) (K : W →L[ℂ] V) :
    ‖J.comp (adjoint J) + K.comp (adjoint K)‖ = ‖join J K‖^2 := by
  have he : J.comp (adjoint J) + K.comp (adjoint K) =
      (join J K).comp (adjoint (join J K)) := by
    ext x
    simp only [add_apply,comp_apply,join_adjoint,join_apply,WithLp.toLp_fst,WithLp.toLp_snd]
  rw [he]
  simpa only [adjoint_adjoint, LinearIsometryEquiv.norm_map, pow_two] using
    norm_adjoint_comp_self (adjoint (join J K))

omit [CompleteSpace E] [InnerProductSpace ℂ W] [CompleteSpace W] in
private theorem inner_align [Nontrivial E] (x : W) (z : E) :
    ∃ y : E, ‖y‖ = ‖x‖ ∧ RCLike.re (inner ℂ y z) = ‖x‖ * ‖z‖ := by
  by_cases hz : z = 0
  · obtain ⟨e,he⟩ := exists_ne (0:E)
    have hne := norm_pos_iff.mpr he
    refine ⟨((‖x‖/‖e‖ : ℝ) : ℂ) • e, ?_, by simp [hz]⟩
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ ‖x‖/‖e‖)]
    exact div_mul_cancel₀ _ hne.ne'
  · have hn := norm_pos_iff.mpr hz
    let c : ℝ := ‖x‖/‖z‖
    have hc : 0 ≤ c := div_nonneg (norm_nonneg _) hn.le
    refine ⟨(c : ℂ) • z, ?_, ?_⟩
    · simp only [norm_smul, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
      exact div_mul_cancel₀ _ hn.ne'
    · rw [inner_smul_left]
      change (starRingEnd ℂ (c : ℂ) * inner ℂ z z).re = _
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      change c * RCLike.re (inner ℂ z z) = _
      rw [inner_self_eq_norm_sq]
      dsimp [c]
      field_simp
      ring

/-- The sum of the range projections of two Hilbert-space isometries with nonzero
domains has norm one plus the norm of their cross Gram operator. -/
theorem norm_rangeProjection_add [Nontrivial E] [Nontrivial W] (J : E →L[ℂ] V) (K : W →L[ℂ] V)
    (hJ : ∀ x, ‖J x‖ = ‖x‖) (hK : ∀ x, ‖K x‖ = ‖x‖) :
    ‖J.comp (adjoint J) + K.comp (adjoint K)‖ = 1 + ‖(adjoint J).comp K‖ := by
  let H := join J K
  let A := (adjoint J).comp K
  rw [join_norm_add]
  change ‖H‖^2 = 1 + ‖A‖
  have hsq (w : WithLp 2 (E × W)) :
      ‖H w‖^2 = ‖w‖^2 + 2*RCLike.re (inner ℂ w.fst (A w.snd)) := by
    rw [show H w = _ from join_apply J K w, @norm_add_sq ℂ, hJ,hK,
      WithLp.prod_norm_sq_eq_of_L2, ← adjoint_inner_right J]
    change _ = ‖w.fst‖^2 + ‖w.snd‖^2 + 2*RCLike.re (inner ℂ w.fst (adjoint J (K w.snd)))
    ring
  apply le_antisymm
  · have hpos : 0 ≤ 1 + ‖A‖ := by positivity
    have hop : ‖H‖ ≤ Real.sqrt (1 + ‖A‖) := by
      apply opNorm_le_bound H (Real.sqrt_nonneg _)
      intro w
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [hsq,mul_pow,Real.sq_sqrt hpos]
      have he := (re_inner_le_norm (𝕜 := ℂ) w.fst (A w.snd)).trans
        (mul_le_mul_of_nonneg_left (A.le_opNorm w.snd) (norm_nonneg _))
      rw [WithLp.prod_norm_sq_eq_of_L2]
      nlinarith only [he,mul_nonneg (norm_nonneg A) (sq_nonneg (‖w.fst‖ - ‖w.snd‖))]
    exact (pow_le_pow_left₀ (norm_nonneg H) hop 2).trans_eq (Real.sq_sqrt hpos)
  · have htest (x : W) (hx : x ≠ 0) : ‖A x‖ ≤ (‖H‖^2 - 1)*‖x‖ := by
      obtain ⟨y,hy,halign⟩ := inner_align x (A x)
      let w := WithLp.toLp 2 (y,x)
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (H.le_opNorm w) 2
      rw [hsq,mul_pow,WithLp.prod_norm_sq_eq_of_L2] at h1
      change ‖y‖ ^ 2 + ‖x‖ ^ 2 + 2 * RCLike.re (inner ℂ y (A x)) ≤
        ‖H‖^2 * (‖y‖^2 + ‖x‖^2) at h1
      rw [hy,halign] at h1
      apply (mul_le_mul_left (norm_pos_iff.mpr hx)).mp
      nlinarith only [h1]
    obtain ⟨x,hx⟩ := exists_ne (0:W)
    have hpos : 0 ≤ ‖H‖^2-1 := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (htest x hx)) (norm_pos_iff.mpr hx)
    have hnorm : ‖A‖ ≤ ‖H‖^2-1 := by
      apply opNorm_le_bound A hpos
      intro v
      by_cases hv : v = 0
      · simp [hv]
      · exact htest v hv
    linarith

/-- Multiplication by the two isometric range inclusions preserves the overlap norm. -/
theorem norm_rangeProjection_comp (J : E →L[ℂ] V) (K : W →L[ℂ] V)
    (hJ : ∀ x, ‖J x‖ = ‖x‖) (hK : ∀ x, ‖K x‖ = ‖x‖) :
    ‖(J.comp (adjoint J)).comp (K.comp (adjoint K))‖ = ‖(adjoint J).comp K‖ := by
  let A := (adjoint J).comp K
  change ‖J.comp (A.comp (adjoint K))‖ = ‖A‖
  calc
    _ = ‖A.comp (adjoint K)‖ := opNorm_ext _ _ (fun v => hJ _)
    _ = ‖adjoint (A.comp (adjoint K))‖ := (LinearIsometryEquiv.norm_map _ _).symm
    _ = ‖K.comp (adjoint A)‖ := by rw [adjoint_comp, adjoint_adjoint]
    _ = ‖adjoint A‖ := opNorm_ext _ _ (fun v => hK _)
    _ = _ := LinearIsometryEquiv.norm_map _ _

/-- The sum of two nonzero orthogonal range projections has norm one plus the product norm. -/
theorem norm_add_eq_one_add_norm_comp [Nontrivial E] [Nontrivial W]
    (J : E →L[ℂ] V) (K : W →L[ℂ] V)
    (hJ : ∀ x, ‖J x‖ = ‖x‖) (hK : ∀ x, ‖K x‖ = ‖x‖) :
    let P := J.comp (adjoint J)
    let Q := K.comp (adjoint K)
    ‖P+Q‖ = 1 + ‖P.comp Q‖ := by
  dsimp only
  rw [norm_rangeProjection_comp J K hJ hK, norm_rangeProjection_add J K hJ hK]

theorem norm_add_orthogonalProjections (S T : Submodule ℂ V)
    [CompleteSpace S] [CompleteSpace T] [Nontrivial S] [Nontrivial T] :
    let P := S.subtypeL.comp S.orthogonalProjectionOnto
    let Q := T.subtypeL.comp T.orthogonalProjectionOnto
    ‖P+Q‖ = 1 + ‖P.comp Q‖ := by
  simpa only [Submodule.adjoint_subtypeL] using
    norm_add_eq_one_add_norm_comp S.subtypeL T.subtypeL (fun _ => rfl) (fun _ => rfl)

end FourierProjectionPair

namespace RandomDenseCompression
open Matrix ContinuousLinearMap
open scoped Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a nonempty selector the Euclidean norm of the sum of its two coordinate projections
is exactly one plus the operator norm of the actual principal submatrix, at every finite order. -/
theorem principalNorm_projection_sum (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (s : Finset ι) (hs : s.Nonempty) :
    ‖coordP s + Fᴴ * coordP s * F‖ = 1 + principalNorm F s := by
  letI : Nonempty s := ⟨⟨_,hs.choose_spec⟩⟩
  let C := coordJ s
  let J := Fᴴ * C
  have hJ (x : EuclideanSpace ℂ s) : ‖rectMap J x‖ = ‖x‖ := by
    rw [show rectMap J = _ from rectMap_mul Fᴴ C]
    change ‖rectMap Fᴴ (rectMap C x)‖ = _
    rw [norm_unitary_apply Fᴴ (Unitary.star_mem hF)]
    exact coord_rectMap_isometry s x
  have hC (x : EuclideanSpace ℂ s) : ‖rectMap C x‖ = ‖x‖ := coord_rectMap_isometry s x
  have h := FourierProjectionPair.norm_rangeProjection_add (rectMap J) (rectMap C) hJ hC
  rw [← rectMap_star, ← rectMap_star, ← rectMap_mul, ← rectMap_mul, ← rectMap_mul] at h
  have hgram : J * Jᴴ = Fᴴ * coordP s * F := by simp [J,C,coordP,Matrix.mul_assoc]
  have hover : Jᴴ * C = F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι) := by
    rw [principal_eq]; simp [J,C,Matrix.mul_assoc]
  rw [hgram,hover] at h
  change ‖rectMap (Fᴴ * coordP s * F) + rectMap (coordP s)‖ = _ at h
  unfold principalNorm
  simp only [Matrix.cstar_norm_def, map_add, ← matrix_square_rect_eq]
  rwa [add_comm] at h

/-- The ambient product of the two projections has the same Euclidean norm as the actual
principal submatrix, including the empty selector. -/
theorem principalNorm_projection_product (F : Matrix ι ι ℂ) (hF : F ∈ unitary (Matrix ι ι ℂ))
    (s : Finset ι) : ‖coordP s * (Fᴴ * coordP s * F)‖ = principalNorm F s := by
  let C := coordJ s
  let J := Fᴴ * C
  have hJ (x : EuclideanSpace ℂ s) : ‖rectMap J x‖ = ‖x‖ := by
    rw [show rectMap J = _ from rectMap_mul Fᴴ C]
    change ‖rectMap Fᴴ (rectMap C x)‖ = _
    rw [norm_unitary_apply Fᴴ (Unitary.star_mem hF)]
    exact coord_rectMap_isometry s x
  have hC (x : EuclideanSpace ℂ s) : ‖rectMap C x‖ = ‖x‖ := coord_rectMap_isometry s x
  have h := FourierProjectionPair.norm_rangeProjection_comp (rectMap C) (rectMap J) hC hJ
  rw [← rectMap_star, ← rectMap_star, ← rectMap_mul, ← rectMap_mul, ← rectMap_mul,
      ← rectMap_mul] at h
  have hgram : J * Jᴴ = Fᴴ * coordP s * F := by simp [J,C,coordP,Matrix.mul_assoc]
  have hover : Cᴴ * J = (F.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι))ᴴ := by
    rw [principal_eq]; simp [J,C,Matrix.mul_assoc]
  rw [hgram,hover,rectMap_star,LinearIsometryEquiv.norm_map] at h
  unfold principalNorm
  simp only [Matrix.cstar_norm_def, ← matrix_square_rect_eq]
  exact h

theorem fourier_principal_projection_sum (N : ℕ) [NeZero N] (s : Finset (ZMod N))
    (hs : s.Nonempty) :
    ‖coordP s + (fourierMatrix N)ᴴ * coordP s * fourierMatrix N‖ =
      1 + principalNorm (fourierMatrix N) s :=
  principalNorm_projection_sum _ (fourierMatrix_unitary N) s hs

end RandomDenseCompression

end

end Papers.fourier_ten_percent
