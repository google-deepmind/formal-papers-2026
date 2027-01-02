/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.ScoreCovarianceNorm
public import Papers.arxiv_2612_50207.GaussianProductChange
import Mathlib.Tactic

/-! # Gaussian score moments for two fixed coefficient pairs (Appendix B.1) -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {p q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin p)
local notation "Y" => EuclideanSpace ℝ (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "E" => EuclideanSpace ℝ I

/-- A product of two entries of the score vector on one fresh observation.
The diagonal entries are the squared scores; the off-diagonal is their product. -/
noncomputable def scoreMomentEntry (a : X) (b : Y) (j k : Fin 2) (z : E) : ℝ :=
  let s := scoreMap (ofLp a) (ofLp b) *ᵥ ofLp z
  s j * s k

private noncomputable abbrev rowDirection (a : X) (b : Y) (j : Fin 2) : E :=
  toLp 2 (scoreMap (ofLp a) (ofLp b) j)

private theorem scoreMomentEntry_eq (a : X) (b : Y) (j k : Fin 2) (z : E) :
    scoreMomentEntry a b j k z = ⟪rowDirection a b j, z⟫ * ⟪rowDirection a b k, z⟫ := by
  simp [scoreMomentEntry, rowDirection, mulVec, dotProduct, PiLp.inner_apply,
    RCLike.inner_apply, mul_comm]

private theorem rowDirection_neg (a : X) (b : Y) (j : Fin 2) :
    rowDirection (-a) (-b) j = -rowDirection a b j := by
  ext i
  fin_cases j <;> cases i <;> simp [rowDirection, scoreMap]

/-- The three statistics used in the deletion argument are invariant under joint sign changes. -/
theorem scoreMomentEntry_neg_neg (a : X) (b : Y) (j k : Fin 2) (z : E) :
    scoreMomentEntry (-a) (-b) j k z = scoreMomentEntry a b j k z := by
  simp only [scoreMomentEntry_eq, rowDirection_neg, inner_neg_left, neg_mul_neg]

private theorem rowDirection_sub (a a' : X) (b b' : Y) (j : Fin 2) :
    rowDirection a b j - rowDirection a' b' j = rowDirection (a-a') (b-b') j := by
  ext i
  fin_cases j <;> cases i <;> simp [rowDirection, scoreMap]

private theorem norm_rowDirection (a : X) (b : Y) (j : Fin 2) :
    ‖rowDirection a b j‖ = ![‖a‖, ‖b‖] j := by
  fin_cases j
  · change ‖toLp 2 (Sum.elim (ofLp a) (0 : Fin q → ℝ))‖ = ‖a‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa [← dot_self_eq_normSq] using dot_self_eq_normSq (ofLp a)
  · change ‖toLp 2 (Sum.elim (0 : Fin p → ℝ) (ofLp b))‖ = ‖b‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa [← dot_self_eq_normSq] using dot_self_eq_normSq (ofLp b)

private theorem norm_rowDirection_le (a : X) (b : Y) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (j : Fin 2) : ‖rowDirection a b j‖ ≤ 1 := by
  rw [norm_rowDirection]
  fin_cases j
  · exact ha
  · exact hb

private theorem rowDirection_dist (a a' : X) (b b' : Y) (j : Fin 2) :
    ‖rowDirection a b j - rowDirection a' b' j‖ ≤ ‖a-a'‖ + ‖b-b'‖ ∧
    ‖rowDirection a b j - rowDirection a' b' j‖^2 ≤ ‖a-a'‖^2 + ‖b-b'‖^2 := by
  rw [rowDirection_sub, norm_rowDirection]
  fin_cases j <;> simp

/-- The expected entry on a fresh Gaussian observation is the corresponding entry
of the population covariance of these two scores, for arbitrary coefficient vectors. -/
theorem gaussian_scoreMomentEntry_mean {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (a : X) (b : Y) (j k : Fin 2) :
    (∫ z, scoreMomentEntry a b j k z ∂(multivariateGaussian 0 S)) =
      scoreCovariance S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₂ (ofLp a) (ofLp b) j k := by
  have hs : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
    ext i l
    exact (hS.isHermitian.apply (Sum.inr i) (Sum.inl l)).symm
  simp_rw [scoreMomentEntry_eq]
  rw [gaussian_projection_product_mean hS, scoreCovariance_eq_congruence,
    ← hs, fromBlocks_toBlocks, Matrix.mul_assoc]
  rfl

/-- Each of the three score products belongs to L², including for singular covariance. -/
theorem gaussian_scoreMomentEntry_memLp_two {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (a : X) (b : Y) (j k : Fin 2) :
    MemLp (scoreMomentEntry a b j k) 2 (multivariateGaussian 0 S) := by
  change MemLp (fun z ↦ scoreMomentEntry a b j k z) 2 _
  simp_rw [scoreMomentEntry_eq]
  exact (memLp_two_iff_integrable_sq (by fun_prop)).2
    (gaussian_projection_product_moment hS (le_refl ‖S‖) (rowDirection a b j)
      (rowDirection a b k)).1

/-- Equation (loo-moment-bound) and the bound on the population means in Appendix B.1.
Both coefficient pairs may lie in the closed unit balls of the two views. -/
theorem gaussian_scoreMomentEntry_bounds {S : Matrix I I ℝ} (hS : S.PosSemidef)
    {M : ℝ} (hM : ‖S‖ ≤ M) (a a' : X) (b b' : Y) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (ha' : ‖a'‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (j k : Fin 2) :
    let μ := multivariateGaussian 0 S
    let f := scoreMomentEntry a b j k
    let f' := scoreMomentEntry a' b' j k
    Integrable (fun z ↦ (f z)^2) μ ∧
      (∫ z, (f z)^2 ∂μ) ≤ 3*M^2 ∧
      (∫ z, (f z - f' z)^2 ∂μ) ≤ 12*M^2*(‖a-a'‖^2 + ‖b-b'‖^2) ∧
      |(∫ z, f z ∂μ) - (∫ z, f' z ∂μ)| ≤ 2*M*(‖a-a'‖ + ‖b-b'‖) := by
  dsimp only
  simp_rw [scoreMomentEntry_eq]
  let u := rowDirection a b
  let u' := rowDirection a' b'
  have h (i : Fin 2) : ‖u i‖ ≤ 1 := norm_rowDirection_le a b ha hb i
  have h' (i : Fin 2) : ‖u' i‖ ≤ 1 := norm_rowDirection_le a' b' ha' hb' i
  have hd (i : Fin 2) := rowDirection_dist a a' b b' i
  obtain ⟨hi, hsq⟩ := gaussian_projection_product_moment hS hM (u j) (u k)
  refine ⟨hi, hsq.trans ?_, (gaussian_projection_product_change hS hM
    (u j) (u k) (u' j) (u' k) (h k) (h' j)).trans ?_, (gaussian_projection_product_mean_change
    hS hM (u j) (u k) (u' j) (u' k) (h k) (h' j)).trans ?_⟩
  · calc
      _ ≤ 3*M^2*1^2*1^2 := by gcongr <;> apply h
      _ = _ := by ring
  · calc
      _ ≤ 6*M^2*((‖a-a'‖^2+‖b-b'‖^2) + (‖a-a'‖^2+‖b-b'‖^2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hd j).2 (hd k).2) (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ M*((‖a-a'‖+‖b-b'‖) + (‖a-a'‖+‖b-b'‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hd j).1 (hd k).1) ((norm_nonneg S).trans hM)
      _ = _ := by ring

/-- The squared change can be bounded after choosing the better of the two common signs. -/
theorem gaussian_scoreMomentEntry_sq_change_up_to_sign {S : Matrix I I ℝ} (hS : S.PosSemidef)
    {M : ℝ} (hM : ‖S‖ ≤ M) (a a' : X) (b b' : Y) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (ha' : ‖a'‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (j k : Fin 2) :
    (∫ z, (scoreMomentEntry a b j k z - scoreMomentEntry a' b' j k z)^2
      ∂(multivariateGaussian 0 S)) ≤
      12*M^2 * min (‖a-a'‖^2 + ‖b-b'‖^2) (‖a+a'‖^2 + ‖b+b'‖^2) := by
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 12*M^2)]
  refine le_min (gaussian_scoreMomentEntry_bounds hS hM a a' b b' ha hb ha' hb' j k).2.2.1 ?_
  have h := (gaussian_scoreMomentEntry_bounds hS hM a (-a') b (-b') ha hb
    (by simpa using ha') (by simpa using hb') j k).2.2.1
  simpa only [scoreMomentEntry_neg_neg, sub_neg_eq_add] using h

end Papers.arxiv_2612_50207
