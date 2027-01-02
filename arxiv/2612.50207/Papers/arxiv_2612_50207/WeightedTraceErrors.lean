/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.WeightedTraceAlgebra
import Mathlib.Tactic

/-! # Dimension-independent bounds for the three posterior trace corrections -/

@[expose] public section
namespace Papers.arxiv_2612_50207

open Matrix MeasureTheory WithLp Metric
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {p q : ℕ}
local notation "I" => Fin (p+1)
local notation "J" => Fin (q+1)
local notation "E" => EuclideanSpace ℝ I
local notation "F" => EuclideanSpace ℝ J
local notation "A" => Matrix (I ⊕ J) (I ⊕ J) ℝ
local notation "Θ" => SphericalParameters p q
local notation "U" => (fun θ : Θ ↦ Subtype.val (Prod.fst θ))
local notation "V" => (fun θ : Θ ↦ Subtype.val (Prod.snd θ))
local notation "W" => (fun θ : Θ ↦ posteriorJoined (U θ) (V θ))
local notation "X" => (fun θ : Θ ↦ posteriorJoined (U θ) (0 : F))
local notation "Y" => (fun θ : Θ ↦ posteriorJoined (0 : E) (V θ))

private theorem trace_outer_abs_le {k : Type*} [Fintype k] [DecidableEq k]
    (H : Matrix k k ℝ) (a b : k → ℝ) :
    |(H * vecMulVec a b).trace| ≤ ‖H‖ * ‖toLp 2 a‖ * ‖toLp 2 b‖ := by
  rw [mul_vecMulVec, trace_vecMulVec]
  have h := abs_real_inner_le_norm (toLp 2 b) (toLp 2 (H *ᵥ a))
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (H.l2_opNorm_mulVec (toLp 2 a))
    (norm_nonneg _)).trans_eq (by ring))

private theorem abs_trace_mean_le (μ : Measure Θ) [IsProbabilityMeasure μ]
    (H : A) (Z : Θ → A) (T : A) (B : Θ → ℝ)
    (he : ∀ i j, T i j = ∫ θ, Z θ i j ∂μ)
    (hZ : ∀ i j, Continuous (fun θ ↦ Z θ i j))
    (hB : Integrable B μ) (hb : ∀ θ, |(H * Z θ).trace| ≤ B θ) :
    |(H*T).trace| ≤ ∫ θ, B θ ∂μ := by
  have hi (i j : I ⊕ J) := ((hZ j i).integrable_of_hasCompactSupport
    (.of_compactSpace _) (μ := μ)).const_mul (H i j)
  have htrace : (H*T).trace = ∫ θ, (H*Z θ).trace ∂μ := by
    simp only [trace, diag_apply, Matrix.mul_apply]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi i j]
    simp only [he, integral_const_mul]
  rw [htrace]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hB (.of_forall hb))

private theorem joined_norm_sq (x : E) (y : F) :
    ‖toLp 2 (posteriorJoined x y)‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rfl

private theorem joined_sphere_norms (θ : Θ) :
    ‖toLp 2 (W θ)‖ = Real.sqrt 2 ∧ ‖toLp 2 (X θ)‖ = 1 ∧ ‖toLp 2 (Y θ)‖ = 1 := by
  have hx := mem_sphere_zero_iff_norm.mp θ.1.property
  have hy := mem_sphere_zero_iff_norm.mp θ.2.property
  have h₁ := joined_norm_sq (U θ) (V θ)
  have h₂ := joined_norm_sq (U θ) (0 : F)
  have h₃ := joined_norm_sq (0 : E) (V θ)
  rw [hx,hy] at h₁
  rw [hx,norm_zero] at h₂
  rw [hy,norm_zero] at h₃
  exact ⟨by nlinarith [norm_nonneg (toLp 2 (W θ)), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_nonneg 2], by nlinarith [norm_nonneg (toLp 2 (X θ))],
      by nlinarith [norm_nonneg (toLp 2 (Y θ))]⟩

variable (μ : Measure (SphericalParameters p q)) [IsProbabilityMeasure μ]
    (S : Matrix (Fin (p+1) ⊕ Fin (q+1)) (Fin (p+1) ⊕ Fin (q+1)) ℝ) (ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin (p+1)) × EuclideanSpace ℝ (Fin (q+1)) → ℝ)
local notation "f" => (fun θ : Θ ↦ g (U θ,V θ))
local notation "hx" => (fun θ : Θ ↦ posteriorRadialX S ρ (U θ) (V θ))
local notation "hy" => (fun θ : Θ ↦ posteriorRadialY S ρ (U θ) (V θ))
local notation "r" => (fun θ : Θ ↦ Real.sqrt ((hx θ)^2 + (hy θ)^2))
local notation "dw" => (fun θ : Θ ↦ posteriorWeightTangent g (U θ) (V θ))

/-- The posterior mean of the length of the pair of radial scores, denoted ζₙ in Appendix A.1. -/
noncomputable def posteriorRadialMeanNorm : ℝ := ∫ θ, r θ ∂μ

/-- Each off-diagonal outer product has unit trace norm before multiplication by the weight. -/
theorem posteriorWeightedOffDiag_trace_abs_le (H : A) (M : ℝ) (hg : Continuous g)
    (hM : ∀ θ : Θ, |f θ| ≤ M) :
    |(H * posteriorWeightedOffDiag μ g).trace| ≤ ‖H‖ * (2*M) := by
  let Z (θ : Θ) : A := f θ • (vecMulVec (X θ) (Y θ) + vecMulVec (Y θ) (X θ))
  have hpair : Continuous (fun θ : Θ ↦ (U θ,V θ)) := by fun_prop
  have hZ (i j : I ⊕ J) : Continuous (fun θ ↦ Z θ i j) := by
    cases i <;> cases j <;> dsimp [Z, vecMulVec, posteriorJoined] <;> fun_prop
  have he (i j : I ⊕ J) : posteriorWeightedOffDiag μ g i j = ∫ θ, Z θ i j ∂μ := by
    cases i <;> cases j <;>
      simp [Z, posteriorWeightedOffDiag,posteriorWeightedSecondMoment,posteriorJoined,
        toBlocks₁₂,toBlocks₂₁,vecMulVec,mul_assoc]
  have hb (θ : Θ) : |(H*Z θ).trace| ≤ ‖H‖ * (2*M) := by
    obtain ⟨_, hX, hY⟩ := joined_sphere_norms θ
    have hxy := trace_outer_abs_le H (X θ) (Y θ)
    have hyx := trace_outer_abs_le H (Y θ) (X θ)
    rw [hX,hY,mul_one,mul_one] at hxy
    rw [hX,hY,mul_one,mul_one] at hyx
    simp only [Z, Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add, smul_eq_mul,abs_mul]
    exact (mul_le_mul (hM θ) ((abs_add_le _ _).trans (add_le_add hxy hyx)) (abs_nonneg _)
      ((abs_nonneg _).trans (hM θ))).trans_eq (by ring)
  simpa using abs_trace_mean_le μ H Z _ (fun _ ↦ ‖H‖*(2*M)) he hZ (integrable_const _) hb

/-- The tangent contribution has the length √2 of the stacked unit directions. -/
theorem posteriorTangentMoment_trace_abs_le (H : A) (L : ℝ) (hg : ContDiff ℝ 1 g)
    (hL : ∀ θ : Θ, ‖toLp 2 (dw θ)‖ ≤ L) :
    |(H * posteriorTangentMoment μ g).trace| ≤ ‖H‖ * (Real.sqrt 2*L) := by
  let Z (θ : Θ) : A := vecMulVec (dw θ) (W θ)
  have hp : Continuous (fun θ : Θ ↦ (U θ,V θ)) := by fun_prop
  have hZ (i j : I ⊕ J) : Continuous (fun θ ↦ Z θ i j) :=
    ((continuous_posteriorWeightTangent g hg i).comp hp).mul
      ((posteriorJoined_coordinate_contDiff j).continuous.comp hp)
  have hb (θ : Θ) : |(H*Z θ).trace| ≤ ‖H‖ * (Real.sqrt 2*L) := by
    have h := trace_outer_abs_le H (dw θ) (W θ)
    rw [(joined_sphere_norms θ).1] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL θ)
      (norm_nonneg H)) (Real.sqrt_nonneg _)).trans_eq (by ring))
  simpa using abs_trace_mean_le μ H Z (posteriorTangentMoment μ g) (fun _ ↦ ‖H‖*(Real.sqrt 2*L))
    (fun _ _ ↦ rfl) hZ (integrable_const _) hb

/-- The radial contribution depends on the posterior first absolute moment of the pair of scores. -/
theorem posteriorWeightedRadialMoment_trace_abs_le (H : A) (M : ℝ) (hg : Continuous g)
    (hM : ∀ θ : Θ, |f θ| ≤ M) :
    |(H * posteriorWeightedRadialMoment μ S ρ g).trace| ≤
      ‖H‖ * (Real.sqrt 2*M*posteriorRadialMeanNorm μ S ρ) := by
  let a (θ : Θ) := posteriorJoined (hx θ • U θ) (hy θ • V θ)
  let Z (θ : Θ) : A := f θ • vecMulVec (a θ) (W θ)
  have he (i j : I ⊕ J) : posteriorWeightedRadialMoment μ S ρ g i j = ∫ θ, Z θ i j ∂μ := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro θ
    cases i <;> simp [Z,a,posteriorJoined,posteriorViewRadial,
      vecMulVec,mul_assoc]
  have hp : Continuous (fun θ : Θ ↦ (U θ,V θ)) := by fun_prop
  have hZ (i j : I ⊕ J) : Continuous (fun θ ↦ Z θ i j) := by
    cases i <;> cases j <;>
      dsimp [Z,a,vecMulVec,posteriorJoined,posteriorRadialX,posteriorRadialY] <;> fun_prop
  have hr : Continuous r := by unfold posteriorRadialX posteriorRadialY; fun_prop
  have hb (θ : Θ) : |(H*Z θ).trace| ≤ (‖H‖*(Real.sqrt 2*M))*r θ := by
    have ha : ‖toLp 2 (a θ)‖ = r θ := by
      rw [← Real.sqrt_sq (norm_nonneg (toLp 2 (a θ)))]
      simp only [a, joined_norm_sq]
      simp [norm_smul,mem_sphere_zero_iff_norm.mp θ.1.property,
        mem_sphere_zero_iff_norm.mp θ.2.property, Real.norm_eq_abs]
    have h := trace_outer_abs_le H (a θ) (W θ)
    rw [ha,(joined_sphere_norms θ).1] at h
    simp only [Z, Matrix.mul_smul, trace_smul, smul_eq_mul,abs_mul]
    exact (mul_le_mul (hM θ) h (abs_nonneg _) ((abs_nonneg _).trans (hM θ))).trans_eq (by ring)
  have h := abs_trace_mean_le μ H Z _ _ he hZ
    ((hr.integrable_of_hasCompactSupport (.of_compactSpace _) (μ := μ)).const_mul _) hb
  rw [integral_const_mul] at h
  exact h.trans_eq (by unfold posteriorRadialMeanNorm; ring)

/-- Dimension-independent bound on the sum of the three posterior trace corrections. -/
theorem posteriorWeightedTraceError_abs_le (μ : Measure Θ) [IsProbabilityMeasure μ]
    (S : A) (ρ : ℝ) (n : ℕ) (g : E × F → ℝ) (H : A) (M L : ℝ)
    (hg : ContDiff ℝ 1 g) (hM : ∀ θ : Θ, |g (U θ,V θ)| ≤ M)
    (hL : ∀ θ : Θ, ‖toLp 2 (posteriorWeightTangent g (U θ) (V θ))‖ ≤ L) :
    |posteriorWeightedTraceError μ S ρ n g H| ≤ ‖H‖ *
      ((2*M+Real.sqrt 2*L)/(n:ℝ)+Real.sqrt 2*M*posteriorRadialMeanNorm μ S ρ) := by
  have hc := posteriorWeightedOffDiag_trace_abs_le μ g H M hg.continuous hM
  have ht := posteriorTangentMoment_trace_abs_le μ g H L hg hL
  have hr := posteriorWeightedRadialMoment_trace_abs_le μ S ρ g H M hg.continuous hM
  have hn : 0 ≤ (n:ℝ)⁻¹ := by positivity
  unfold posteriorWeightedTraceError
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg hn]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hc hn)
    (mul_le_mul_of_nonneg_left ht hn)) hr).trans_eq (by ring)

end Papers.arxiv_2612_50207
