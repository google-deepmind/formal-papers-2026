/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.GaussianBulkDysonResidual
import Mathlib.Tactic

/-! # Gaussian replacement error for the four effective-block traces -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ
variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- The error from replacing every deleted score compression by the diagonal matrix
of the full-sample normalized traces in an effective-block trace. -/
noncomputable def effectiveRowError (n : ℕ) (Z : Matrix (Fin (r+1)) I ℝ)
    (x y t : ℝ) (a b : Fin 2) : ℝ :=
  let M := fun i : Fin (r+1) ↦ bulkScoreCompression n (Z i)
    (bulkShiftedPencil n (Z.submatrix i.succAbove id) x y t)⁻¹
  let u := bulkResolventTraces n Z x y t
  let U := diagonal ![u.1,u.2]
  (∑ i, ((bulkDysonRowTerm t U - bulkDysonRowTerm t (M i)) * dysonCoefficient t) a b) / n

/-- A common mean absolute error constant for all four effective-block traces. -/
noncomputable def effectiveRowErrorConstant (t ℓ D : ℝ) : ℝ :=
  4 * ((t+1)^2/(t-1)) * (t+1) * Real.sqrt ((4*D+8)/(t*ℓ)^2)

private theorem entry_le_norm (A : Two) (a b : Fin 2) : |A a b| ≤ ‖A‖ := by
  let e := EuclideanSpace.single b (1 : ℝ)
  let z := toLp 2 (A *ᵥ ofLp e)
  have h₁ : |z a| ≤ ‖z‖ := PiLp.norm_apply_le z a
  have h₂ : ‖z‖ ≤ ‖A‖ * ‖e‖ := A.l2_opNorm_mulVec e
  simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂

private theorem measurable_row_update (t : ℝ) : Measurable (bulkDysonRowTerm t) := by
  have hi : Measurable (fun A : Two ↦ A⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hden : Measurable (fun A : Two ↦ 1 + dysonCoefficient t * A) :=
    measurable_const.add (measurable_const.mul measurable_id)
  exact measurable_const.mul (measurable_id.mul (hi.comp hden))

/-- At each fixed level above one, replacing all deleted score compressions in each
effective-block trace has mean absolute error at most a constant times (m/n)/√n. -/
theorem gaussian_effectiveRowError_mean_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (n : ℕ) (hn : 0 < n)
    (Z : Ω → Matrix (Fin (r+1)) I ℝ)
    (hZ : HasLaw (fun ω (k : Fin (r+1) × I) ↦ Z ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (a b : Fin 2)
    {x y ℓ t D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 < t)
    (hD : (p : ℝ) + q ≤ D*n) :
    Integrable (fun ω ↦ |effectiveRowError n (Z ω) x y t a b|) P ∧
    (∫ ω, |effectiveRowError n (Z ω) x y t a b| ∂P) ≤ (((r+1 : ℕ) : ℝ)/n) *
      (effectiveRowErrorConstant t ℓ D / Real.sqrt (n : ℝ)) := by
  let E := dysonCoefficient t
  let L := (t+1)^2/(t-1)
  let M := fun (i : Fin (r+1)) ω ↦ bulkScoreCompression n (Z ω i)
    (bulkShiftedPencil n ((Z ω).submatrix i.succAbove id) x y t)⁻¹
  let U := fun ω ↦ let u := bulkResolventTraces n (Z ω) x y t; diagonal ![u.1,u.2]
  let g := fun i ω ↦ ((bulkDysonRowTerm t (U ω) - bulkDysonRowTerm t (M i ω)) * E) a b
  have hE : ‖E‖ = t+1 := by
    rw [show E = deletionScoreMatrix t from (deletionScoreMatrix_eq_dysonCoefficient t).symm,
      deletionScoreMatrix_opNorm]
    simp [abs_of_pos (zero_lt_one.trans ht), add_comm]
  have hL : 0 ≤ L*(t+1) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.le)) (by linarith)
  have hg (i) : Integrable (g i) P ∧ (∫ ω, |g i ω| ∂P) ≤
      effectiveRowErrorConstant t ℓ D / Real.sqrt (n : ℝ) := by
    obtain ⟨hm,hu,hI,hB⟩ := bulkScoreCompression_mean_error n hn Z hZ i hℓ hx hy ht.le hD
    have heval : Measurable (fun A : Two ↦ A a b) :=
      (measurable_pi_apply b).comp (measurable_pi_apply a)
    have hH := measurable_row_update t
    have hmeas : AEMeasurable (g i) P := heval.comp_aemeasurable
      (((hH.comp_aemeasurable hu).sub (hH.comp_aemeasurable hm)).mul aemeasurable_const)
    have hbd (ω) : |g i ω| ≤ (L*(t+1)) * ‖M i ω - U ω‖ := by
      obtain ⟨hM,hU⟩ := bulkRowReplacement_posSemidef n (Z ω) i
        (hℓ.trans_le hx) (hℓ.trans_le hy) ht.le
      have hdiff := bulkDysonRowTerm_lipschitz_explicit ht hU hM
      change ‖bulkDysonRowTerm t (U ω) - bulkDysonRowTerm t (M i ω)‖ ≤ L * ‖U ω-M i ω‖ at hdiff
      calc
        |g i ω| ≤ ‖(bulkDysonRowTerm t (U ω) - bulkDysonRowTerm t (M i ω)) * E‖ :=
          entry_le_norm ((bulkDysonRowTerm t (U ω) - bulkDysonRowTerm t (M i ω)) * E) a b
        _ ≤ ‖bulkDysonRowTerm t (U ω) - bulkDysonRowTerm t (M i ω)‖ * ‖E‖ := l2_opNorm_mul _ _
        _ ≤ (L * ‖U ω-M i ω‖) * ‖E‖ := mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
        _ = _ := by rw [hE, norm_sub_rev (U ω) (M i ω)]; ring
    have hJ : Integrable (fun ω ↦ (L*(t+1)) * ‖M i ω - U ω‖) P := hI.const_mul _
    have hgI : Integrable (g i) P := hJ.mono' hmeas.aestronglyMeasurable (.of_forall hbd)
    refine ⟨hgI, (integral_mono hgI.abs hJ hbd).trans ?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hB hL).trans_eq (by unfold effectiveRowErrorConstant L; ring)
  exact integrable_abs_row_average_le P n g (fun i ↦ (hg i).1) (fun i ↦ (hg i).2)

end Papers.arxiv_2612_50207.SphericalDesign
