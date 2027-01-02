/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkDysonResidual
public import Papers.arxiv_2612_50207.BulkRowLipschitz
public import Papers.arxiv_2612_50207.BulkRowMeanError
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Gaussian bulk traces satisfy the sample Dyson equations up to a vanishing error -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator MatrixOrder Topology

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private theorem inverse_pos (n : ℕ) (Z : Matrix (Fin r) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) :
    ((bulkShiftedPencil n Z x y t)⁻¹).PosSemidef := by
  have h := (posDef_and_inverse_norm_of_lower_bound _
    (mul_pos (zero_lt_one.trans_le ht) (lt_min hx hy))
    (bulkShiftedPencil_lower_bound n Z (min_le_left x y) (min_le_right x y) ht)).1
  exact h.inv.posSemidef

/-- The two PSD matrices in the row replacement are obtained from the same
sample, using the retained inverse for the row and the full inverse for the traces. -/
theorem bulkRowReplacement_posSemidef (n : ℕ) (Z : Matrix (Fin (r+1)) I ℝ)
    (i : Fin (r+1)) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) :
    let M := bulkScoreCompression n (Z i)
      (bulkShiftedPencil n (Z.submatrix i.succAbove id) x y t)⁻¹
    let u := bulkResolventTraces n Z x y t
    M.PosSemidef ∧ (diagonal ![u.1,u.2]).PosSemidef := by
  intro M u
  let S := scoreMap (Z i ∘ Sum.inl) (Z i ∘ Sum.inr)
  have hd := inverse_pos n (Z.submatrix i.succAbove id) hx hy ht
  have hf := inverse_pos n Z hx hy ht
  constructor
  · simpa only [M, bulkScoreCompression, conjTranspose_eq_transpose_of_trivial, S] using
      (hd.mul_mul_conjTranspose_same S).smul (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  · apply Matrix.posSemidef_diagonal_iff.mpr
    intro a
    fin_cases a
    · exact div_nonneg (hf.submatrix Sum.inl).trace_nonneg (Nat.cast_nonneg n)
    · exact div_nonneg (hf.submatrix Sum.inr).trace_nonneg (Nat.cast_nonneg n)

private theorem measurable_row_term (t : ℝ) : Measurable (bulkDysonRowTerm t) := by
  let E := dysonCoefficient t
  have hi : Measurable (fun A : Two ↦ A⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  have hden : Measurable (fun A : Two ↦ 1 + E*A) :=
    measurable_const.add (measurable_const.mul measurable_id)
  exact measurable_const.mul (measurable_id.mul (hi.comp hden))

private theorem abs_diag_le_opNorm (A : Two) (a : Fin 2) : |A a a| ≤ ‖A‖ := by
  let e := EuclideanSpace.single a (1 : ℝ)
  let z := toLp 2 (A *ᵥ ofLp e)
  have h₁ : |z a| ≤ ‖z‖ := PiLp.norm_apply_le z a
  have h₂ : ‖z‖ ≤ ‖A‖*‖e‖ := A.l2_opNorm_mulVec e
  simpa [e, z, EuclideanSpace.single, PiLp.ofLp_single, PiLp.norm_single] using h₁.trans h₂

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem residual_bound_of_lipschitz (n : ℕ) (hn : 0 < n)
    (Z : Ω → Matrix (Fin (r+1)) I ℝ)
    (hZ : HasLaw (fun ω (k : Fin (r+1) × I) ↦ Z ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (a : Fin 2)
    {x y ℓ t D L : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 < t)
    (hD : (p : ℝ) + q ≤ D*n) (hL : 0 ≤ L)
    (hLip : ∀ {M N : Two}, M.PosSemidef → N.PosSemidef →
      ‖bulkDysonRowTerm t M - bulkDysonRowTerm t N‖ ≤ L * ‖M-N‖) :
    let err := fun ω ↦ |bulkTraceResidual n (Z ω) x y t a|
    Integrable err P ∧
    (∫ ω, err ω ∂P) ≤ (((r+1 : ℕ) : ℝ)/n) *
      (L * (4 * Real.sqrt ((4*D+8)/(t*ℓ)^2) / Real.sqrt (n : ℝ))) := by
  let M := fun (i : Fin (r+1)) ω ↦ bulkScoreCompression n (Z ω i)
    (bulkShiftedPencil n ((Z ω).submatrix i.succAbove id) x y t)⁻¹
  let U := fun ω ↦ let u := bulkResolventTraces n (Z ω) x y t; diagonal ![u.1,u.2]
  let g := fun i ω ↦ (bulkDysonRowTerm t (M i ω) - bulkDysonRowTerm t (U ω)) a a
  have hg (i) : Integrable (g i) P ∧ (∫ ω, |g i ω| ∂P) ≤
      L * (4 * Real.sqrt ((4*D+8)/(t*ℓ)^2) / Real.sqrt (n : ℝ)) := by
    obtain ⟨hm,hu,hI,hB⟩ := bulkScoreCompression_mean_error n hn Z hZ i hℓ hx hy ht.le hD
    have heval : Measurable (fun A : Two ↦ A a a) :=
      (measurable_pi_apply a).comp (measurable_pi_apply a)
    have hterm := measurable_row_term t
    have hmeas : AEMeasurable (g i) P := heval.comp_aemeasurable
      ((hterm.comp_aemeasurable hm).sub (hterm.comp_aemeasurable hu))
    have hbd (ω) : |g i ω| ≤ L * ‖M i ω - U ω‖ := by
      obtain ⟨hM,hU⟩ := bulkRowReplacement_posSemidef n (Z ω) i (hℓ.trans_le hx) (hℓ.trans_le hy) ht.le
      exact (abs_diag_le_opNorm _ a).trans (hLip hM hU)
    have hJ : Integrable (fun ω ↦ L * ‖M i ω - U ω‖) P := hI.const_mul _
    have hgI : Integrable (g i) P := hJ.mono' hmeas.aestronglyMeasurable (.of_forall hbd)
    refine ⟨hgI, (integral_mono hgI.abs hJ hbd).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hB hL
  have heq (ω) : bulkTraceResidual n (Z ω) x y t a = (∑ i, g i ω) / n :=
    bulkTraceResidual_eq_row_sum n (Z ω) (hℓ.trans_le hx) (hℓ.trans_le hy) ht.le a
  simpa only [heq] using
    integrable_abs_row_average_le P n g (fun i ↦ (hg i).1) (fun i ↦ (hg i).2)

/-- At fixed t>1 the residual in either empirical trace equation is small in
mean absolute value. The exact row-count factor covers both the original
Gaussian rows and independent contrast rows with the original divisor. -/
theorem gaussian_bulkTraceResidual_mean_le (n : ℕ) (hn : 0 < n)
    (Z : Ω → Matrix (Fin (r+1)) I ℝ)
    (hZ : HasLaw (fun ω (k : Fin (r+1) × I) ↦ Z ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (a : Fin 2)
    {x y ℓ t D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 < t)
    (hD : (p : ℝ) + q ≤ D*n) :
    let err := fun ω ↦ |bulkTraceResidual n (Z ω) x y t a|
    Integrable err P ∧
    (∫ ω, err ω ∂P) ≤ (((r+1 : ℕ) : ℝ)/n) *
      ((4 * ((t+1)^2/(t-1)) * Real.sqrt ((4*D+8)/(t*ℓ)^2)) / Real.sqrt (n : ℝ)) := by
  obtain ⟨hI,hB⟩ := residual_bound_of_lipschitz n hn Z hZ a hℓ hx hy ht hD
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.le))
    (fun {_ _} hM hN ↦ bulkDysonRowTerm_lipschitz_explicit ht hM hN)
  exact ⟨hI, hB.trans_eq (by ring)⟩

/-- With bounded total aspect ratio and at most n rows, the empirical Dyson
residual tends to zero in mean absolute value in each view. -/
theorem gaussian_bulkTraceResidual_tendsto {p q r : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Z : ∀ n, Ω n → Matrix (Fin (r n + 1)) (Fin (p n) ⊕ Fin (q n)) ℝ)
    (hZ : ∀ᶠ n in atTop, HasLaw (fun ω (k : Fin (r n + 1) × (Fin (p n) ⊕ Fin (q n))) ↦
      Z n ω k.1 k.2) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) (a : Fin 2)
    {x y ℓ t D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 < t)
    (hD : ∀ᶠ n in atTop, (p n : ℝ) + q n ≤ D*n) (hr : ∀ᶠ n in atTop, r n + 1 ≤ n) :
    Tendsto (fun n ↦ ∫ ω, |bulkTraceResidual n (Z n ω) x y t a| ∂P n) atTop (𝓝 0) := by
  let K := 4 * ((t+1)^2/(t-1)) * Real.sqrt ((4*D+8)/(t*ℓ)^2)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num)
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.le))) (Real.sqrt_nonneg _)
  have hi : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ ↦ K / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0, hZ, hD, hr] with n hn hnZ hnD hnr
  apply (gaussian_bulkTraceResidual_mean_le n hn (Z n) hnZ a hℓ hx hy ht hnD).2.trans
  have hm : (((r n+1 : ℕ) : ℝ)/n) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr
    (by exact_mod_cast hnr)
  exact mul_le_of_le_one_left (div_nonneg hK (Real.sqrt_nonneg _)) hm

end Papers.arxiv_2612_50207.SphericalDesign
