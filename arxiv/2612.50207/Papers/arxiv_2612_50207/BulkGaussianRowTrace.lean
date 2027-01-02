/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkRowIntegration
public import Papers.arxiv_2612_50207.BulkRowInverse
public import Papers.arxiv_2612_50207.BulkRowMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Gaussian row quadratic forms and the two marginal bulk traces -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "M" => Matrix I I ℝ
local notation "E" => EuclideanSpace ℝ I

/-- Entry (a,b) of the matrix of quadratic forms in the two parts of a row.
The inverse is computed from D and the divisor stays n. -/
noncomputable def bulkRowForm (n : ℕ) (D : Matrix (Fin r) I ℝ)
    (x y t : ℝ) (a b : Fin 2) (z : E) : ℝ :=
  gaussianQuad (bulkBlockKernel a b (bulkShiftedPencil n D x y t)⁻¹) z / n

/-- The diagonal entries are the two normalized marginal traces. The two
cross entries have target zero. -/
noncomputable def bulkRowTarget (n : ℕ) (D : Matrix (Fin r) I ℝ)
    (x y t : ℝ) (a b : Fin 2) : ℝ :=
  if a = b then
    if a = 0 then (bulkResolventTraces n D x y t).1 else (bulkResolventTraces n D x y t).2
  else 0

private theorem target_trace (n : ℕ) (D : Matrix (Fin r) I ℝ)
    (x y t : ℝ) (a b : Fin 2) :
    bulkRowTarget n D x y t a b = (bulkBlockKernel a b (bulkShiftedPencil n D x y t)⁻¹).trace / n := by
  rw [bulkBlockKernel_trace]
  by_cases hab : a = b
  · simp only [bulkRowTarget, ite_eq_left hab]
    by_cases ha : a = 0
    · simp only [ite_eq_left ha]; rfl
    · simp only [ite_eq_right ha]; rfl
  · simp only [bulkRowTarget, ite_eq_right hab, zero_div]

/-- Identification with the score map in the rank-two row update. -/
theorem bulkRowForm_eq_scoreMap (n : ℕ) (D : Matrix (Fin r) I ℝ)
    (x y t : ℝ) (a b : Fin 2) (z : E) :
    let S := scoreMap (ofLp z ∘ Sum.inl) (ofLp z ∘ Sum.inr)
    bulkRowForm n D x y t a b z = (S * (bulkShiftedPencil n D x y t)⁻¹ * Sᵀ) a b / n := by
  intro S
  let R := (bulkShiftedPencil n D x y t)⁻¹
  rw [Matrix.mul_assoc]
  change gaussianQuad (bulkBlockKernel a b R) z / n = (S a ⬝ᵥ (R *ᵥ S b)) / n
  congr 1
  rw [gaussianQuad, inner_toEuclideanCLM]
  fin_cases a <;> fin_cases b <;>
    simp [S, scoreMap, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      bulkBlockKernel_apply, bulkViewIndex, Function.comp_def, mul_comm]

/-- With the retained rows fixed, the expectation of either diagonal form
is its retained-sample trace and the expectation of either cross form is zero. -/
theorem bulkRowForm_frozen_mean (n : ℕ) (D : Matrix (Fin r) I ℝ) (x y t : ℝ) (a b : Fin 2) :
    (∫ z, bulkRowForm n D x y t a b z ∂stdGaussian _) = bulkRowTarget n D x y t a b := by
  let K := bulkBlockKernel a b (bulkShiftedPencil n D x y t)⁻¹
  rw [target_trace]
  change (∫ z, gaussianQuad K z / (n : ℝ) ∂stdGaussian _) = K.trace / n
  rw [integral_div, (gaussianQuad_moments K).2.1]

private theorem measurable_form (n : ℕ) (x y t : ℝ) (a b : Fin 2) :
    Measurable (fun v : Matrix (Fin r) I ℝ × E ↦ bulkRowForm n v.1 x y t a b v.2) := by
  have hK : Measurable (fun v : Matrix (Fin r) I ℝ × E ↦
      bulkBlockKernel a b (bulkShiftedPencil n v.1 x y t)⁻¹) :=
    (measurable_bulkBlockKernel a b).comp
      ((measurable_bulkShiftedPencil_inv p q r n x y t).comp measurable_fst)
  have hQ : Measurable (fun w : M × E ↦ gaussianQuad w.1 w.2) := by
    simp only [gaussianQuad, inner_toEuclideanCLM, Matrix.mulVec, dotProduct]
    fun_prop
  exact (hQ.comp (hK.prodMk measurable_snd)).div_const _

private theorem measurable_target (n : ℕ) (x y t : ℝ) (a b : Fin 2) :
    Measurable (fun D : Matrix (Fin r) I ℝ ↦ bulkRowTarget n D x y t a b) := by
  simp only [target_trace]
  have hK := (measurable_bulkBlockKernel (p := p) (q := q) a b).comp
    (measurable_bulkShiftedPencil_inv p q r n x y t)
  have hT : Measurable (fun A : M ↦ A.trace / n) := by simp only [trace, diag]; fun_prop
  exact hT.comp hK

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Mean-square bound around the retained-sample traces. The omitted row and
the retained inverse are taken from the same standard Gaussian noise array. -/
theorem bulkRowForm_deletedTrace_mse (n : ℕ) (Z : Ω → Matrix (Fin (r+1)) I ℝ)
    (hZ : HasLaw (fun ω (k : Fin (r+1) × I) ↦ Z ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (i : Fin (r+1)) (a b : Fin 2)
    {x y ℓ t : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 ≤ t) :
    let D := fun ω ↦ (Z ω).submatrix i.succAbove id
    let err := fun ω ↦ bulkRowForm n (D ω) x y t a b (toLp 2 (Z ω i)) - bulkRowTarget n (D ω) x y t a b
    Integrable (fun ω ↦ (err ω)^2) P ∧
      (∫ ω, (err ω)^2 ∂P) ≤ 2*((p : ℝ)+q)*((t*ℓ)⁻¹)^2 / (n : ℝ)^2 := by
  let F (D : Matrix (Fin r) I ℝ) (z : E) := (bulkRowForm n D x y t a b z - bulkRowTarget n D x y t a b)^2
  have hf := ((measurable_form (p := p) (q := q) (r := r) n x y t a b).sub
    ((measurable_target n x y t a b).comp measurable_fst)).pow_const 2
  apply gaussianBulkRows_deleteRow_integral_le Z hZ i F hf (fun _ _ ↦ sq_nonneg _)
  · intro D
    simpa only [F, bulkRowForm, target_trace] using
      (normalizedGaussianQuad_mse n (bulkBlockKernel a b (bulkShiftedPencil n D x y t)⁻¹)).1
  · intro D
    let K := bulkBlockKernel a b (bulkShiftedPencil n D x y t)⁻¹
    have hm := (normalizedGaussianQuad_mse n K).2
    have hnorm : ‖K‖ ≤ (t*ℓ)⁻¹ := (bulkBlockKernel_norm_le a b _).trans
      (bulkShiftedPencil_inv_norm_le n D hℓ hx hy ht)
    simp only [F, bulkRowForm, target_trace]
    refine hm.trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    gcongr

private theorem target_delete_le (n : ℕ) (hn : 0 < n) (Z : Matrix (Fin (r+1)) I ℝ)
    (i : Fin (r+1)) (a b : Fin 2) {x y ℓ t : ℝ}
    (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 ≤ t) :
    |bulkRowTarget n (Z.submatrix i.succAbove id) x y t a b - bulkRowTarget n Z x y t a b| ≤
      2/((n : ℝ)*t*ℓ) := by
  obtain ⟨hd,hs⟩ := bulkResolventTraces_deleteRow_sum n hn Z i hℓ hx hy ht
  by_cases hab : a = b
  · by_cases ha : a = 0
    · simp only [bulkRowTarget, ite_eq_left hab, ite_eq_left ha]
      rw [abs_of_nonneg (show 0 ≤ _ - _ from hd.1)]
      exact (le_add_of_nonneg_right hd.2).trans hs
    · simp only [bulkRowTarget, ite_eq_left hab, ite_eq_right ha]
      rw [abs_of_nonneg (show 0 ≤ _ - _ from hd.2)]
      exact (le_add_of_nonneg_left hd.1).trans hs
  · simp only [bulkRowTarget, ite_eq_right hab, sub_self, abs_zero]
    exact div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans ht)) hℓ.le)

variable [IsProbabilityMeasure P]

/-- With positive penalties, the full normalized traces approximate every
individual deleted-row form in mean square. The bound is independent of the
omitted index and holds also at t=1. -/
theorem bulkRowForm_fullTrace_mse (n : ℕ) (hn : 0 < n) (Z : Ω → Matrix (Fin (r+1)) I ℝ)
    (hZ : HasLaw (fun ω (k : Fin (r+1) × I) ↦ Z ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (i : Fin (r+1)) (a b : Fin 2)
    {x y ℓ t : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 ≤ t) :
    let D := fun ω ↦ (Z ω).submatrix i.succAbove id
    let err := fun ω ↦ bulkRowForm n (D ω) x y t a b (toLp 2 (Z ω i)) - bulkRowTarget n (Z ω) x y t a b
    Integrable (fun ω ↦ (err ω)^2) P ∧
      (∫ ω, (err ω)^2 ∂P) ≤ (4*((p : ℝ)+q)+8) / ((n : ℝ)*t*ℓ)^2 := by
  intro D err
  obtain ⟨hI,hV⟩ := bulkRowForm_deletedTrace_mse n Z hZ i a b hℓ hx hy ht
  have hdata : AEMeasurable Z P := by
    let f := fun z : Fin (r+1) × I → ℝ ↦ Matrix.of fun j k ↦ z (j,k)
    have hf : Measurable f := Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ measurable_pi_apply (j,k)
    exact hf.comp_aemeasurable hZ.aemeasurable
  have hd : Measurable (fun z : Matrix (Fin (r+1)) I ℝ ↦ z.submatrix i.succAbove id) := by
    apply Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦ ?_
    exact (measurable_pi_apply k).comp (measurable_pi_apply _)
  have hrow : Measurable (fun z : Matrix (Fin (r+1)) I ℝ ↦ toLp 2 (z i)) := by fun_prop
  have hform := (measurable_form n x y t a b).comp_aemeasurable
    ((hd.comp_aemeasurable hdata).prodMk (hrow.comp_aemeasurable hdata))
  have htar := (measurable_target n x y t a b).comp_aemeasurable hdata
  have hm : AEStronglyMeasurable (fun ω ↦ (err ω)^2) P := ((hform.sub htar).pow_const 2).aestronglyMeasurable
  obtain ⟨hJ,hB⟩ := integrable_sq_sub_of_perturbation hI hV
    (fun ω ↦ target_delete_le n hn (Z ω) i a b hℓ hx hy ht) hm
  refine ⟨hJ, hB.trans_eq ?_⟩
  field_simp [(Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne', (zero_lt_one.trans_le ht).ne', hℓ.ne']
  ring

/-- A bounded total aspect ratio yields a constant times 1/n for every omitted
row and each entry. The original divisor can differ from the number of rows. -/
theorem bulkRowForm_mse_of_aspectRatio (n : ℕ) (hn : 0 < n) (Z : Ω → Matrix (Fin (r+1)) I ℝ)
    (hZ : HasLaw (fun ω (k : Fin (r+1) × I) ↦ Z ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (i : Fin (r+1)) (a b : Fin 2)
    {x y ℓ t D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 ≤ t)
    (hD : (p : ℝ) + q ≤ D*n) :
    let retained := fun ω ↦ (Z ω).submatrix i.succAbove id
    let err := fun ω ↦ bulkRowForm n (retained ω) x y t a b (toLp 2 (Z ω i)) - bulkRowTarget n (Z ω) x y t a b
    (∫ ω, (err ω)^2 ∂P) ≤ ((4*D+8)/(t*ℓ)^2)/n := by
  intro retained err
  apply (bulkRowForm_fullTrace_mse n hn Z hZ i a b hℓ hx hy ht).2.trans
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 4*((p : ℝ)+q)+8 ≤ (4*D+8)*n := by linarith only [hD, hn']
  refine (div_le_div_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
  field_simp [(Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne', (zero_lt_one.trans_le ht).ne', hℓ.ne']

end Papers.arxiv_2612_50207.SphericalDesign
