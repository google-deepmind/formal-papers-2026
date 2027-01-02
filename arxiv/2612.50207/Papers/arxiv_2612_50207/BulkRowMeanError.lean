/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkRowRestore
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Mean operator-norm error for a Gaussian row compression -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix WithLp MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {p q r : ℕ}
local notation "I" => Fin p ⊕ Fin q
local notation "Two" => Matrix (Fin 2) (Fin 2) ℝ

private theorem norm_two_le_entries (A : Two) :
    ‖A‖ ≤ ∑ a, ∑ b, |A a b| := by
  let d := diagonal ![A 0 0, A 1 1]
  let c := diagonal ![A 0 1, A 1 0]
  have hsplit : A = d + c*scoreExchange := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [d, c, Matrix.mul_apply, diagonal, scoreExchange]
  have hd (s t : ℝ) : ‖diagonal ![s,t]‖ ≤ |s| + |t| := by
    rw [l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).2
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs]
  have hJ : ‖scoreExchange‖ = 1 := by
    simpa [deletionScoreMatrix] using deletionScoreMatrix_opNorm 0
  calc
    ‖A‖ = ‖d + c*scoreExchange‖ := congrArg _ hsplit
    _ ≤ ‖d‖ + ‖c*scoreExchange‖ := norm_add_le _ _
    _ ≤ ‖d‖ + ‖c‖ := by
      simpa only [hJ, mul_one] using add_le_add_right (l2_opNorm_mul c scoreExchange) ‖d‖
    _ ≤ (|A 0 0|+|A 1 1|) + (|A 0 1|+|A 1 0|) := add_le_add (hd _ _) (hd _ _)
    _ = _ := by simp only [Fin.sum_univ_two]; ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem abs_mean_le_sqrt {X : Ω → ℝ} {B : ℝ} (hX : AEMeasurable X P)
    (hI : Integrable (fun ω ↦ (X ω)^2) P) (hB : (∫ ω, (X ω)^2 ∂P) ≤ B) :
    Integrable (fun ω ↦ |X ω|) P ∧ (∫ ω, |X ω| ∂P) ≤ Real.sqrt B := by
  have hp : MemLp (fun ω ↦ |X ω|) 2 P :=
    (memLp_two_iff_integrable_sq (continuous_abs.measurable.comp_aemeasurable hX).aestronglyMeasurable).2
      (by simpa only [Function.comp_apply, sq_abs] using hI)
  have hv := variance_nonneg (fun ω ↦ |X ω|) P
  rw [variance_eq_sub hp] at hv
  change 0 ≤ (∫ ω, |X ω|^2 ∂P) - (∫ ω, |X ω| ∂P)^2 at hv
  simp only [sq_abs] at hv
  exact ⟨hp.integrable (by norm_num), Real.le_sqrt_of_sq_le ((sub_nonneg.mp hv).trans hB)⟩

private theorem mean_norm_two_le (F : Ω → Two) {B : ℝ} (hF : AEMeasurable F P)
    (hI : ∀ a b, Integrable (fun ω ↦ (F ω a b)^2) P)
    (hB : ∀ a b, (∫ ω, (F ω a b)^2 ∂P) ≤ B) :
    Integrable (fun ω ↦ ‖F ω‖) P ∧ (∫ ω, ‖F ω‖ ∂P) ≤ 4 * Real.sqrt B := by
  have entry (a b : Fin 2) :
      Integrable (fun ω ↦ |F ω a b|) P ∧ (∫ ω, |F ω a b| ∂P) ≤ Real.sqrt B :=
    abs_mean_le_sqrt ((show Measurable (fun T : Two ↦ T a b) by fun_prop).comp_aemeasurable hF)
      (hI a b) (hB a b)
  let total := fun ω ↦ ∑ a, ∑ b, |F ω a b|
  have hrI (a : Fin 2) : Integrable (fun ω ↦ ∑ b, |F ω a b|) P :=
    integrable_finsetSum _ fun b _ ↦ (entry a b).1
  have hi : Integrable total P := integrable_finsetSum _ fun a _ ↦ hrI a
  have hle (ω : Ω) : ‖F ω‖ ≤ total ω := norm_two_le_entries _
  have hJ := hi.mono_nonneg hF.norm.aestronglyMeasurable
    (.of_forall fun ω ↦ norm_nonneg (F ω)) (.of_forall hle)
  refine ⟨hJ, (integral_mono hJ hi hle).trans ?_⟩
  calc
    (∫ ω, total ω ∂P) = ∑ a, ∑ b, ∫ ω, |F ω a b| ∂P := by
      unfold total
      rw [integral_finsetSum _ fun a _ ↦ hrI a]
      exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ (entry a b).1
    _ ≤ ∑ _a : Fin 2, ∑ _b : Fin 2, Real.sqrt B :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ (entry a b).2
    _ = _ := by simp; ring

/-- Under the scalar Gaussian product law, averaging the norm of the deleted row's
compression error costs at most four entrywise root-mean-square errors. -/
theorem bulkScoreCompression_mean_error (n : ℕ) (hn : 0 < n) (Z : Ω → Matrix (Fin (r+1)) I ℝ)
    (hZ : HasLaw (fun ω (k : Fin (r+1) × I) ↦ Z ω k.1 k.2)
      (Measure.pi fun _ ↦ gaussianReal 0 1) P) (i : Fin (r+1))
    {x y ℓ t D : ℝ} (hℓ : 0 < ℓ) (hx : ℓ ≤ x) (hy : ℓ ≤ y) (ht : 1 ≤ t)
    (hD : (p : ℝ) + q ≤ D*n) :
    let M := fun ω ↦ bulkScoreCompression n (Z ω i)
      (bulkShiftedPencil n ((Z ω).submatrix i.succAbove id) x y t)⁻¹
    let U := fun ω ↦ let u := bulkResolventTraces n (Z ω) x y t; diagonal ![u.1,u.2]
    AEMeasurable M P ∧ AEMeasurable U P ∧ Integrable (fun ω ↦ ‖M ω-U ω‖) P ∧
      (∫ ω, ‖M ω-U ω‖ ∂P) ≤ 4 * Real.sqrt ((4*D+8)/(t*ℓ)^2) / Real.sqrt (n : ℝ) := by
  intro M U
  let retained := fun ω ↦ (Z ω).submatrix i.succAbove id
  have hz : AEMeasurable Z P := by
    let f := fun z : Fin (r+1) × I → ℝ ↦ Matrix.of fun j k ↦ z (j,k)
    have hf : Measurable f := Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦
      measurable_pi_apply (j,k)
    exact hf.comp_aemeasurable hZ.aemeasurable
  have hd : Measurable (fun z : Matrix (Fin (r+1)) I ℝ ↦ z.submatrix i.succAbove id) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun k ↦
      (measurable_pi_apply k).comp (measurable_pi_apply (i.succAbove j))
  have hr : AEMeasurable retained P := hd.comp_aemeasurable hz
  have hS : Continuous (fun v : I → ℝ ↦ scoreMap (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
    apply continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    fin_cases a <;> cases b <;> first | exact continuous_const | exact continuous_apply _
  have hC : Measurable (fun v : (I → ℝ) × Matrix I I ℝ ↦ bulkScoreCompression n v.1 v.2) := by
    have hs := hS.comp (continuous_fst (Y := Matrix I I ℝ))
    have hc : Continuous (fun _ : (I → ℝ) × Matrix I I ℝ ↦ (n : ℝ)⁻¹) := continuous_const
    exact (hc.smul ((hs.matrix_mul continuous_snd).matrix_mul hs.matrix_transpose)).measurable
  have hZrow : Measurable (fun z : Matrix (Fin (r+1)) I ℝ ↦ z i) := measurable_pi_apply i
  have hrow := hZrow.comp_aemeasurable hz
  have hres := (measurable_bulkShiftedPencil_inv p q r n x y t).comp_aemeasurable hr
  have hpair := hrow.prodMk hres
  have hM0 := hC.comp_aemeasurable hpair
  have hM : AEMeasurable M P := hM0
  have hU : AEMeasurable U P := by
    have htr {m : ℕ} (f : Fin m → I) :
        Measurable (fun A : Matrix I I ℝ ↦ (A.submatrix f f).trace / n) := by
      change Measurable (fun A : Matrix I I ℝ ↦ (∑ j, A (f j) (f j)) / n)
      fun_prop
    have he : Measurable (fun A : Matrix I I ℝ ↦ diagonal
        ![(A.submatrix Sum.inl Sum.inl).trace / n, (A.submatrix Sum.inr Sum.inr).trace / n]) := by
      apply Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
      fin_cases a <;> fin_cases b
      · exact htr Sum.inl
      · exact measurable_const
      · exact measurable_const
      · exact htr Sum.inr
    exact he.comp_aemeasurable ((measurable_bulkShiftedPencil_inv p q (r+1) n x y t).comp_aemeasurable hz)
  refine ⟨hM, hU, ?_⟩
  let F := fun ω ↦ M ω-U ω
  let B := ((4*D+8)/(t*ℓ)^2)/n
  have hentry (a b : Fin 2) (ω : Ω) : F ω a b =
      bulkRowForm n (retained ω) x y t a b (toLp 2 (Z ω i)) - bulkRowTarget n (Z ω) x y t a b := by
    have htar : U ω a b = bulkRowTarget n (Z ω) x y t a b := by
      fin_cases a <;> fin_cases b <;> simp [U, diagonal, bulkRowTarget]
    change M ω a b - U ω a b = _
    rw [htar]
    exact congrArg (· - _) (bulkScoreCompression_apply n (Z ω i) (retained ω) x y t a b)
  have hi (a b : Fin 2) : Integrable (fun ω ↦ (F ω a b)^2) P := by
    simp_rw [hentry]
    exact (bulkRowForm_fullTrace_mse n hn Z hZ i a b hℓ hx hy ht).1
  have hb (a b : Fin 2) : (∫ ω, (F ω a b)^2 ∂P) ≤ B := by
    simp_rw [hentry]
    exact bulkRowForm_mse_of_aspectRatio n hn Z hZ i a b hℓ hx hy ht hD
  obtain ⟨hJ,hmean⟩ := mean_norm_two_le F (hM.sub hU) hi hb
  refine ⟨hJ, hmean.trans_eq ?_⟩
  rw [show Real.sqrt B = _ from Real.sqrt_div' _ (Nat.cast_nonneg n), mul_div_assoc]

end Papers.arxiv_2612_50207.SphericalDesign
