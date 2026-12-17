/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rita Ferreira, Diogo A. Gomes, Bashayer H. Majrashi (source paper);
Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rita Ferreira, Diogo A. Gomes, Bashayer H.
   Majrashi, "Weak-Strong Uniqueness for Second-Order Mean-Field Games", arXiv:2604.00681 (v2),
   https://arxiv.org/abs/2604.00681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2604_00681.TorusRegularity
public import Papers.arxiv_2604_00681.TimeMollifiers

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-Time Cylinder Sobolev Spaces and Cylindrical du Bois–Reymond

Develops the parabolic space-time functional framework on `Q × (0, T)` (`Q = (-1/2, 1/2)^d`)
representing `𝕋^d × (0, T)` for Section 4 (`Theorem 1.10`) of
*Weak-Strong Uniqueness for Second-Order Mean-Field Games*:

1. Cylinder set `cylinderSet d T`, product measure `cylinderMeasure d T`, finite measure,
   Fubini/Tonelli slice properties, and exponent monotonicity.
2. Cylindrical `C^n` periodic-in-space test spaces (`IsCylinderContDiff`, `IsCylinderCompactTest`),
   spatial and temporal differential operators, and smooth cutoff `timeCutOff`.
3. Weak spatial gradient (`HasCylinderWeakGrad`), weak time derivative
   (`HasCylinderWeakTimeDeriv`), weak spatial Hessian (`HasCylinderWeakHessian`),
   `L^p(0, T; W^{1,p})`, `W^{1,p}(𝕋^d × (0, T))`, `L^p(0, T; W^{2,p})`, and
   `W^{1,p}(0, T; L^p) ∩ L^p(0, T; W^{2,p})` spaces with norms, closure properties, and
   cylindrical du Bois–Reymond (`ae_eq_zero_of_integral_cylinder_contDiff_eq_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_00681

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

/-! ### 1. Cylinder Domain, Product Measure, and Fubini Properties -/

section CylinderDomain

/-- Space-time cylinder `Q × (0, T)` inside `Euc d × ℝ`. -/
@[expose] def cylinderSet (d : ℕ) (T : ℝ) : Set (Euc d × ℝ) :=
  unitCube d ×ˢ Set.Ioo 0 T

/-- Product measure `(torusMeasure d).prod (volume.restrict (0, T))` on `Euc d × ℝ`. -/
@[expose] def cylinderMeasure (d : ℕ) (T : ℝ) : Measure (Euc d × ℝ) :=
  (torusMeasure d).prod (volume.restrict (Set.Ioo 0 T))

theorem measurableSet_cylinderSet (d : ℕ) (T : ℝ) : MeasurableSet (cylinderSet d T) :=
  (measurableSet_unitCube d).prod measurableSet_Ioo

theorem cylinderMeasure_eq_restrict (d : ℕ) (T : ℝ) :
    cylinderMeasure d T = volume.restrict (cylinderSet d T) := by
  simp only [cylinderMeasure, torusMeasure, cylinderSet, Measure.prod_restrict]
  rw [← Measure.volume_eq_prod]

@[simp]
theorem setIntegral_cylinderSet_eq_cylinder {d : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Euc d × ℝ → E) :
    ∫ p in cylinderSet d T, f p = ∫ p, f p ∂cylinderMeasure d T := by
  rw [cylinderMeasure_eq_restrict]

theorem cylinderMeasure_univ {d : ℕ} {T : ℝ} (_hT : 0 ≤ T) :
    cylinderMeasure d T Set.univ = ENNReal.ofReal T := by
  rw [cylinderMeasure, ← Set.univ_prod_univ, Measure.prod_prod]
  have h1 : torusMeasure d Set.univ = 1 := by simp
  have h2 : volume.restrict (Set.Ioo 0 T) Set.univ = ENNReal.ofReal T := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo, sub_zero]
  rw [h1, h2, one_mul]

instance instIsFiniteMeasure_cylinderMeasure (d : ℕ) (T : ℝ) :
    IsFiniteMeasure (cylinderMeasure d T) := by
  refine ⟨?_⟩
  rw [cylinderMeasure, ← Set.univ_prod_univ, Measure.prod_prod]
  have h1 : torusMeasure d Set.univ < ⊤ := by simp
  have h2 : volume.restrict (Set.Ioo 0 T) Set.univ < ⊤ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top h1 h2

theorem eLpNorm_mono_exponent_cylinderMeasure {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {E : Type*} [NormedAddCommGroup E] {p q : ℝ≥0∞} (hpq : p ≤ q)
    {f : Euc d × ℝ → E} (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    eLpNorm f p (cylinderMeasure d T) ≤
      ENNReal.ofReal T ^ (p.toReal⁻¹ - q.toReal⁻¹) * eLpNorm f q (cylinderMeasure d T) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf
  rw [cylinderMeasure_univ hT] at h
  simpa [mul_comm, one_div] using h

theorem MemLp.mono_exponent_cylinderMeasure {d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    {p q : ℝ≥0∞} (hpq : p ≤ q) {f : Euc d × ℝ → E} (hf : MemLp f q (cylinderMeasure d T)) :
    MemLp f p (cylinderMeasure d T) :=
  hf.mono_exponent hpq

theorem integral_cylinderSet_eq {d : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Euc d × ℝ → E}
    (hf : Integrable f (cylinderMeasure d T)) :
    ∫ p in cylinderSet d T, f p =
      ∫ t in Set.Ioo 0 T, ∫ x in unitCube d, f (x, t) := by
  rw [setIntegral_cylinderSet_eq_cylinder]
  simpa [cylinderMeasure, torusMeasure] using integral_prod_symm f hf

theorem integral_cylinderSet_eq_space_time {d : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Euc d × ℝ → E}
    (hf : Integrable f (cylinderMeasure d T)) :
    ∫ p in cylinderSet d T, f p =
      ∫ x in unitCube d, ∫ t in Set.Ioo 0 T, f (x, t) := by
  rw [setIntegral_cylinderSet_eq_cylinder]
  simpa [cylinderMeasure, torusMeasure] using integral_prod f hf

private lemma memLp_iff_integrable_norm_rpow' {α E : Type*} {m0 : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    MemLp f p μ ↔ Integrable (fun z ↦ ‖f z‖ ^ p.toReal) μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hm : AEStronglyMeasurable (fun z ↦ ‖f z‖ ^ p.toReal) μ :=
    (hf.norm.aemeasurable.pow_const p.toReal).aestronglyMeasurable
  have hfin : (∫⁻ z, ‖‖f z‖ ^ p.toReal‖ₑ ∂μ) = ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂μ := by
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  have hiff : eLpNorm f p μ < (∞ : ℝ≥0∞) ↔ HasFiniteIntegral (fun z ↦ ‖f z‖ ^ p.toReal) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf, HasFiniteIntegral, hfin,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp_pos)]
  exact ⟨fun h ↦ ⟨hm, hiff.mp (memLp_iff.mp h)⟩,
    fun h ↦ memLp_iff.mpr (hiff.mpr h.hasFiniteIntegral)⟩

theorem MemLp.ae_slice_memLp {d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp_top : p ≠ (∞ : ℝ≥0∞)) {f : Euc d × ℝ → E}
    (hf : MemLp f p (cylinderMeasure d T)) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemLp (fun x ↦ f (x, t)) p (torusMeasure d) := by
  by_cases hp0 : p = 0
  · subst hp0
    exact hf.aestronglyMeasurable.prodMk_right.mono fun _ ht ↦
      memLp_zero_iff_aestronglyMeasurable.mpr ht
  have hpow : Integrable (fun z : Euc d × ℝ ↦ ‖f z‖ ^ p.toReal) (cylinderMeasure d T) :=
    (memLp_iff_integrable_norm_rpow' hp0 hp_top hf.aestronglyMeasurable).mp hf
  have hae_asm : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      AEStronglyMeasurable (fun x ↦ f (x, t)) (torusMeasure d) :=
    hf.aestronglyMeasurable.prodMk_right
  have hae_int : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ ‖f (x, t)‖ ^ p.toReal) (torusMeasure d) :=
    ((integrable_prod_iff' hpow.aestronglyMeasurable).mp hpow).1
  filter_upwards [hae_asm, hae_int] with t ht_m ht_i
  exact (memLp_iff_integrable_norm_rpow' hp0 hp_top ht_m).mpr ht_i

theorem MemLp.eLpNorm_slice_memLp {d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞)) {f : Euc d × ℝ → E}
    (hf : MemLp f p (cylinderMeasure d T)) :
    Integrable (fun t : ℝ ↦ (eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d)).toReal ^ p.toReal)
      (volume.restrict (Set.Ioo 0 T)) ∧
    ∫ t in Set.Ioo 0 T, (eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d)).toReal ^ p.toReal =
      (eLpNorm f p (cylinderMeasure d T)).toReal ^ p.toReal := by
  have hpow : Integrable (fun z : Euc d × ℝ ↦ ‖f z‖ ^ p.toReal) (cylinderMeasure d T) :=
    (memLp_iff_integrable_norm_rpow' hp0 hp_top hf.aestronglyMeasurable).mp hf
  have hint_x := (integrable_prod_iff' hpow.aestronglyMeasurable).mp hpow
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hslice_eq : (fun t ↦ (eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d)).toReal ^ p.toReal) =ᵐ[
      volume.restrict (Set.Ioo 0 T)] fun t ↦ ∫ x in unitCube d, ‖f (x, t)‖ ^ p.toReal := by
    have hae_m : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        AEStronglyMeasurable (fun x ↦ f (x, t)) (torusMeasure d) :=
      hf.aestronglyMeasurable.prodMk_right
    filter_upwards [hint_x.1, hae_m] with t ht_i ht_m
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top ht_m, ← ENNReal.toReal_rpow,
      one_div, Real.rpow_inv_rpow ENNReal.toReal_nonneg hp_pos.ne']
    have h_eq := ofReal_integral_eq_lintegral_ofReal ht_i
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
    have h_enorm : (∫⁻ x, ENNReal.ofReal (‖f (x, t)‖ ^ p.toReal) ∂torusMeasure d) =
        ∫⁻ x, ‖f (x, t)‖ₑ ^ p.toReal ∂torusMeasure d := by
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
    rw [← h_enorm, ← h_eq, ENNReal.toReal_ofReal (integral_nonneg fun x ↦
      Real.rpow_nonneg (norm_nonneg _) _), torusMeasure_eq]
  have hI_int : Integrable (fun t ↦ ∫ x in unitCube d, ‖f (x, t)‖ ^ p.toReal)
      (volume.restrict (Set.Ioo 0 T)) := by
    simpa [torusMeasure, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hint_x.2
  refine ⟨hI_int.congr hslice_eq.symm, ?_⟩
  rw [integral_congr_ae hslice_eq, ← integral_cylinderSet_eq hpow,
    setIntegral_cylinderSet_eq_cylinder,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, one_div, Real.rpow_inv_rpow ENNReal.toReal_nonneg hp_pos.ne']
  have h_eq := ofReal_integral_eq_lintegral_ofReal hpow
    (ae_of_all _ fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have h_enorm : (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ p.toReal) ∂cylinderMeasure d T) =
      ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂cylinderMeasure d T := by
    refine lintegral_congr fun z ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  rw [← h_enorm, ← h_eq, ENNReal.toReal_ofReal (integral_nonneg fun z ↦
    Real.rpow_nonneg (norm_nonneg _) _)]

end CylinderDomain

/-! ### 2. Cylindrical Smooth Periodic Calculus and Test Functions -/

section CylinderSmoothCalculus

/-- `C^n` function on `Euc d × ℝ` that is `1`-periodic in the spatial variable `x ∈ Euc d`. -/
@[expose] def IsCylinderContDiff {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (_T : ℝ) (n : WithTop ℕ∞) (f : Euc d × ℝ → F) : Prop :=
  ContDiff ℝ n f ∧ ∀ (x : Euc d) (t : ℝ) (k : Fin d → ℤ), f (x + intVec k, t) = f (x, t)

/-- Smooth test function on `Euc d × ℝ`, `1`-periodic in `x`, vanishing near `t = 0` and
`t = T`. -/
@[expose] def IsCylinderCompactTest {d : ℕ} (T : ℝ) (φ : Euc d × ℝ → ℝ) : Prop :=
  IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
    ∃ ε > 0, ∀ (x : Euc d) (t : ℝ), t ≤ ε ∨ T - ε ≤ t → φ (x, t) = 0

/-- Spatial `i`-th partial derivative of `f : Euc d × ℝ → ℝ`. -/
@[expose] def cylPartialDeriv {d : ℕ} (i : Fin d) (f : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ partialDeriv i (fun y ↦ f (y, p.2)) p.1

/-- Spatial gradient `D_x f` of `f : Euc d × ℝ → ℝ`. -/
@[expose] def cylGrad {d : ℕ} (f : Euc d × ℝ → ℝ) : Euc d × ℝ → Euc d :=
  fun p ↦ ∇ (fun y ↦ f (y, p.2)) p.1

/-- Spatial divergence `div_x u` of `u : Euc d × ℝ → Euc d`. -/
@[expose] def cylSpatialDiv {d : ℕ} (u : Euc d × ℝ → Euc d) : Euc d × ℝ → ℝ :=
  fun p ↦ spatialDiv (fun y ↦ u (y, p.2)) p.1

/-- Spatial Laplacian `Δ_x f` of `f : Euc d × ℝ → ℝ`. -/
@[expose] def cylLaplacian {d : ℕ} (f : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ Δ (fun y ↦ f (y, p.2)) p.1

/-- Time partial derivative `∂_t f` of `f : Euc d × ℝ → ℝ`. -/
@[expose] def cylTimeDeriv {d : ℕ} (f : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ deriv (fun s ↦ f (p.1, s)) p.2

theorem IsCylinderContDiff.of_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {m n : WithTop ℕ∞} (hmn : m ≤ n) {f : Euc d × ℝ → F}
    (hf : IsCylinderContDiff T n f) : IsCylinderContDiff T m f :=
  ⟨hf.1.of_le hmn, hf.2⟩

theorem IsCylinderContDiff.slice {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {n : WithTop ℕ∞} {f : Euc d × ℝ → F} (hf : IsCylinderContDiff T n f) (t : ℝ) :
    IsPeriodicContDiff n (fun x ↦ f (x, t)) :=
  ⟨hf.1.comp (contDiff_id.prodMk contDiff_const), fun x k ↦ hf.2 x t k⟩

theorem IsCylinderContDiff.add {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {n : WithTop ℕ∞} {f g : Euc d × ℝ → F}
    (hf : IsCylinderContDiff T n f) (hg : IsCylinderContDiff T n g) :
    IsCylinderContDiff T n (fun p ↦ f p + g p) :=
  ⟨hf.1.add hg.1, fun x t k ↦ by simp [hf.2 x t k, hg.2 x t k]⟩

theorem IsCylinderContDiff.sub {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {n : WithTop ℕ∞} {f g : Euc d × ℝ → F}
    (hf : IsCylinderContDiff T n f) (hg : IsCylinderContDiff T n g) :
    IsCylinderContDiff T n (fun p ↦ f p - g p) :=
  ⟨hf.1.sub hg.1, fun x t k ↦ by simp [hf.2 x t k, hg.2 x t k]⟩

theorem IsCylinderContDiff.smul {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {n : WithTop ℕ∞} {f : Euc d × ℝ → F} (c : ℝ) (hf : IsCylinderContDiff T n f) :
    IsCylinderContDiff T n (fun p ↦ c • f p) :=
  ⟨hf.1.const_smul c, fun x t k ↦ by simp [hf.2 x t k]⟩

theorem IsCylinderContDiff.mul {d : ℕ} {T : ℝ} {n : WithTop ℕ∞} {f g : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T n f) (hg : IsCylinderContDiff T n g) :
    IsCylinderContDiff T n (fun p ↦ f p * g p) :=
  ⟨hf.1.mul hg.1, fun x t k ↦ by simp [hf.2 x t k, hg.2 x t k]⟩

private lemma exists_intVec_sub_mem_closure_unitCube {d : ℕ} (x : Euc d) :
    ∃ k : Fin d → ℤ, x - intVec k ∈ closure (unitCube d) := by
  refine ⟨fun i ↦ ⌊x i + 1 / 2⌋, ?_⟩
  rw [closure_unitCube]
  intro i
  have h1 : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
  have h2 : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  change (x - intVec (fun j ↦ ⌊x j + 1 / 2⌋)) i ∈ Set.Icc (-1 / 2) (1 / 2)
  simp only [PiLp.sub_apply, intVec_apply, Set.mem_Icc]
  constructor <;> linarith

theorem IsCylinderContDiff.bounded_on_Icc {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ℝ} {n : WithTop ℕ∞} {f : Euc d × ℝ → F}
    (hf : IsCylinderContDiff T n f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Euc d, ∀ t ∈ Set.Icc 0 T, ‖f (x, t)‖ ≤ M := by
  by_cases hT : 0 ≤ T
  · let K : Set (Euc d × ℝ) := closure (unitCube d) ×ˢ Set.Icc 0 T
    have hK : IsCompact K := (isCompact_closure_unitCube d).prod isCompact_Icc
    have hK_ne : K.Nonempty := by
      refine ⟨(0, 0), subset_closure ?_, Set.left_mem_Icc.mpr hT⟩
      intro i; norm_num
    obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hK_ne hf.1.continuous.norm.continuousOn
    refine ⟨max ‖f p₀‖ 0, le_max_right _ _, fun x t ht ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_intVec_sub_mem_closure_unitCube x
    have hmem : (x - intVec k, t) ∈ K := ⟨hk, ht⟩
    have hper : f (x, t) = f (x - intVec k, t) := by
      simpa [sub_add_cancel] using hf.2 (x - intVec k) t k
    rw [hper]
    exact (hp₀ hmem).trans (le_max_left _ _)
  · refine ⟨0, le_rfl, fun x t ht ↦ absurd (ht.1.trans ht.2) hT⟩

theorem IsCylinderContDiff.memLp_top {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ℝ} {n : WithTop ℕ∞} {f : Euc d × ℝ → F}
    (hf : IsCylinderContDiff T n f) : MemLp f (∞ : ℝ≥0∞) (cylinderMeasure d T) := by
  obtain ⟨M, _, hM⟩ := hf.bounded_on_Icc
  refine memLp_top_of_bound hf.1.continuous.aestronglyMeasurable M ?_
  rw [cylinderMeasure_eq_restrict, ae_restrict_iff' (measurableSet_cylinderSet d T)]
  exact ae_of_all _ fun ⟨x, t⟩ ⟨_, ht⟩ ↦ hM x t (Set.Ioo_subset_Icc_self ht)

theorem IsCylinderContDiff.memLp {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {n : WithTop ℕ∞} {f : Euc d × ℝ → F} (hf : IsCylinderContDiff T n f)
    (p : ℝ≥0∞) : MemLp f p (cylinderMeasure d T) :=
  hf.memLp_top.mono_exponent le_top

theorem IsCylinderContDiff.integrable {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ℝ} {n : WithTop ℕ∞} {f : Euc d × ℝ → F}
    (hf : IsCylinderContDiff T n f) : Integrable f (cylinderMeasure d T) :=
  memLp_one_iff_integrable.mp (hf.memLp 1)

theorem integrable_smul_cylinderContDiff {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : Euc d × ℝ → ℝ} {f : Euc d × ℝ → F}
    (hf : Integrable f (cylinderMeasure d T)) (hφ : IsCylinderContDiff T 0 φ) :
    Integrable (fun p ↦ φ p • f p) (cylinderMeasure d T) := by
  obtain ⟨M, _, hM⟩ := hφ.bounded_on_Icc
  have hm : AEStronglyMeasurable (fun p ↦ φ p • f p) (cylinderMeasure d T) :=
    hφ.1.continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable
  refine Integrable.mono' (hf.norm.const_mul M) hm ?_
  rw [cylinderMeasure_eq_restrict, ae_restrict_iff' (measurableSet_cylinderSet d T)]
  refine ae_of_all _ fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _)

theorem IsCylinderContDiff.partialDeriv {d : ℕ} {T : ℝ} {m : ℕ} {f : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T ((m + 1 : ℕ) : WithTop ℕ∞) f) (i : Fin d) :
    IsCylinderContDiff T (m : WithTop ℕ∞) (cylPartialDeriv i f) := by
  let e_i : Euc d × ℝ := (EuclideanSpace.single i (1 : ℝ), 0)
  have hderiv : cylPartialDeriv i f = fun p ↦ fderiv ℝ f p e_i := by
    funext p
    have h1 := (hf.1.differentiable (by simp) p).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Euc d ↦ (y, p.2))
        (ContinuousLinearMap.inl ℝ (Euc d) ℝ) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hfp := h1.comp p.1 h2
    have hfp' : fderiv ℝ (fun y ↦ f (y, p.2)) p.1 =
        (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ (Euc d) ℝ) := hfp.fderiv
    rw [cylPartialDeriv, partialDeriv_apply, hfp', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  rw [hderiv]
  refine ⟨(hf.1.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const, fun x t k ↦ ?_⟩
  have htr : HasFDerivAt (fun p : Euc d × ℝ ↦ f (p.1 + intVec k, p.2))
      (fderiv ℝ f (x + intVec k, t)) (x, t) := by
    have h1 := (hf.1.differentiable (by simp) (x + intVec k, t)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : Euc d × ℝ ↦ (p.1 + intVec k, p.2))
        (ContinuousLinearMap.id ℝ (Euc d × ℝ)) (x, t) :=
      (((hasFDerivAt_fst (p := (x, t))).add_const (intVec k)).prodMk
        (hasFDerivAt_snd (p := (x, t)))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact h1.comp (x, t) h2
  have heq : (fun p : Euc d × ℝ ↦ f (p.1 + intVec k, p.2)) = f := by
    funext ⟨y, s⟩; exact hf.2 y s k
  have hd : fderiv ℝ f (x, t) = fderiv ℝ f (x + intVec k, t) := by
    calc fderiv ℝ f (x, t) = fderiv ℝ (fun p : Euc d × ℝ ↦ f (p.1 + intVec k, p.2)) (x, t) :=
          by rw [heq]
      _ = fderiv ℝ f (x + intVec k, t) := htr.fderiv
  dsimp only
  rw [hd]

theorem IsCylinderContDiff.grad {d : ℕ} {T : ℝ} {m : ℕ} {f : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T ((m + 1 : ℕ) : WithTop ℕ∞) f) :
    IsCylinderContDiff T (m : WithTop ℕ∞) (cylGrad f) := by
  have heq : cylGrad f = fun p ↦ ∑ i : Fin d, cylPartialDeriv i f p •
      EuclideanSpace.single i (1 : ℝ) := by
    funext p
    ext i
    let proj := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
    change (cylGrad f p).ofLp i =
      proj (∑ j : Fin d, cylPartialDeriv j f p • EuclideanSpace.single j (1 : ℝ))
    rw [map_sum]
    dsimp [cylGrad, cylPartialDeriv, proj, EuclideanSpace.proj]
    rw [gradient_apply_eq_partialDeriv (fun y ↦ f (y, p.2)) p.1 i]
    simp [Pi.single_apply]
  rw [heq]
  refine ⟨ContDiff.sum fun i _ ↦ (hf.partialDeriv i).1.smul contDiff_const, fun x t k ↦ ?_⟩
  exact Finset.sum_congr rfl fun i _ ↦ by rw [(hf.partialDeriv i).2 x t k]

theorem IsCylinderContDiff.laplacian {d : ℕ} {T : ℝ} {m : ℕ} {f : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T ((m + 2 : ℕ) : WithTop ℕ∞) f) :
    IsCylinderContDiff T (m : WithTop ℕ∞) (cylLaplacian f) := by
  have heq : cylLaplacian f = fun p ↦ ∑ i : Fin d, cylPartialDeriv i (cylPartialDeriv i f) p := by
    funext p
    have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun y ↦ f (y, p.2)) p.1 :=
      ((hf.slice p.2).of_le (by exact_mod_cast (by omega : 2 ≤ m + 2))).1.contDiffAt
    rw [cylLaplacian, laplacian_eq_sum_partialDeriv_of_contDiffAt h2]
    rfl
  have hpd : ∀ i : Fin d,
      IsCylinderContDiff T ((m + 1 : ℕ) : WithTop ℕ∞) (cylPartialDeriv i f) := fun i ↦ by
    have : ((m + 2 : ℕ) : WithTop ℕ∞) = ((m + 1 + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    exact (hf.of_le (by rw [this])).partialDeriv i
  rw [heq]
  refine ⟨ContDiff.sum fun i _ ↦ ((hpd i).partialDeriv i).1, fun x t k ↦ ?_⟩
  exact Finset.sum_congr rfl fun i _ ↦ ((hpd i).partialDeriv i).2 x t k

theorem IsCylinderContDiff.timeDeriv {d : ℕ} {T : ℝ} {m : ℕ} {f : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T ((m + 1 : ℕ) : WithTop ℕ∞) f) :
    IsCylinderContDiff T (m : WithTop ℕ∞) (cylTimeDeriv f) := by
  let et : Euc d × ℝ := (0, 1)
  have hderiv : cylTimeDeriv f = fun p ↦ fderiv ℝ f p et := by
    funext p
    have h1 := (hf.1.differentiable (by simp) p).hasFDerivAt
    have hg : HasFDerivAt (fun s : ℝ ↦ (p.1, s)) (ContinuousLinearMap.inr ℝ (Euc d) ℝ) p.2 :=
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).congr_fderiv
        (by ext s <;> simp)
    have hd := (h1.comp p.2 hg).hasDerivAt.deriv
    dsimp only [cylTimeDeriv]
    simpa [Function.comp_def, ContinuousLinearMap.inr_apply, et] using hd
  rw [hderiv]
  refine ⟨(hf.1.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const, fun x t k ↦ ?_⟩
  have htr : HasFDerivAt (fun p : Euc d × ℝ ↦ f (p.1 + intVec k, p.2))
      (fderiv ℝ f (x + intVec k, t)) (x, t) := by
    have h1 := (hf.1.differentiable (by simp) (x + intVec k, t)).hasFDerivAt
    have h2 : HasFDerivAt (fun p : Euc d × ℝ ↦ (p.1 + intVec k, p.2))
        (ContinuousLinearMap.id ℝ (Euc d × ℝ)) (x, t) :=
      (((hasFDerivAt_fst (p := (x, t))).add_const (intVec k)).prodMk
        (hasFDerivAt_snd (p := (x, t)))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact h1.comp (x, t) h2
  have heq : (fun p : Euc d × ℝ ↦ f (p.1 + intVec k, p.2)) = f := by
    funext ⟨y, s⟩; exact hf.2 y s k
  have hd : fderiv ℝ f (x, t) = fderiv ℝ f (x + intVec k, t) := by
    calc fderiv ℝ f (x, t) = fderiv ℝ (fun p : Euc d × ℝ ↦ f (p.1 + intVec k, p.2)) (x, t) :=
          by rw [heq]
      _ = fderiv ℝ f (x + intVec k, t) := htr.fderiv
  dsimp only
  rw [hd]

theorem IsCylinderContDiff.timeDeriv_of_top {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (cylTimeDeriv f) := by
  have htop : ∀ m : ℕ, IsCylinderContDiff T (m : WithTop ℕ∞) (cylTimeDeriv f) := fun m ↦
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).timeDeriv
  refine ⟨contDiff_infty.mpr fun m ↦ (htop m).1, fun x t k ↦ (htop 0).2 x t k⟩

theorem IsCylinderContDiff.grad_of_top {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (cylGrad f) := by
  have htop : ∀ m : ℕ, IsCylinderContDiff T (m : WithTop ℕ∞) (cylGrad f) := fun m ↦
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).grad
  refine ⟨contDiff_infty.mpr fun m ↦ (htop m).1, fun x t k ↦ (htop 0).2 x t k⟩

theorem IsCylinderContDiff.laplacian_of_top {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (cylLaplacian f) := by
  have htop : ∀ m : ℕ, IsCylinderContDiff T (m : WithTop ℕ∞) (cylLaplacian f) := fun m ↦
    (hf.of_le (WithTop.coe_le_coe.mpr le_top)).laplacian
  refine ⟨contDiff_infty.mpr fun m ↦ (htop m).1, fun x t k ↦ (htop 0).2 x t k⟩

private def timeCutOffBump (T ε : ℝ) (hε : 0 < ε) (h2 : ε < T / 2) :
    ContDiffBump (T / 2 : ℝ) :=
  ⟨T / 2 - ε, T / 2 - ε / 2, by linarith, by linarith⟩

/-- Smooth temporal cutoff `χ ∈ C^∞(ℝ)` supported in `(0, T)` and equal to `1` on
`[ε, T - ε]`. -/
def timeCutOff (T ε : ℝ) (hε : 0 < ε) (h2 : ε < T / 2) : ℝ → ℝ :=
  timeCutOffBump T ε hε h2

theorem contDiff_timeCutOff {T ε : ℝ} (hε : 0 < ε) (h2 : ε < T / 2) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (timeCutOff T ε hε h2) := by
  unfold timeCutOff
  exact (timeCutOffBump T ε hε h2).contDiff (n := (⊤ : ℕ∞))

theorem timeCutOff_nonneg {T ε : ℝ} (hε : 0 < ε) (h2 : ε < T / 2) (t : ℝ) :
    0 ≤ timeCutOff T ε hε h2 t := by
  unfold timeCutOff
  exact (timeCutOffBump T ε hε h2).nonneg

theorem timeCutOff_le_one {T ε : ℝ} (hε : 0 < ε) (h2 : ε < T / 2) (t : ℝ) :
    timeCutOff T ε hε h2 t ≤ 1 := by
  unfold timeCutOff
  exact (timeCutOffBump T ε hε h2).le_one

theorem timeCutOff_eq_one {T ε : ℝ} (hε : 0 < ε) (h2 : ε < T / 2) {t : ℝ}
    (ht1 : ε ≤ t) (ht2 : t ≤ T - ε) : timeCutOff T ε hε h2 t = 1 := by
  unfold timeCutOff
  refine (timeCutOffBump T ε hε h2).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp [timeCutOffBump]
  constructor <;> linarith

theorem timeCutOff_eq_zero {T ε : ℝ} (hε : 0 < ε) (h2 : ε < T / 2) {t : ℝ}
    (ht : t ≤ ε / 2 ∨ T - ε / 2 ≤ t) : timeCutOff T ε hε h2 t = 0 := by
  unfold timeCutOff
  refine Function.notMem_support.mp ?_
  rw [(timeCutOffBump T ε hε h2).support_eq, Metric.mem_ball, Real.dist_eq, not_lt]
  dsimp [timeCutOffBump]
  rcases ht with h1 | h1
  · exact (neg_le_abs _).trans' (by linarith)
  · exact (le_abs_self _).trans' (by linarith)

theorem isCylinderCompactTest_mul_timeCutOff {d : ℕ} {T ε : ℝ} (hε : 0 < ε) (h2 : ε < T / 2)
    {φ : Euc d × ℝ → ℝ} (hφ : IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    IsCylinderCompactTest T (fun p ↦ φ p * timeCutOff T ε hε h2 p.2) := by
  refine ⟨⟨hφ.1.mul ((contDiff_timeCutOff hε h2).comp contDiff_snd), fun x t k ↦ by
    simp [hφ.2 x t k]⟩, ε / 2, half_pos hε, fun x t ht ↦ ?_⟩
  dsimp only
  rw [timeCutOff_eq_zero hε h2 ht, mul_zero]

theorem isCylinderCompactTest_prod_mul {d : ℕ} {T : ℝ} {φx : Euc d → ℝ} {θ : ℝ → ℝ}
    (hφx : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φx)
    (hθ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ)
    (hsupp : ∃ ε > 0, ∀ t : ℝ, t ≤ ε ∨ T - ε ≤ t → θ t = 0) :
    IsCylinderCompactTest T (fun p ↦ φx p.1 * θ p.2) := by
  obtain ⟨ε, hε, hε_eq⟩ := hsupp
  refine ⟨⟨(hφx.1.comp contDiff_fst).mul (hθ.comp contDiff_snd), fun x t k ↦ by
    simp [hφx.2 x k]⟩, ε, hε, fun x t ht ↦ by simp [hε_eq t ht]⟩

theorem integral_cylinderSet_mul_cylPartialDeriv_eq_neg {d : ℕ} {T : ℝ}
    {f g : Euc d × ℝ → ℝ} (hf : IsCylinderContDiff T 1 f) (hg : IsCylinderContDiff T 1 g)
    (i : Fin d) :
    ∫ p in cylinderSet d T, f p * cylPartialDeriv i g p =
      - ∫ p in cylinderSet d T, cylPartialDeriv i f p * g p := by
  have hint1 : Integrable (fun p ↦ f p * cylPartialDeriv i g p) (cylinderMeasure d T) :=
    ((hf.of_le bot_le).mul (hg.partialDeriv i)).integrable
  have hint2 : Integrable (fun p ↦ cylPartialDeriv i f p * g p) (cylinderMeasure d T) :=
    ((hf.partialDeriv i).mul (hg.of_le bot_le)).integrable
  rw [integral_cylinderSet_eq hint1, integral_cylinderSet_eq hint2, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  exact integral_mul_partialDeriv_eq_neg (hf.slice t) (hg.slice t) i

theorem integral_cylinderSet_mul_cylTimeDeriv_eq {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f g : Euc d × ℝ → ℝ} (hf : IsCylinderContDiff T 1 f) (hg : IsCylinderContDiff T 1 g) :
    ∫ p in cylinderSet d T, (f p * cylTimeDeriv g p + cylTimeDeriv f p * g p) =
      (∫ x in unitCube d, f (x, T) * g (x, T)) - ∫ x in unitCube d, f (x, 0) * g (x, 0) := by
  have hft := hf.timeDeriv
  have hgt := hg.timeDeriv
  have hint_sum : Integrable (fun p ↦ f p * cylTimeDeriv g p + cylTimeDeriv f p * g p)
      (cylinderMeasure d T) :=
    (((hf.of_le bot_le).mul hgt).add (hft.mul (hg.of_le bot_le))).integrable
  rw [integral_cylinderSet_eq_space_time hint_sum]
  have hfT : IsPeriodicContDiff 1 (fun x ↦ f (x, T)) := hf.slice T
  have hgT : IsPeriodicContDiff 1 (fun x ↦ g (x, T)) := hg.slice T
  have hf0 : IsPeriodicContDiff 1 (fun x ↦ f (x, 0)) := hf.slice 0
  have hg0 : IsPeriodicContDiff 1 (fun x ↦ g (x, 0)) := hg.slice 0
  have hT_int : Integrable (fun x ↦ f (x, T) * g (x, T)) (torusMeasure d) :=
    ((hfT.of_le bot_le).mul (hgT.of_le bot_le)).integrable
  have h0_int : Integrable (fun x ↦ f (x, 0) * g (x, 0)) (torusMeasure d) :=
    ((hf0.of_le bot_le).mul (hg0.of_le bot_le)).integrable
  simp_rw [← torusMeasure_eq]
  rw [← integral_sub hT_int h0_int]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
  have hder : ∀ t : ℝ, HasDerivAt (fun s ↦ f (x, s) * g (x, s))
      (f (x, t) * cylTimeDeriv g (x, t) + cylTimeDeriv f (x, t) * g (x, t)) t := fun t ↦ by
    have hfd : HasDerivAt (fun s ↦ f (x, s)) (cylTimeDeriv f (x, t)) t := by
      have hc : ContDiff ℝ 1 (fun s ↦ f (x, s)) :=
        hf.1.comp (contDiff_const.prodMk contDiff_id)
      exact (hc.differentiable one_ne_zero t).hasDerivAt
    have hgd : HasDerivAt (fun s ↦ g (x, s)) (cylTimeDeriv g (x, t)) t := by
      have hc : ContDiff ℝ 1 (fun s ↦ g (x, s)) :=
        hg.1.comp (contDiff_const.prodMk contDiff_id)
      exact (hc.differentiable one_ne_zero t).hasDerivAt
    convert hfd.mul hgd using 1
    ring
  have hcont : Continuous (fun t ↦ f (x, t) * cylTimeDeriv g (x, t) +
      cylTimeDeriv f (x, t) * g (x, t)) :=
    (((hf.of_le bot_le).mul hgt).add (hft.mul (hg.of_le bot_le))).1.continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hder t) (hcont.intervalIntegrable 0 T)

end CylinderSmoothCalculus

/-! ### 3. Cylindrical Weak Derivatives, Sobolev Spaces, and du Bois–Reymond -/

section CylinderWeakDerivatives

/-- `g : Euc d × ℝ → Euc d` is the weak spatial gradient of `f` on `𝕋^d × (0, T)`. -/
@[expose] def HasCylinderWeakGrad {d : ℕ} (T : ℝ) (f : Euc d × ℝ → ℝ)
    (g : Euc d × ℝ → Euc d) : Prop :=
  Integrable f (cylinderMeasure d T) ∧
  Integrable g (cylinderMeasure d T) ∧
  ∀ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest T φ →
    ∫ p in cylinderSet d T, f p • cylGrad φ p = - ∫ p in cylinderSet d T, φ p • g p

/-- `gt : Euc d × ℝ → ℝ` is the weak time derivative of `f` on `𝕋^d × (0, T)`. -/
@[expose] def HasCylinderWeakTimeDeriv {d : ℕ} (T : ℝ) (f gt : Euc d × ℝ → ℝ) : Prop :=
  Integrable f (cylinderMeasure d T) ∧
  Integrable gt (cylinderMeasure d T) ∧
  ∀ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest T φ →
    ∫ p in cylinderSet d T, (f p * cylTimeDeriv φ p + gt p * φ p) = 0

/-- `(g, H)` is the weak spatial gradient and weak spatial Hessian of `f` on `𝕋^d × (0, T)`. -/
@[expose] def HasCylinderWeakHessian {d : ℕ} (T : ℝ) (f : Euc d × ℝ → ℝ) (g : Euc d × ℝ → Euc d)
    (H : Euc d × ℝ → Fin d → Fin d → ℝ) : Prop :=
  HasCylinderWeakGrad T f g ∧
  Integrable H (cylinderMeasure d T) ∧
  ∀ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest T φ → ∀ i j : Fin d,
    ∫ p in cylinderSet d T, g p i * cylPartialDeriv j φ p =
      - ∫ p in cylinderSet d T, φ p * H p i j

/-- Chosen weak spatial gradient of `f` on `𝕋^d × (0, T)`. -/
def cylWeakGrad {d : ℕ} (T : ℝ) (f : Euc d × ℝ → ℝ) : Euc d × ℝ → Euc d := by
  classical
  exact if h : ∃ g : Euc d × ℝ → Euc d, HasCylinderWeakGrad T f g then Classical.choose h else 0

/-- Chosen weak time derivative of `f` on `𝕋^d × (0, T)`. -/
def cylWeakTimeDeriv {d : ℕ} (T : ℝ) (f : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ := by
  classical
  exact if h : ∃ gt : Euc d × ℝ → ℝ, HasCylinderWeakTimeDeriv T f gt
    then Classical.choose h else 0

/-- Chosen weak spatial Hessian of `f` on `𝕋^d × (0, T)`. -/
def cylWeakHessian {d : ℕ} (T : ℝ) (f : Euc d × ℝ → ℝ) : Euc d × ℝ → Fin d → Fin d → ℝ := by
  classical
  exact if h : ∃ (g : Euc d × ℝ → Euc d) (H : Euc d × ℝ → Fin d → Fin d → ℝ),
      HasCylinderWeakHessian T f g H
    then Classical.choose (Classical.choose_spec h) else 0

/-- Weak spatial Laplacian `Δ_x f = ∑_i (D²_x f)_{ii}` on `𝕋^d × (0, T)`. -/
@[expose] def cylWeakLaplacian {d : ℕ} (T : ℝ) (f : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ ∑ i : Fin d, cylWeakHessian T f p i i

private def periodizeCylinderCompact {d : ℕ} (φ : Euc d × ℝ → ℝ) (p : Euc d × ℝ) : ℝ :=
  ∑' k : Fin d → ℤ, φ (p.1 - intVec k, p.2)

private lemma cylinder_translate_disjoint {d : ℕ} {x : Euc d} {k₁ k₂ : Fin d → ℤ}
    (h₁ : x - intVec k₁ ∈ unitCube d) (h₂ : x - intVec k₂ ∈ unitCube d) : k₁ = k₂ := by
  ext i
  have ha := h₁ i; have hb := h₂ i
  simp only [PiLp.sub_apply, intVec_apply, Set.mem_Ioo] at ha hb
  have hr : |(k₁ i : ℝ) - (k₂ i : ℝ)| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hlt : |k₁ i - k₂ i| < 1 := by exact_mod_cast hr
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hlt)

private lemma periodizeCylinderCompact_eq_on {d : ℕ} {T : ℝ} {φ : Euc d × ℝ → ℝ}
    (hsupp : Function.support φ ⊆ cylinderSet d T) {p : Euc d × ℝ} (hp : p ∈ cylinderSet d T) :
    periodizeCylinderCompact φ p = φ p := by
  unfold periodizeCylinderCompact
  rw [tsum_eq_single (0 : Fin d → ℤ)]
  · simp
  · intro k hk
    by_contra hne
    have hmem : (p.1 - intVec k, p.2) ∈ cylinderSet d T :=
      hsupp (Function.mem_support.mpr hne)
    exact hk (cylinder_translate_disjoint hmem.1 (by simpa using hp.1))

private lemma isCylinderCompactTest_periodize {d : ℕ} {T : ℝ} (hT : 0 < T)
    {φ : Euc d × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (htsupp : tsupport φ ⊆ cylinderSet d T) :
    IsCylinderCompactTest T (periodizeCylinderCompact φ) := by
  have hsupp : Function.support φ ⊆ cylinderSet d T := (subset_tsupport φ).trans htsupp
  have hper : ∀ (x : Euc d) (t : ℝ) (k : Fin d → ℤ),
      periodizeCylinderCompact φ (x + intVec k, t) = periodizeCylinderCompact φ (x, t) := by
    intro x t m
    unfold periodizeCylinderCompact
    rw [← (Equiv.subRight m).tsum_eq (fun k ↦ φ (x - intVec k, t))]
    refine tsum_congr fun k ↦ ?_
    have hvec : x + intVec m - intVec k = x - intVec (Equiv.subRight m k) := by
      ext i; simp [intVec_apply, Equiv.subRight]; ring
    rw [hvec]
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (periodizeCylinderCompact φ) := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    let S : Finset (Fin d → ℤ) :=
      Fintype.piFinset fun i : Fin d ↦ Finset.Icc (⌊p₀.1 i⌋ - 2) (⌈p₀.1 i⌉ + 2)
    have heq : periodizeCylinderCompact φ =ᶠ[𝓝 p₀]
        fun p ↦ ∑ k ∈ S, φ (p.1 - intVec k, p.2) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds p₀ zero_lt_one) fun p hp ↦ ?_
      unfold periodizeCylinderCompact
      refine tsum_eq_sum fun k hk ↦ ?_
      by_contra hne
      have hmem : (p.1 - intVec k, p.2) ∈ cylinderSet d T := hsupp (Function.mem_support.mpr hne)
      apply hk
      simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hyx : |p.1 i - p₀.1 i| < 1 := by
        have h1 : ‖p.1 - p₀.1‖ ≤ dist p p₀ := by
          rw [dist_eq_norm]
          exact le_max_left _ _
        have hle : ‖(p.1 - p₀.1) i‖ ≤ ‖p.1 - p₀.1‖ := PiLp.norm_apply_le _ i
        exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using hle.trans h1)
          (Metric.mem_ball.mp hp)
      have hcube := hmem.1 i
      simp only [PiLp.sub_apply, intVec_apply, Set.mem_Ioo] at hcube
      have hfl : (⌊p₀.1 i⌋ : ℝ) ≤ p₀.1 i := Int.floor_le _
      have hcl : p₀.1 i ≤ (⌈p₀.1 i⌉ : ℝ) := Int.le_ceil _
      have hk1 : (⌊p₀.1 i⌋ - 2 : ℝ) < (k i : ℝ) := by linarith [(abs_lt.mp hyx).1]
      have hk2 : (k i : ℝ) < (⌈p₀.1 i⌉ + 2 : ℝ) := by linarith [(abs_lt.mp hyx).2]
      exact ⟨le_of_lt (by exact_mod_cast hk1), le_of_lt (by exact_mod_cast hk2)⟩
    have hsum : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : Euc d × ℝ ↦ ∑ k ∈ S, φ (p.1 - intVec k, p.2)) :=
      ContDiff.sum fun k _ ↦ hφ.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
    exact hsum.contDiffAt.congr_of_eventuallyEq heq
  let K : Set ℝ := Prod.snd '' tsupport φ
  have hK : IsCompact K := hc.image continuous_snd
  have hK_sub : K ⊆ Set.Ioo 0 T := by
    rintro t ⟨p, hp, rfl⟩
    exact (htsupp hp).2
  obtain ⟨ε, hε, hε_sub⟩ : ∃ ε > 0, K ⊆ Set.Ioo ε (T - ε) := by
    by_cases hKe : K = ∅
    · refine ⟨T / 4, by linarith, ?_⟩; rw [hKe]; exact Set.empty_subset _
    have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
    obtain ⟨tmin, htmin_m, htmin⟩ := hK.exists_isMinOn hKne continuousOn_id
    obtain ⟨tmax, htmax_m, htmax⟩ := hK.exists_isMaxOn hKne continuousOn_id
    have htmin0 : 0 < tmin := (hK_sub htmin_m).1
    have htmaxT : tmax < T := (hK_sub htmax_m).2
    refine ⟨min tmin (T - tmax) / 2, by positivity, fun t ht ↦ ?_⟩
    have h1 : tmin ≤ t := htmin ht
    have h2 : t ≤ tmax := htmax ht
    have hm1 : min tmin (T - tmax) / 2 < tmin := by linarith [min_le_left tmin (T - tmax)]
    have hm2 : min tmin (T - tmax) / 2 < T - tmax := by linarith [min_le_right tmin (T - tmax)]
    exact ⟨hm1.trans_le h1, by linarith⟩
  refine ⟨⟨hcd, hper⟩, ε, hε, fun x t ht ↦ ?_⟩
  unfold periodizeCylinderCompact
  have hz : ∀ k : Fin d → ℤ, φ (x - intVec k, t) = 0 := fun k ↦ by
    by_contra hne
    have hmem : t ∈ K :=
      ⟨(x - intVec k, t), subset_tsupport φ (Function.mem_support.mpr hne), rfl⟩
    have hlt := hε_sub hmem
    rcases ht with h1 | h1 <;> linarith [hlt.1, hlt.2]
  simp [hz]

/-- **Cylindrical du Bois–Reymond lemma**: if `f` is integrable on `𝕋^d × (0, T)` and integrates
to `0` against every `IsCylinderCompactTest T φ`, then `f = 0` a.e. -/
theorem ae_eq_zero_of_integral_cylinder_contDiff_eq_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : Euc d × ℝ → F}
    (hf : Integrable f (cylinderMeasure d T))
    (h : ∀ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest T φ →
      ∫ p in cylinderSet d T, φ p • f p = 0) :
    f =ᵐ[cylinderMeasure d T] 0 := by
  have hopen : IsOpen (cylinderSet d T) := (isOpen_unitCube d).prod isOpen_Ioo
  have hloc : LocallyIntegrableOn f (cylinderSet d T) volume := by
    have hf' : IntegrableOn f (cylinderSet d T) volume := by
      rw [IntegrableOn, ← cylinderMeasure_eq_restrict]
      exact hf
    exact hf'.locallyIntegrableOn
  have hae := hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hc htsupp ↦ by
    have hsupp : Function.support φ ⊆ cylinderSet d T := (subset_tsupport φ).trans htsupp
    have hψ := isCylinderCompactTest_periodize hT hφ hc htsupp
    have hcongr : Set.EqOn (fun p ↦ periodizeCylinderCompact φ p • f p)
        (fun p ↦ φ p • f p) (cylinderSet d T) := fun p hp ↦ by
      dsimp only; rw [periodizeCylinderCompact_eq_on hsupp hp]
    have hzero : ∫ p in cylinderSet d T, φ p • f p = 0 := by
      rw [← setIntegral_congr_fun (measurableSet_cylinderSet d T) hcongr]
      exact h _ hψ
    have hcompl : ∀ p ∉ cylinderSet d T, φ p • f p = 0 := fun p hp ↦ by
      have : φ p = 0 := by by_contra hne; exact hp (hsupp (Function.mem_support.mpr hne))
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    exact hzero
  rw [cylinderMeasure_eq_restrict]
  exact (ae_restrict_iff' (measurableSet_cylinderSet d T)).mpr hae

theorem ae_eq_zero_of_integral_cylinder_contDiff_mul_eq_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T))
    (h : ∀ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest T φ →
      ∫ p in cylinderSet d T, f p * φ p = 0) :
    f =ᵐ[cylinderMeasure d T] 0 :=
  ae_eq_zero_of_integral_cylinder_contDiff_eq_zero hT hf fun φ hφ ↦ by
    simpa only [smul_eq_mul, mul_comm] using h φ hφ

theorem HasCylinderWeakGrad.ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {f : Euc d × ℝ → ℝ}
    {g₁ g₂ : Euc d × ℝ → Euc d} (h₁ : HasCylinderWeakGrad T f g₁)
    (h₂ : HasCylinderWeakGrad T f g₂) :
    g₁ =ᵐ[cylinderMeasure d T] g₂ := by
  have hint : Integrable (fun p ↦ g₁ p - g₂ p) (cylinderMeasure d T) := h₁.2.1.sub h₂.2.1
  have hae : (fun p ↦ g₁ p - g₂ p) =ᵐ[cylinderMeasure d T] 0 := by
    refine ae_eq_zero_of_integral_cylinder_contDiff_eq_zero hT hint fun φ hφ ↦ ?_
    have hφ0 : IsCylinderContDiff T 0 φ := hφ.1.of_le bot_le
    have h1 := integrable_smul_cylinderContDiff h₁.2.1 hφ0
    have h2 := integrable_smul_cylinderContDiff h₂.2.1 hφ0
    have heq : (fun p ↦ φ p • (g₁ p - g₂ p)) = fun p ↦ φ p • g₁ p - φ p • g₂ p := by
      funext p; rw [smul_sub]
    rw [setIntegral_cylinderSet_eq_cylinder, heq, integral_sub h1 h2]
    have e1 := h₁.2.2 φ hφ
    have e2 := h₂.2.2 φ hφ
    rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder] at e1 e2
    have e3 : ∫ p, φ p • g₁ p ∂cylinderMeasure d T = ∫ p, φ p • g₂ p ∂cylinderMeasure d T :=
      neg_inj.mp (by rw [← e1, ← e2])
    rw [e3, sub_self]
  exact hae.mono fun _ h ↦ sub_eq_zero.mp h

theorem HasCylinderWeakGrad.cylWeakGrad_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {f : Euc d × ℝ → ℝ}
    {g : Euc d × ℝ → Euc d} (h : HasCylinderWeakGrad T f g) :
    cylWeakGrad T f =ᵐ[cylinderMeasure d T] g := by
  have hex : ∃ g' : Euc d × ℝ → Euc d, HasCylinderWeakGrad T f g' := ⟨g, h⟩
  have hc : cylWeakGrad T f = Classical.choose hex := by
    unfold cylWeakGrad
    exact dite_eq_left hex
  rw [hc]
  exact (Classical.choose_spec hex).ae_eq hT h

theorem HasCylinderWeakGrad.congr_ae {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ}
    {g₁ g₂ : Euc d × ℝ → Euc d} (h : HasCylinderWeakGrad T f₁ g₁)
    (hf : f₁ =ᵐ[cylinderMeasure d T] f₂) (hg : g₁ =ᵐ[cylinderMeasure d T] g₂) :
    HasCylinderWeakGrad T f₂ g₂ := by
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ hφ ↦ ?_⟩
  simp_rw [setIntegral_cylinderSet_eq_cylinder]
  have hL : (fun p ↦ f₂ p • cylGrad φ p) =ᵐ[cylinderMeasure d T] fun p ↦ f₁ p • cylGrad φ p :=
    hf.mono fun p hp ↦ by dsimp only; rw [hp]
  have hR : (fun p ↦ φ p • g₂ p) =ᵐ[cylinderMeasure d T] fun p ↦ φ p • g₁ p :=
    hg.mono fun p hp ↦ by dsimp only; rw [hp]
  rw [integral_congr_ae hL, integral_congr_ae hR]
  simpa only [setIntegral_cylinderSet_eq_cylinder] using h.2.2 φ hφ

theorem HasCylinderWeakGrad.integral_mul_cylPartialDeriv {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    {g : Euc d × ℝ → Euc d} (h : HasCylinderWeakGrad T f g) {φ : Euc d × ℝ → ℝ}
    (hφ : IsCylinderCompactTest T φ) (i : Fin d) :
    ∫ p in cylinderSet d T, f p * cylPartialDeriv i φ p =
      - ∫ p in cylinderSet d T, φ p * g p i := by
  have hvec := h.2.2 φ hφ
  let proj := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
  have hgrad_per : IsCylinderContDiff T 0 (cylGrad φ) :=
    (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))).grad
  have hL_int : Integrable (fun p ↦ f p • cylGrad φ p) (cylinderMeasure d T) := by
    obtain ⟨M, _, hM⟩ := hgrad_per.bounded_on_Icc
    have hm : AEStronglyMeasurable (fun p ↦ f p • cylGrad φ p) (cylinderMeasure d T) :=
      h.1.aestronglyMeasurable.smul hgrad_per.1.continuous.aestronglyMeasurable
    refine Integrable.mono' (h.1.norm.mul_const M) hm ?_
    rw [cylinderMeasure_eq_restrict, ae_restrict_iff' (measurableSet_cylinderSet d T)]
    refine ae_of_all _ fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM x t (Set.Ioo_subset_Icc_self ht))
      (norm_nonneg _)
  have hR_int : Integrable (fun p ↦ φ p • g p) (cylinderMeasure d T) :=
    integrable_smul_cylinderContDiff h.2.1 (hφ.1.of_le bot_le)
  have hproj := congrArg proj hvec
  rw [map_neg, setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder,
    ← proj.integral_comp_comm hL_int, ← proj.integral_comp_comm hR_int] at hproj
  change ∫ p, f p * cylGrad φ p i ∂cylinderMeasure d T =
      - ∫ p, φ p * g p i ∂cylinderMeasure d T at hproj
  have heq : ∀ p : Euc d × ℝ, (cylGrad φ p).ofLp i = cylPartialDeriv i φ p := fun p ↦
    gradient_apply_eq_partialDeriv (fun y ↦ φ (y, p.2)) p.1 i
  simp_rw [setIntegral_cylinderSet_eq_cylinder]
  simpa only [heq] using hproj

theorem hasCylinderWeakGrad_of_forall_partialDeriv {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    {g : Euc d × ℝ → Euc d} (hf : Integrable f (cylinderMeasure d T))
    (hg : Integrable g (cylinderMeasure d T))
    (h : ∀ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest T φ → ∀ i : Fin d,
      ∫ p in cylinderSet d T, f p * cylPartialDeriv i φ p =
        - ∫ p in cylinderSet d T, φ p * g p i) :
    HasCylinderWeakGrad T f g := by
  refine ⟨hf, hg, fun φ hφ ↦ ?_⟩
  ext i
  let proj := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
  have hgrad_per : IsCylinderContDiff T 0 (cylGrad φ) :=
    (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))).grad
  obtain ⟨M, _, hM⟩ := hgrad_per.bounded_on_Icc
  have hL_int : Integrable (fun p ↦ f p • cylGrad φ p) (cylinderMeasure d T) := by
    have hm : AEStronglyMeasurable (fun p ↦ f p • cylGrad φ p) (cylinderMeasure d T) :=
      hf.aestronglyMeasurable.smul hgrad_per.1.continuous.aestronglyMeasurable
    refine Integrable.mono' (hf.norm.mul_const M) hm ?_
    rw [cylinderMeasure_eq_restrict, ae_restrict_iff' (measurableSet_cylinderSet d T)]
    refine ae_of_all _ fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM x t (Set.Ioo_subset_Icc_self ht))
      (norm_nonneg _)
  have hR_int : Integrable (fun p ↦ φ p • g p) (cylinderMeasure d T) :=
    integrable_smul_cylinderContDiff hg (hφ.1.of_le bot_le)
  rw [setIntegral_cylinderSet_eq_cylinder]
  change proj (∫ p, f p • cylGrad φ p ∂cylinderMeasure d T) =
      proj (- ∫ p in cylinderSet d T, φ p • g p)
  rw [← proj.integral_comp_comm hL_int]
  change (∫ p, f p * cylGrad φ p i ∂cylinderMeasure d T) =
      proj (- ∫ p in cylinderSet d T, φ p • g p)
  rw [map_neg, setIntegral_cylinderSet_eq_cylinder, ← proj.integral_comp_comm hR_int]
  have heq : ∀ p : Euc d × ℝ, (cylGrad φ p).ofLp i = cylPartialDeriv i φ p := fun p ↦
    gradient_apply_eq_partialDeriv (fun y ↦ φ (y, p.2)) p.1 i
  simp_rw [heq]
  change ∫ p, f p * cylPartialDeriv i φ p ∂cylinderMeasure d T =
    - ∫ p, φ p * (g p).ofLp i ∂cylinderMeasure d T
  simpa only [setIntegral_cylinderSet_eq_cylinder] using h φ hφ i

theorem IsCylinderContDiff.hasCylinderWeakGrad {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T 1 f) : HasCylinderWeakGrad T f (cylGrad f) := by
  have hg : IsCylinderContDiff T 0 (cylGrad f) :=
    (hf.of_le (by exact_mod_cast (by omega : (0 : ℕ) + 1 ≤ 1))).grad
  refine hasCylinderWeakGrad_of_forall_partialDeriv hf.integrable hg.integrable fun φ hφ i ↦ ?_
  have hgr_eq : ∀ p : Euc d × ℝ, (cylGrad f p).ofLp i = cylPartialDeriv i f p := fun p ↦
    gradient_apply_eq_partialDeriv (fun y ↦ f (y, p.2)) p.1 i
  have hφ1 : IsCylinderContDiff T 1 φ :=
    hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))
  simp_rw [hgr_eq]
  rw [integral_cylinderSet_mul_cylPartialDeriv_eq_neg hf hφ1 i]
  simp_rw [mul_comm (φ _)]

theorem HasCylinderWeakGrad.add {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ}
    {g₁ g₂ : Euc d × ℝ → Euc d} (h₁ : HasCylinderWeakGrad T f₁ g₁)
    (h₂ : HasCylinderWeakGrad T f₂ g₂) :
    HasCylinderWeakGrad T (fun p ↦ f₁ p + f₂ p) (fun p ↦ g₁ p + g₂ p) := by
  refine hasCylinderWeakGrad_of_forall_partialDeriv (h₁.1.add h₂.1) (h₁.2.1.add h₂.2.1)
    fun φ hφ i ↦ ?_
  have hφpd : IsCylinderContDiff T 0 (cylPartialDeriv i φ) :=
    (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
  have h1 : Integrable (fun p ↦ f₁ p * cylPartialDeriv i φ p) (cylinderMeasure d T) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff h₁.1 hφpd
  have h2 : Integrable (fun p ↦ f₂ p * cylPartialDeriv i φ p) (cylinderMeasure d T) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff h₂.1 hφpd
  have h3 : Integrable (fun p ↦ φ p * g₁ p i) (cylinderMeasure d T) :=
    integrable_smul_cylinderContDiff
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp h₁.2.1) (hφ.1.of_le bot_le)
  have h4 : Integrable (fun p ↦ φ p * g₂ p i) (cylinderMeasure d T) :=
    integrable_smul_cylinderContDiff
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp h₂.2.1) (hφ.1.of_le bot_le)
  simp_rw [setIntegral_cylinderSet_eq_cylinder]
  simp only [add_mul, PiLp.add_apply, mul_add]
  rw [integral_add h1 h2, integral_add h3 h4]
  have e1 := h₁.integral_mul_cylPartialDeriv hφ i
  have e2 := h₂.integral_mul_cylPartialDeriv hφ i
  simp_rw [setIntegral_cylinderSet_eq_cylinder] at e1 e2
  rw [e1, e2]
  ring

theorem HasCylinderWeakGrad.neg {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ} {g : Euc d × ℝ → Euc d}
    (h : HasCylinderWeakGrad T f g) :
    HasCylinderWeakGrad T (fun p ↦ -f p) (fun p ↦ -g p) := by
  refine hasCylinderWeakGrad_of_forall_partialDeriv h.1.neg h.2.1.neg fun φ hφ i ↦ ?_
  simp only [neg_mul, PiLp.neg_apply, mul_neg, integral_neg, h.integral_mul_cylPartialDeriv hφ i]

theorem HasCylinderWeakGrad.sub {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ}
    {g₁ g₂ : Euc d × ℝ → Euc d} (h₁ : HasCylinderWeakGrad T f₁ g₁)
    (h₂ : HasCylinderWeakGrad T f₂ g₂) :
    HasCylinderWeakGrad T (fun p ↦ f₁ p - f₂ p) (fun p ↦ g₁ p - g₂ p) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasCylinderWeakGrad.smul {d : ℕ} {T : ℝ} (c : ℝ) {f : Euc d × ℝ → ℝ}
    {g : Euc d × ℝ → Euc d} (h : HasCylinderWeakGrad T f g) :
    HasCylinderWeakGrad T (fun p ↦ c * f p) (fun p ↦ c • g p) := by
  refine hasCylinderWeakGrad_of_forall_partialDeriv (h.1.const_mul c)
    (Integrable.smul c h.2.1) fun φ hφ i ↦ ?_
  simp only [mul_assoc, PiLp.smul_apply, smul_eq_mul, mul_left_comm (φ _),
    integral_const_mul, h.integral_mul_cylPartialDeriv hφ i, mul_neg]

theorem HasCylinderWeakTimeDeriv.ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {f gt₁ gt₂ : Euc d × ℝ → ℝ}
    (h₁ : HasCylinderWeakTimeDeriv T f gt₁) (h₂ : HasCylinderWeakTimeDeriv T f gt₂) :
    gt₁ =ᵐ[cylinderMeasure d T] gt₂ := by
  have hint : Integrable (fun p ↦ gt₁ p - gt₂ p) (cylinderMeasure d T) := h₁.2.1.sub h₂.2.1
  have hae : (fun p ↦ gt₁ p - gt₂ p) =ᵐ[cylinderMeasure d T] 0 := by
    refine ae_eq_zero_of_integral_cylinder_contDiff_eq_zero hT hint fun φ hφ ↦ ?_
    have hφ0 : IsCylinderContDiff T 0 φ := hφ.1.of_le bot_le
    have hφt : IsCylinderContDiff T 0 (cylTimeDeriv φ) :=
      (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))).timeDeriv
    have hf_φt : Integrable (fun p ↦ f p * cylTimeDeriv φ p) (cylinderMeasure d T) := by
      simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff h₁.1 hφt
    have hg1 : Integrable (fun p ↦ gt₁ p * φ p) (cylinderMeasure d T) := by
      simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff h₁.2.1 hφ0
    have hg2 : Integrable (fun p ↦ gt₂ p * φ p) (cylinderMeasure d T) := by
      simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff h₂.2.1 hφ0
    have e1 := h₁.2.2 φ hφ
    have e2 := h₂.2.2 φ hφ
    simp_rw [setIntegral_cylinderSet_eq_cylinder] at e1 e2 ⊢
    rw [integral_add hf_φt hg1] at e1
    rw [integral_add hf_φt hg2] at e2
    have heq : (fun p ↦ φ p • (gt₁ p - gt₂ p)) = fun p ↦ gt₁ p * φ p - gt₂ p * φ p := by
      funext p; simp [smul_eq_mul]; ring
    rw [heq, integral_sub hg1 hg2]
    linarith
  exact hae.mono fun _ h ↦ sub_eq_zero.mp h

theorem HasCylinderWeakTimeDeriv.cylWeakTimeDeriv_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f gt : Euc d × ℝ → ℝ} (h : HasCylinderWeakTimeDeriv T f gt) :
    cylWeakTimeDeriv T f =ᵐ[cylinderMeasure d T] gt := by
  have hex : ∃ gt' : Euc d × ℝ → ℝ, HasCylinderWeakTimeDeriv T f gt' := ⟨gt, h⟩
  have hc : cylWeakTimeDeriv T f = Classical.choose hex := by
    unfold cylWeakTimeDeriv
    exact dite_eq_left hex
  rw [hc]
  exact (Classical.choose_spec hex).ae_eq hT h

theorem HasCylinderWeakTimeDeriv.congr_ae {d : ℕ} {T : ℝ} {f₁ f₂ gt₁ gt₂ : Euc d × ℝ → ℝ}
    (h : HasCylinderWeakTimeDeriv T f₁ gt₁) (hf : f₁ =ᵐ[cylinderMeasure d T] f₂)
    (hgt : gt₁ =ᵐ[cylinderMeasure d T] gt₂) :
    HasCylinderWeakTimeDeriv T f₂ gt₂ := by
  refine ⟨h.1.congr hf, h.2.1.congr hgt, fun φ hφ ↦ ?_⟩
  rw [setIntegral_cylinderSet_eq_cylinder]
  have hae : (fun p ↦ f₂ p * cylTimeDeriv φ p + gt₂ p * φ p) =ᵐ[cylinderMeasure d T]
      fun p ↦ f₁ p * cylTimeDeriv φ p + gt₁ p * φ p := by
    filter_upwards [hf, hgt] with p hp1 hp2
    rw [hp1, hp2]
  rw [integral_congr_ae hae]
  simpa only [setIntegral_cylinderSet_eq_cylinder] using h.2.2 φ hφ

theorem IsCylinderContDiff.hasCylinderWeakTimeDeriv {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} (hf : IsCylinderContDiff T 1 f) :
    HasCylinderWeakTimeDeriv T f (cylTimeDeriv f) := by
  have hft : IsCylinderContDiff T 0 (cylTimeDeriv f) :=
    (hf.of_le (by exact_mod_cast (by omega : (0 : ℕ) + 1 ≤ 1))).timeDeriv
  refine ⟨hf.integrable, hft.integrable, fun φ hφ ↦ ?_⟩
  obtain ⟨ε, hε, hε_eq⟩ := hφ.2
  have hφ1 : IsCylinderContDiff T 1 φ :=
    hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))
  have heq := integral_cylinderSet_mul_cylTimeDeriv_eq hT.le hf hφ1
  have hT0 : ∀ x, φ (x, T) = 0 := fun x ↦ hε_eq x T (Or.inr (by linarith))
  have h00 : ∀ x, φ (x, 0) = 0 := fun x ↦ hε_eq x 0 (Or.inl hε.le)
  simpa [hT0, h00] using heq

theorem HasCylinderWeakTimeDeriv.add {d : ℕ} {T : ℝ} {f₁ f₂ gt₁ gt₂ : Euc d × ℝ → ℝ}
    (h₁ : HasCylinderWeakTimeDeriv T f₁ gt₁) (h₂ : HasCylinderWeakTimeDeriv T f₂ gt₂) :
    HasCylinderWeakTimeDeriv T (fun p ↦ f₁ p + f₂ p) (fun p ↦ gt₁ p + gt₂ p) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ ↦ ?_⟩
  have hφ0 : IsCylinderContDiff T 0 φ := hφ.1.of_le bot_le
  have hφt : IsCylinderContDiff T 0 (cylTimeDeriv φ) :=
    (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))).timeDeriv
  have ha : Integrable (fun p ↦ f₁ p * cylTimeDeriv φ p + gt₁ p * φ p) (cylinderMeasure d T) :=
    Integrable.add (by simpa [mul_comm] using integrable_smul_cylinderContDiff h₁.1 hφt)
      (by simpa [mul_comm] using integrable_smul_cylinderContDiff h₁.2.1 hφ0)
  have hb : Integrable (fun p ↦ f₂ p * cylTimeDeriv φ p + gt₂ p * φ p) (cylinderMeasure d T) :=
    Integrable.add (by simpa [mul_comm] using integrable_smul_cylinderContDiff h₂.1 hφt)
      (by simpa [mul_comm] using integrable_smul_cylinderContDiff h₂.2.1 hφ0)
  have heq : (fun p ↦ (f₁ p + f₂ p) * cylTimeDeriv φ p + (gt₁ p + gt₂ p) * φ p) =
      fun p ↦ (f₁ p * cylTimeDeriv φ p + gt₁ p * φ p) +
        (f₂ p * cylTimeDeriv φ p + gt₂ p * φ p) := by
    funext p; ring
  have e1 := h₁.2.2 φ hφ
  have e2 := h₂.2.2 φ hφ
  simp_rw [setIntegral_cylinderSet_eq_cylinder] at e1 e2 ⊢
  rw [heq, integral_add ha hb, e1, e2, add_zero]

theorem HasCylinderWeakTimeDeriv.neg {d : ℕ} {T : ℝ} {f gt : Euc d × ℝ → ℝ}
    (h : HasCylinderWeakTimeDeriv T f gt) :
    HasCylinderWeakTimeDeriv T (fun p ↦ -f p) (fun p ↦ -gt p) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ ↦ ?_⟩
  have heq : (fun p ↦ -f p * cylTimeDeriv φ p + -gt p * φ p) =
      fun p ↦ -(f p * cylTimeDeriv φ p + gt p * φ p) := by
    funext p; ring
  rw [heq, integral_neg, h.2.2 φ hφ, neg_zero]

theorem HasCylinderWeakTimeDeriv.sub {d : ℕ} {T : ℝ} {f₁ f₂ gt₁ gt₂ : Euc d × ℝ → ℝ}
    (h₁ : HasCylinderWeakTimeDeriv T f₁ gt₁) (h₂ : HasCylinderWeakTimeDeriv T f₂ gt₂) :
    HasCylinderWeakTimeDeriv T (fun p ↦ f₁ p - f₂ p) (fun p ↦ gt₁ p - gt₂ p) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem HasCylinderWeakTimeDeriv.smul {d : ℕ} {T : ℝ} (c : ℝ) {f gt : Euc d × ℝ → ℝ}
    (h : HasCylinderWeakTimeDeriv T f gt) :
    HasCylinderWeakTimeDeriv T (fun p ↦ c * f p) (fun p ↦ c * gt p) := by
  refine ⟨h.1.const_mul c, h.2.1.const_mul c, fun φ hφ ↦ ?_⟩
  have heq : (fun p ↦ c * f p * cylTimeDeriv φ p + c * gt p * φ p) =
      fun p ↦ c * (f p * cylTimeDeriv φ p + gt p * φ p) := by
    funext p; ring
  rw [heq, integral_const_mul, h.2.2 φ hφ, mul_zero]

theorem HasCylinderWeakHessian.ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T) {f : Euc d × ℝ → ℝ}
    {g₁ g₂ : Euc d × ℝ → Euc d} {H₁ H₂ : Euc d × ℝ → Fin d → Fin d → ℝ}
    (h₁ : HasCylinderWeakHessian T f g₁ H₁) (h₂ : HasCylinderWeakHessian T f g₂ H₂) :
    H₁ =ᵐ[cylinderMeasure d T] H₂ := by
  have hg_eq := h₁.1.ae_eq hT h₂.1
  have hij : ∀ i j : Fin d, (fun p ↦ H₁ p i j) =ᵐ[cylinderMeasure d T] fun p ↦ H₂ p i j := by
    intro i j
    have hint : Integrable (fun p ↦ H₁ p i j - H₂ p i j) (cylinderMeasure d T) :=
      (hessEntryCLM i j).integrable_comp (h₁.2.1.sub h₂.2.1)
    have hae : (fun p ↦ H₁ p i j - H₂ p i j) =ᵐ[cylinderMeasure d T] 0 := by
      refine ae_eq_zero_of_integral_cylinder_contDiff_eq_zero hT hint fun φ hφ ↦ ?_
      have hφ0 : IsCylinderContDiff T 0 φ := hφ.1.of_le bot_le
      have hH1 : Integrable (fun p ↦ φ p * H₁ p i j) (cylinderMeasure d T) := by
        simpa [smul_eq_mul] using
          integrable_smul_cylinderContDiff ((hessEntryCLM i j).integrable_comp h₁.2.1) hφ0
      have hH2 : Integrable (fun p ↦ φ p * H₂ p i j) (cylinderMeasure d T) := by
        simpa [smul_eq_mul] using
          integrable_smul_cylinderContDiff ((hessEntryCLM i j).integrable_comp h₂.2.1) hφ0
      have heq : (fun p ↦ φ p • (H₁ p i j - H₂ p i j)) =
          fun p ↦ φ p * H₁ p i j - φ p * H₂ p i j := by
        funext p; simp [smul_eq_mul]; ring
      rw [setIntegral_cylinderSet_eq_cylinder, heq, integral_sub hH1 hH2]
      have e1 := h₁.2.2 φ hφ i j
      have e2 := h₂.2.2 φ hφ i j
      have hL : ∫ p in cylinderSet d T, g₁ p i * cylPartialDeriv j φ p =
          ∫ p in cylinderSet d T, g₂ p i * cylPartialDeriv j φ p := by
        rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder]
        exact integral_congr_ae (hg_eq.mono fun p hp ↦ by dsimp only; rw [hp])
      simp_rw [setIntegral_cylinderSet_eq_cylinder] at e1 e2 hL
      linarith
    exact hae.mono fun p hp ↦ sub_eq_zero.mp hp
  have hall : ∀ᵐ p ∂cylinderMeasure d T, ∀ i j : Fin d, H₁ p i j = H₂ p i j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact hij i j
  exact hall.mono fun p hp ↦ funext fun i ↦ funext fun j ↦ hp i j

theorem HasCylinderWeakHessian.cylWeakHessian_ae_eq {d : ℕ} {T : ℝ} (hT : 0 < T)
    {f : Euc d × ℝ → ℝ} {g : Euc d × ℝ → Euc d} {H : Euc d × ℝ → Fin d → Fin d → ℝ}
    (h : HasCylinderWeakHessian T f g H) :
    cylWeakHessian T f =ᵐ[cylinderMeasure d T] H := by
  have hex : ∃ (g' : Euc d × ℝ → Euc d) (H' : Euc d × ℝ → Fin d → Fin d → ℝ),
      HasCylinderWeakHessian T f g' H' := ⟨g, H, h⟩
  have hc : cylWeakHessian T f = Classical.choose (Classical.choose_spec hex) := by
    unfold cylWeakHessian
    exact dite_eq_left hex
  rw [hc]
  exact (Classical.choose_spec (Classical.choose_spec hex)).ae_eq hT h

theorem HasCylinderWeakHessian.integral_mul_cylLaplacian {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    {g : Euc d × ℝ → Euc d} {H : Euc d × ℝ → Fin d → Fin d → ℝ}
    (h : HasCylinderWeakHessian T f g H) {φ : Euc d × ℝ → ℝ} (hφ : IsCylinderCompactTest T φ) :
    ∫ p in cylinderSet d T, f p * cylLaplacian φ p =
      ∫ p in cylinderSet d T, φ p * ∑ i : Fin d, H p i i := by
  have hlap : cylLaplacian φ = fun p ↦ ∑ i : Fin d, cylPartialDeriv i (cylPartialDeriv i φ) p := by
    funext p
    have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun y ↦ φ (y, p.2)) p.1 :=
      ((hφ.1.slice p.2).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))).1.contDiffAt
    exact laplacian_eq_sum_partialDeriv_of_contDiffAt h2
  have hint_L : ∀ i : Fin d, Integrable
      (fun p ↦ f p * cylPartialDeriv i (cylPartialDeriv i φ) p) (cylinderMeasure d T) := fun i ↦ by
    have hpd : IsCylinderContDiff T 0 (cylPartialDeriv i (cylPartialDeriv i φ)) :=
      ((hφ.1.of_le
        (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i).partialDeriv i
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff h.1.1 hpd
  have hint_R : ∀ i : Fin d, Integrable (fun p ↦ φ p * H p i i) (cylinderMeasure d T) := fun i ↦ by
    have hi : Integrable (fun p ↦ H p i i) (cylinderMeasure d T) := by
      simpa only [Function.comp_def, hessEntryCLM_apply] using
        (hessEntryCLM i i).integrable_comp h.2.1
    simpa only [smul_eq_mul] using integrable_smul_cylinderContDiff hi (hφ.1.of_le bot_le)
  have hterm : ∀ i : Fin d,
      ∫ p in cylinderSet d T, f p * cylPartialDeriv i (cylPartialDeriv i φ) p =
        ∫ p in cylinderSet d T, φ p * H p i i := fun i ↦ by
    obtain ⟨ε, hε, hε_eq⟩ := hφ.2
    have hpd : ∀ m : ℕ, IsCylinderContDiff T (m : WithTop ℕ∞) (cylPartialDeriv i φ) := fun m ↦
      (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((m + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
    have hφi : IsCylinderCompactTest T (cylPartialDeriv i φ) := by
      refine ⟨⟨contDiff_infty.mpr fun m ↦ (hpd m).1, fun x t k ↦ (hpd 0).2 x t k⟩,
        ε / 2, half_pos hε, fun x t ht ↦ ?_⟩
      have heq0 : (fun y ↦ φ (y, t)) = 0 := funext fun y ↦ hε_eq y t (by
        rcases ht with h1 | h1
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith))
      simp [cylPartialDeriv, partialDeriv_apply, heq0]
    rw [h.1.integral_mul_cylPartialDeriv hφi i]
    simp_rw [mul_comm (cylPartialDeriv i φ _)]
    rw [h.2.2 φ hφ i i, neg_neg]
  simp_rw [hlap, setIntegral_cylinderSet_eq_cylinder, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_L i,
    integral_finsetSum Finset.univ fun i _ ↦ hint_R i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [setIntegral_cylinderSet_eq_cylinder] using hterm i

theorem IsCylinderContDiff.hasCylinderWeakHessian {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    (hf : IsCylinderContDiff T 2 f) :
    HasCylinderWeakHessian T f (cylGrad f)
      (fun p i j ↦ cylPartialDeriv j (cylPartialDeriv i f) p) := by
  have hf1 : IsCylinderContDiff T 1 f := hf.of_le (by exact_mod_cast (by decide : (1 : ℕ∞) ≤ 2))
  have hpi : ∀ i : Fin d, IsCylinderContDiff T 1 (cylPartialDeriv i f) := fun i ↦ by
    have : (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    exact (hf.of_le (by rw [this])).partialDeriv i
  have hpj : ∀ i j : Fin d, IsCylinderContDiff T 0 (cylPartialDeriv j (cylPartialDeriv i f)) :=
    fun i j ↦ (hpi i).partialDeriv j
  have hH_cd : IsCylinderContDiff T 0
      (fun p (i j : Fin d) ↦ cylPartialDeriv j (cylPartialDeriv i f) p) := by
    refine ⟨contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ (hpj i j).1, fun x t k ↦ ?_⟩
    ext i j; exact (hpj i j).2 x t k
  refine ⟨hf1.hasCylinderWeakGrad, hH_cd.integrable, fun φ hφ i j ↦ ?_⟩
  have hgr_eq : ∀ p : Euc d × ℝ, (cylGrad f p).ofLp i = cylPartialDeriv i f p := fun p ↦
    gradient_apply_eq_partialDeriv (fun y ↦ f (y, p.2)) p.1 i
  have hφ1 : IsCylinderContDiff T 1 φ :=
    hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))
  simp_rw [hgr_eq]
  rw [integral_cylinderSet_mul_cylPartialDeriv_eq_neg (hpi i) hφ1 j]
  simp_rw [mul_comm (φ _)]

theorem HasCylinderWeakHessian.congr_ae {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ}
    {g₁ g₂ : Euc d × ℝ → Euc d} {H₁ H₂ : Euc d × ℝ → Fin d → Fin d → ℝ}
    (h : HasCylinderWeakHessian T f₁ g₁ H₁) (hf : f₁ =ᵐ[cylinderMeasure d T] f₂)
    (hg : g₁ =ᵐ[cylinderMeasure d T] g₂) (hH : H₁ =ᵐ[cylinderMeasure d T] H₂) :
    HasCylinderWeakHessian T f₂ g₂ H₂ := by
  refine ⟨h.1.congr_ae hf hg, h.2.1.congr hH, fun φ hφ i j ↦ ?_⟩
  simp_rw [setIntegral_cylinderSet_eq_cylinder]
  have hL : (fun p ↦ g₂ p i * cylPartialDeriv j φ p) =ᵐ[cylinderMeasure d T]
      fun p ↦ g₁ p i * cylPartialDeriv j φ p := hg.mono fun p hp ↦ by dsimp only; rw [hp]
  have hR : (fun p ↦ φ p * H₂ p i j) =ᵐ[cylinderMeasure d T] fun p ↦ φ p * H₁ p i j :=
    hH.mono fun p hp ↦ by dsimp only; rw [hp]
  rw [integral_congr_ae hL, integral_congr_ae hR]
  simpa only [setIntegral_cylinderSet_eq_cylinder] using h.2.2 φ hφ i j

theorem HasCylinderWeakHessian.add {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ}
    {g₁ g₂ : Euc d × ℝ → Euc d} {H₁ H₂ : Euc d × ℝ → Fin d → Fin d → ℝ}
    (h₁ : HasCylinderWeakHessian T f₁ g₁ H₁) (h₂ : HasCylinderWeakHessian T f₂ g₂ H₂) :
    HasCylinderWeakHessian T (fun p ↦ f₁ p + f₂ p) (fun p ↦ g₁ p + g₂ p)
      (fun p i j ↦ H₁ p i j + H₂ p i j) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ i j ↦ ?_⟩
  have hφj : IsCylinderContDiff T 0 (cylPartialDeriv j φ) :=
    (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv j
  have hg1i : Integrable (fun p ↦ (g₁ p).ofLp i) (cylinderMeasure d T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp h₁.1.2.1
  have hg2i : Integrable (fun p ↦ (g₂ p).ofLp i) (cylinderMeasure d T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).integrable_comp h₂.1.2.1
  have hH1ij : Integrable (fun p ↦ H₁ p i j) (cylinderMeasure d T) := by
    simpa only [Function.comp_def, hessEntryCLM_apply] using
      (hessEntryCLM i j).integrable_comp h₁.2.1
  have hH2ij : Integrable (fun p ↦ H₂ p i j) (cylinderMeasure d T) := by
    simpa only [Function.comp_def, hessEntryCLM_apply] using
      (hessEntryCLM i j).integrable_comp h₂.2.1
  have h1 : Integrable (fun p ↦ cylPartialDeriv j φ p • (g₁ p).ofLp i) (cylinderMeasure d T) :=
    integrable_smul_cylinderContDiff hg1i hφj
  have h2 : Integrable (fun p ↦ cylPartialDeriv j φ p • (g₂ p).ofLp i) (cylinderMeasure d T) :=
    integrable_smul_cylinderContDiff hg2i hφj
  have h3 : Integrable (fun p ↦ φ p • H₁ p i j) (cylinderMeasure d T) :=
    integrable_smul_cylinderContDiff hH1ij (hφ.1.of_le bot_le)
  have h4 : Integrable (fun p ↦ φ p • H₂ p i j) (cylinderMeasure d T) :=
    integrable_smul_cylinderContDiff hH2ij (hφ.1.of_le bot_le)
  have heqL : (fun p ↦ (g₁ p + g₂ p).ofLp i * cylPartialDeriv j φ p) =
      fun p ↦ cylPartialDeriv j φ p • (g₁ p).ofLp i + cylPartialDeriv j φ p • (g₂ p).ofLp i := by
    funext p; simp [smul_eq_mul]; ring
  have heqR : (fun p ↦ φ p * (H₁ p i j + H₂ p i j)) =
      fun p ↦ φ p • H₁ p i j + φ p • H₂ p i j := by
    funext p; simp [smul_eq_mul]; ring
  have e1 := h₁.2.2 φ hφ i j
  have e2 := h₂.2.2 φ hφ i j
  simp_rw [setIntegral_cylinderSet_eq_cylinder] at e1 e2 ⊢
  rw [heqL, heqR, integral_add h1 h2, integral_add h3 h4]
  simp only [smul_eq_mul]
  simp_rw [mul_comm (cylPartialDeriv j φ _)]
  linarith

theorem HasCylinderWeakHessian.neg {d : ℕ} {T : ℝ} {f : Euc d × ℝ → ℝ}
    {g : Euc d × ℝ → Euc d} {H : Euc d × ℝ → Fin d → Fin d → ℝ}
    (h : HasCylinderWeakHessian T f g H) :
    HasCylinderWeakHessian T (fun p ↦ -f p) (fun p ↦ -g p) (fun p i j ↦ -H p i j) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ i j ↦ ?_⟩
  simp only [PiLp.neg_apply, neg_mul, mul_neg, integral_neg, h.2.2 φ hφ i j]

theorem HasCylinderWeakHessian.sub {d : ℕ} {T : ℝ} {f₁ f₂ : Euc d × ℝ → ℝ}
    {g₁ g₂ : Euc d × ℝ → Euc d} {H₁ H₂ : Euc d × ℝ → Fin d → Fin d → ℝ}
    (h₁ : HasCylinderWeakHessian T f₁ g₁ H₁) (h₂ : HasCylinderWeakHessian T f₂ g₂ H₂) :
    HasCylinderWeakHessian T (fun p ↦ f₁ p - f₂ p) (fun p ↦ g₁ p - g₂ p)
      (fun p i j ↦ H₁ p i j - H₂ p i j) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Membership `f ∈ L^p(0, T; W^{1,p}(𝕋^d))`. -/
@[expose] def MemCylinderSpaceW1p {d : ℕ} (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : Prop :=
  MemLp f p (cylinderMeasure d T) ∧
    ∃ g : Euc d × ℝ → Euc d, MemLp g p (cylinderMeasure d T) ∧ HasCylinderWeakGrad T f g

/-- Membership `f ∈ W^{1,p}(𝕋^d × (0, T))` (full space-time weak gradient). -/
@[expose] def MemCylinderW1p {d : ℕ} (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : Prop :=
  MemCylinderSpaceW1p T p f ∧
    ∃ gt : Euc d × ℝ → ℝ, MemLp gt p (cylinderMeasure d T) ∧ HasCylinderWeakTimeDeriv T f gt

/-- Membership `f ∈ L^p(0, T; W^{2,p}(𝕋^d))`. -/
@[expose] def MemCylinderSpaceW2p {d : ℕ} (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : Prop :=
  MemCylinderSpaceW1p T p f ∧
    ∃ (g : Euc d × ℝ → Euc d) (H : Euc d × ℝ → Fin d → Fin d → ℝ),
      MemLp g p (cylinderMeasure d T) ∧ MemLp H p (cylinderMeasure d T) ∧
      HasCylinderWeakHessian T f g H

/-- Parabolic regularity space `W^{1,p}(0, T; L^p(𝕋^d)) ∩ L^p(0, T; W^{2,p}(𝕋^d))`. -/
@[expose] def MemCylinderParabolicW21p {d : ℕ} (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : Prop :=
  MemCylinderW1p T p f ∧ MemCylinderSpaceW2p T p f

/-- `L^p(0, T; W^{1,p}(𝕋^d))` norm `‖f‖_{L^p} + ‖D_x f‖_{L^p}`. -/
def cylSpaceW1pNorm (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : ℝ :=
  (eLpNorm f p (cylinderMeasure d T)).toReal +
    (eLpNorm (cylWeakGrad T f) p (cylinderMeasure d T)).toReal

/-- Full `W^{1,p}(𝕋^d × (0, T))` norm `‖f‖_{L^p} + ‖D_x f‖_{L^p} + ‖∂_t f‖_{L^p}`. -/
def cylW1pNorm (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : ℝ :=
  cylSpaceW1pNorm d T p f + (eLpNorm (cylWeakTimeDeriv T f) p (cylinderMeasure d T)).toReal

/-- `L^p(0, T; W^{2,p}(𝕋^d))` norm `‖f‖_{L^p} + ‖D_x f‖_{L^p} + ‖D²_x f‖_{L^p}`. -/
def cylSpaceW2pNorm (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : ℝ :=
  cylSpaceW1pNorm d T p f + (eLpNorm (cylWeakHessian T f) p (cylinderMeasure d T)).toReal

/-- Parabolic `E_p` norm `‖f‖_{W^{1,p}} + ‖D²_x f‖_{L^p}`. -/
def cylParabolicW21pNorm (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) : ℝ :=
  cylW1pNorm d T p f + (eLpNorm (cylWeakHessian T f) p (cylinderMeasure d T)).toReal

theorem MemCylinderSpaceW1p.memLp {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f : Euc d × ℝ → ℝ}
    (h : MemCylinderSpaceW1p T p f) : MemLp f p (cylinderMeasure d T) := h.1

theorem MemCylinderSpaceW1p.hasCylinderWeakGrad {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    {f : Euc d × ℝ → ℝ} (h : MemCylinderSpaceW1p T p f) :
    HasCylinderWeakGrad T f (cylWeakGrad T f) := by
  obtain ⟨g, _, hg⟩ := h.2
  exact hg.congr_ae Filter.EventuallyEq.rfl (hg.cylWeakGrad_ae_eq hT).symm

theorem MemCylinderSpaceW1p.memLp_grad {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    {f : Euc d × ℝ → ℝ} (h : MemCylinderSpaceW1p T p f) :
    MemLp (cylWeakGrad T f) p (cylinderMeasure d T) := by
  obtain ⟨g, hg_mem, hg⟩ := h.2
  exact MemLp.ae_eq (hg.cylWeakGrad_ae_eq hT).symm hg_mem

theorem MemCylinderW1p.memCylinderSpaceW1p {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f : Euc d × ℝ → ℝ}
    (h : MemCylinderW1p T p f) : MemCylinderSpaceW1p T p f := h.1

theorem MemCylinderW1p.memLp {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f : Euc d × ℝ → ℝ}
    (h : MemCylinderW1p T p f) : MemLp f p (cylinderMeasure d T) := h.1.memLp

theorem MemCylinderW1p.hasCylinderWeakTimeDeriv {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    {f : Euc d × ℝ → ℝ} (h : MemCylinderW1p T p f) :
    HasCylinderWeakTimeDeriv T f (cylWeakTimeDeriv T f) := by
  obtain ⟨gt, _, hgt⟩ := h.2
  exact hgt.congr_ae Filter.EventuallyEq.rfl (hgt.cylWeakTimeDeriv_ae_eq hT).symm

theorem MemCylinderW1p.memLp_timeDeriv {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    {f : Euc d × ℝ → ℝ} (h : MemCylinderW1p T p f) :
    MemLp (cylWeakTimeDeriv T f) p (cylinderMeasure d T) := by
  obtain ⟨gt, hgt_mem, hgt⟩ := h.2
  exact MemLp.ae_eq (hgt.cylWeakTimeDeriv_ae_eq hT).symm hgt_mem

theorem MemCylinderSpaceW2p.memCylinderSpaceW1p {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f : Euc d × ℝ → ℝ}
    (h : MemCylinderSpaceW2p T p f) : MemCylinderSpaceW1p T p f := h.1

theorem MemCylinderSpaceW2p.hasCylinderWeakHessian {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    {f : Euc d × ℝ → ℝ} (h : MemCylinderSpaceW2p T p f) :
    HasCylinderWeakHessian T f (cylWeakGrad T f) (cylWeakHessian T f) := by
  obtain ⟨g, H, _, _, hH⟩ := h.2
  exact hH.congr_ae Filter.EventuallyEq.rfl (hH.1.cylWeakGrad_ae_eq hT).symm
    (hH.cylWeakHessian_ae_eq hT).symm

theorem MemCylinderSpaceW2p.memLp_hessian {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    {f : Euc d × ℝ → ℝ} (h : MemCylinderSpaceW2p T p f) :
    MemLp (cylWeakHessian T f) p (cylinderMeasure d T) := by
  obtain ⟨_, H, _, hH_mem, hH⟩ := h.2
  exact MemLp.ae_eq (hH.cylWeakHessian_ae_eq hT).symm hH_mem

theorem MemCylinderSpaceW2p.memLp_laplacian {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    {f : Euc d × ℝ → ℝ} (h : MemCylinderSpaceW2p T p f) :
    MemLp (cylWeakLaplacian T f) p (cylinderMeasure d T) := by
  have hH := h.memLp_hessian hT
  have heq : cylWeakLaplacian T f = ∑ i ∈ (Finset.univ : Finset (Fin d)),
      (fun p ↦ cylWeakHessian T f p i i) := by
    ext p; simp [cylWeakLaplacian]
  have hsum : ∀ s : Finset (Fin d),
      MemLp (∑ i ∈ s, fun p ↦ cylWeakHessian T f p i i) p (cylinderMeasure d T) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [MemLp.zero]
    | @insert i s hi ih =>
      have hii : MemLp (fun p ↦ cylWeakHessian T f p i i) p (cylinderMeasure d T) := by
        simpa only [Function.comp_def, hessEntryCLM_apply] using (hessEntryCLM i i).comp_memLp' hH
      simpa [Finset.sum_insert hi] using hii.add ih
  rw [heq]
  exact hsum Finset.univ

theorem MemCylinderSpaceW1p.mono_exponent {d : ℕ} {T : ℝ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    {f : Euc d × ℝ → ℝ} (h : MemCylinderSpaceW1p T q f) : MemCylinderSpaceW1p T p f :=
  let ⟨g, hg_mem, hg⟩ := h.2
  ⟨h.1.mono_exponent hpq, g, hg_mem.mono_exponent hpq, hg⟩

theorem MemCylinderW1p.mono_exponent {d : ℕ} {T : ℝ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    {f : Euc d × ℝ → ℝ} (h : MemCylinderW1p T q f) : MemCylinderW1p T p f :=
  let ⟨gt, hgt_mem, hgt⟩ := h.2
  ⟨h.1.mono_exponent hpq, gt, hgt_mem.mono_exponent hpq, hgt⟩

theorem MemCylinderSpaceW2p.mono_exponent {d : ℕ} {T : ℝ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    {f : Euc d × ℝ → ℝ} (h : MemCylinderSpaceW2p T q f) : MemCylinderSpaceW2p T p f :=
  let ⟨g, H, hg_mem, hH_mem, hH⟩ := h.2
  ⟨h.1.mono_exponent hpq, g, H, hg_mem.mono_exponent hpq, hH_mem.mono_exponent hpq, hH⟩

theorem MemCylinderSpaceW1p.add {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f₁ f₂ : Euc d × ℝ → ℝ}
    (h₁ : MemCylinderSpaceW1p T p f₁) (h₂ : MemCylinderSpaceW1p T p f₂) :
    MemCylinderSpaceW1p T p (fun x ↦ f₁ x + f₂ x) := by
  obtain ⟨g₁, hg₁_m, hg₁⟩ := h₁.2; obtain ⟨g₂, hg₂_m, hg₂⟩ := h₂.2
  exact ⟨h₁.1.add h₂.1, _, hg₁_m.add hg₂_m, hg₁.add hg₂⟩

theorem MemCylinderSpaceW1p.neg {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f : Euc d × ℝ → ℝ}
    (h : MemCylinderSpaceW1p T p f) : MemCylinderSpaceW1p T p (fun x ↦ -f x) := by
  obtain ⟨g, hg_m, hg⟩ := h.2
  exact ⟨h.1.neg, _, hg_m.neg, hg.neg⟩

theorem MemCylinderSpaceW1p.sub {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f₁ f₂ : Euc d × ℝ → ℝ}
    (h₁ : MemCylinderSpaceW1p T p f₁) (h₂ : MemCylinderSpaceW1p T p f₂) :
    MemCylinderSpaceW1p T p (fun x ↦ f₁ x - f₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem MemCylinderSpaceW1p.smul {d : ℕ} {T : ℝ} {p : ℝ≥0∞} (c : ℝ) {f : Euc d × ℝ → ℝ}
    (h : MemCylinderSpaceW1p T p f) : MemCylinderSpaceW1p T p (fun x ↦ c * f x) := by
  obtain ⟨g, hg_m, hg⟩ := h.2
  exact ⟨h.1.const_mul c, _, hg_m.const_smul c, hg.smul c⟩

theorem MemCylinderW1p.add {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f₁ f₂ : Euc d × ℝ → ℝ}
    (h₁ : MemCylinderW1p T p f₁) (h₂ : MemCylinderW1p T p f₂) :
    MemCylinderW1p T p (fun x ↦ f₁ x + f₂ x) := by
  obtain ⟨gt₁, hgt₁_m, hgt₁⟩ := h₁.2; obtain ⟨gt₂, hgt₂_m, hgt₂⟩ := h₂.2
  exact ⟨h₁.1.add h₂.1, _, hgt₁_m.add hgt₂_m, hgt₁.add hgt₂⟩

theorem MemCylinderW1p.neg {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f : Euc d × ℝ → ℝ}
    (h : MemCylinderW1p T p f) : MemCylinderW1p T p (fun x ↦ -f x) := by
  obtain ⟨gt, hgt_m, hgt⟩ := h.2
  exact ⟨h.1.neg, _, hgt_m.neg, hgt.neg⟩

theorem MemCylinderW1p.sub {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f₁ f₂ : Euc d × ℝ → ℝ}
    (h₁ : MemCylinderW1p T p f₁) (h₂ : MemCylinderW1p T p f₂) :
    MemCylinderW1p T p (fun x ↦ f₁ x - f₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem MemCylinderW1p.smul {d : ℕ} {T : ℝ} {p : ℝ≥0∞} (c : ℝ) {f : Euc d × ℝ → ℝ}
    (h : MemCylinderW1p T p f) : MemCylinderW1p T p (fun x ↦ c * f x) := by
  obtain ⟨gt, hgt_m, hgt⟩ := h.2
  exact ⟨h.1.smul c, _, hgt_m.const_mul c, hgt.smul c⟩

theorem MemCylinderSpaceW2p.add {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f₁ f₂ : Euc d × ℝ → ℝ}
    (h₁ : MemCylinderSpaceW2p T p f₁) (h₂ : MemCylinderSpaceW2p T p f₂) :
    MemCylinderSpaceW2p T p (fun x ↦ f₁ x + f₂ x) := by
  obtain ⟨g₁, H₁, hg₁_m, hH₁_m, hH₁⟩ := h₁.2
  obtain ⟨g₂, H₂, hg₂_m, hH₂_m, hH₂⟩ := h₂.2
  exact ⟨h₁.1.add h₂.1, _, _, hg₁_m.add hg₂_m, hH₁_m.add hH₂_m, hH₁.add hH₂⟩

theorem MemCylinderSpaceW2p.neg {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f : Euc d × ℝ → ℝ}
    (h : MemCylinderSpaceW2p T p f) : MemCylinderSpaceW2p T p (fun x ↦ -f x) := by
  obtain ⟨g, H, hg_m, hH_m, hH⟩ := h.2
  exact ⟨h.1.neg, _, _, hg_m.neg, hH_m.neg, hH.neg⟩

theorem MemCylinderSpaceW2p.sub {d : ℕ} {T : ℝ} {p : ℝ≥0∞} {f₁ f₂ : Euc d × ℝ → ℝ}
    (h₁ : MemCylinderSpaceW2p T p f₁) (h₂ : MemCylinderSpaceW2p T p f₂) :
    MemCylinderSpaceW2p T p (fun x ↦ f₁ x - f₂ x) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsCylinderContDiff.memCylinderSpaceW1p {d : ℕ} {T : ℝ} (p : ℝ≥0∞)
    {f : Euc d × ℝ → ℝ} (hf : IsCylinderContDiff T 1 f) : MemCylinderSpaceW1p T p f :=
  ⟨hf.memLp p, cylGrad f,
    ((hf.of_le (by exact_mod_cast (by decide : ((0 + 1 : ℕ) : ℕ∞) ≤ 1))).grad).memLp p,
    hf.hasCylinderWeakGrad⟩

theorem IsCylinderContDiff.memCylinderW1p {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞)
    {f : Euc d × ℝ → ℝ} (hf : IsCylinderContDiff T 1 f) : MemCylinderW1p T p f :=
  ⟨hf.memCylinderSpaceW1p p, cylTimeDeriv f,
    ((hf.of_le (by exact_mod_cast (by decide : ((0 + 1 : ℕ) : ℕ∞) ≤ 1))).timeDeriv).memLp p,
    hf.hasCylinderWeakTimeDeriv hT⟩

theorem IsCylinderContDiff.memCylinderSpaceW2p {d : ℕ} {T : ℝ} (p : ℝ≥0∞)
    {f : Euc d × ℝ → ℝ} (hf : IsCylinderContDiff T 2 f) : MemCylinderSpaceW2p T p f := by
  have hpi : ∀ i : Fin d, IsCylinderContDiff T 1 (cylPartialDeriv i f) := fun i ↦ by
    have : (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    exact (hf.of_le (by rw [this])).partialDeriv i
  have hpj : ∀ i j : Fin d, IsCylinderContDiff T 0 (cylPartialDeriv j (cylPartialDeriv i f)) :=
    fun i j ↦ (hpi i).partialDeriv j
  have hH_cd : IsCylinderContDiff T 0
      (fun p (i j : Fin d) ↦ cylPartialDeriv j (cylPartialDeriv i f) p) := by
    refine ⟨contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ (hpj i j).1, fun x t k ↦ ?_⟩
    ext i j; exact (hpj i j).2 x t k
  exact ⟨(hf.of_le (by exact_mod_cast (by decide : (1 : ℕ∞) ≤ 2))).memCylinderSpaceW1p p,
    cylGrad f, _, ((hf.of_le (by exact_mod_cast (by decide : (1 : ℕ∞) ≤ 2))).grad).memLp p,
    hH_cd.memLp p, hf.hasCylinderWeakHessian⟩

theorem IsCylinderContDiff.memCylinderParabolicW21p {d : ℕ} {T : ℝ} (hT : 0 < T) (p : ℝ≥0∞)
    {f : Euc d × ℝ → ℝ} (hf : IsCylinderContDiff T 2 f) : MemCylinderParabolicW21p T p f :=
  ⟨(hf.of_le (by exact_mod_cast (by decide : (1 : ℕ∞) ≤ 2))).memCylinderW1p hT p,
    hf.memCylinderSpaceW2p p⟩

theorem cylSpaceW1pNorm_nonneg (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) :
    0 ≤ cylSpaceW1pNorm d T p f :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem cylW1pNorm_nonneg (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) :
    0 ≤ cylW1pNorm d T p f :=
  add_nonneg (cylSpaceW1pNorm_nonneg d T p f) ENNReal.toReal_nonneg

theorem cylSpaceW2pNorm_nonneg (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) :
    0 ≤ cylSpaceW2pNorm d T p f :=
  add_nonneg (cylSpaceW1pNorm_nonneg d T p f) ENNReal.toReal_nonneg

theorem cylParabolicW21pNorm_nonneg (d : ℕ) (T : ℝ) (p : ℝ≥0∞) (f : Euc d × ℝ → ℝ) :
    0 ≤ cylParabolicW21pNorm d T p f :=
  add_nonneg (cylW1pNorm_nonneg d T p f) ENNReal.toReal_nonneg

end CylinderWeakDerivatives

end Papers.arxiv_2604_00681
