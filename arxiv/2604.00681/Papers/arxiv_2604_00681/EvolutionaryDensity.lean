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

public import Papers.arxiv_2604_00681.AdaptedMollifiers
public import Papers.arxiv_2604_00681.EvolutionaryTraces
public import Papers.arxiv_2604_00681.TorusEllipticFourier
public import Papers.arxiv_2604_00681.TorusRegularity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Rat.Init
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Countable `C^2`-Dense Rational Trigonometric Polynomials and Cylinder Mollification Measurability

Develops the first two building blocks for Section 4 (`Theorem 1.10`) of
*Weak-Strong Uniqueness for Second-Order Mean-Field Games*:

1. Countable `C^2`-dense rational trigonometric polynomials `ratTrigPoly` on `𝕋^d`
   (`exists_ratTrigPoly_C2_close`).
2. Carathéodory joint `AEStronglyMeasurable` lifting
   (`aestronglyMeasurable_cylinder_of_caratheodory`),
   joint measurability of spatial mollification and its first/second spatial derivatives on
   `cylinderMeasure d T`, and second-order weak derivative commutation
   `partialDeriv_partialDeriv_periodicMollify_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open PaperLib.Analysis.PDE PaperLib.UnitAddTorus
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Countable `C^2`-Dense Rational Trigonometric Polynomials -/

section RationalTrigDensity

/-- Finite rational trigonometric polynomial on `ℝ^d`, unit-periodic and `C^∞`. -/
@[expose] def ratTrigPoly {d : ℕ} (L : List ((Fin d → ℤ) × ℚ × ℚ)) (x : Euc d) : ℝ :=
  L.foldr
    (fun e acc ↦ (e.2.1 : ℝ) * fourierCos e.1 x - (e.2.2 : ℝ) * fourierSin e.1 x + acc) 0

@[simp]
theorem ratTrigPoly_nil {d : ℕ} (x : Euc d) :
    ratTrigPoly ([] : List ((Fin d → ℤ) × ℚ × ℚ)) x = 0 := rfl

@[simp]
theorem ratTrigPoly_cons {d : ℕ} (e : (Fin d → ℤ) × ℚ × ℚ) (L : List ((Fin d → ℤ) × ℚ × ℚ))
    (x : Euc d) :
    ratTrigPoly (e :: L) x =
      ((e.2.1 : ℝ) * fourierCos e.1 x - (e.2.2 : ℝ) * fourierSin e.1 x) + ratTrigPoly L x :=
  rfl

private lemma isPeriodicContDiff_zero_fn {d : ℕ} {n : WithTop ℕ∞} :
    IsPeriodicContDiff n (fun _ : Euc d ↦ (0 : ℝ)) :=
  ⟨contDiff_const, fun _ _ ↦ rfl⟩

theorem ratTrigPoly_isPeriodicContDiff {d : ℕ} (L : List ((Fin d → ℤ) × ℚ × ℚ)) :
    IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (ratTrigPoly L) := by
  induction L with
  | nil => exact isPeriodicContDiff_zero_fn
  | cons e L ih =>
    have hcos := (isPeriodicContDiff_fourierCos e.1).smul (e.2.1 : ℝ)
    have hsin := (isPeriodicContDiff_fourierSin e.1).smul (e.2.2 : ℝ)
    have heq : ratTrigPoly (e :: L) = fun x ↦
        ((e.2.1 : ℝ) * fourierCos e.1 x - (e.2.2 : ℝ) * fourierSin e.1 x) + ratTrigPoly L x :=
      funext (ratTrigPoly_cons e L)
    rw [heq]
    simpa only [smul_eq_mul] using (hcos.sub hsin).add ih

private lemma norm_euclideanSingle_le_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

private lemma abs_partialDeriv_partialDeriv_le_norm_iteratedFDeriv_two {d : ℕ}
    {g : Euc d → ℝ} (hg : ContDiff ℝ (2 : WithTop ℕ∞) g) (i j : Fin d) (x : Euc d) :
    |partialDeriv j (partialDeriv i g) x| ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hfn : partialDeriv i g =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘ fderiv ℝ g :=
    funext fun y ↦ partialDeriv_apply i g y
  have h2 : (iteratedFDeriv ℝ 2 g x)
      ![EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] =
      (fderiv ℝ (fderiv ℝ g) x) (EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [partialDeriv_apply, hfn,
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp
      x hdf.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ← h2, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  calc ‖iteratedFDeriv ℝ 2 g x‖ * ∏ m : Fin 2,
        ‖(![EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single i (1 : ℝ)] : Fin 2 → Euc d) m‖
      ≤ ‖iteratedFDeriv ℝ 2 g x‖ * (1 * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [Fin.prod_univ_two]
        exact mul_le_mul (norm_euclideanSingle_le_one j) (norm_euclideanSingle_le_one i)
          (norm_nonneg _) zero_le_one
    _ = ‖iteratedFDeriv ℝ 2 g x‖ := by ring

private lemma abs_laplacian_le_norm_iteratedFDeriv_two {d : ℕ} {g : Euc d → ℝ}
    (hg : ContDiff ℝ (2 : WithTop ℕ∞) g) (x : Euc d) :
    |Δ g x| ≤ (d : ℝ) * ‖iteratedFDeriv ℝ 2 g x‖ := by
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hg.contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin d, |partialDeriv i (partialDeriv i g) x|
      ≤ ∑ _i : Fin d, ‖iteratedFDeriv ℝ 2 g x‖ :=
        Finset.sum_le_sum fun i _ ↦
          abs_partialDeriv_partialDeriv_le_norm_iteratedFDeriv_two hg i i x
    _ = (d : ℝ) * ‖iteratedFDeriv ℝ 2 g x‖ := by simp

private lemma partialDeriv_sub_eq {d : ℕ} {f g : Euc d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin d) :
    partialDeriv i (fun y ↦ f y - g y) = fun y ↦ partialDeriv i f y - partialDeriv i g y := by
  funext y
  have hsub : HasFDerivAt (fun z ↦ f z - g z) (fderiv ℝ f y - fderiv ℝ g y) y :=
    (hf y).hasFDerivAt.sub (hg y).hasFDerivAt
  rw [partialDeriv_apply, hsub.fderiv, sub_apply,
    partialDeriv_apply, partialDeriv_apply]

lemma laplacian_sub_eq {d : ℕ} {f g : Euc d → ℝ}
    (hf : ContDiff ℝ (2 : WithTop ℕ∞) f) (hg : ContDiff ℝ (2 : WithTop ℕ∞) g) (x : Euc d) :
    Δ f x - Δ g x = Δ (fun y ↦ f y - g y) x := by
  have hfg : ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦ f y - g y) := hf.sub hg
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hf.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hg.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hfg.contDiffAt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf2 : DifferentiableAt ℝ (partialDeriv i f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x
  have hg2 : DifferentiableAt ℝ (partialDeriv i g) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero x
  have hsub : HasFDerivAt (fun z ↦ partialDeriv i f z - partialDeriv i g z)
      (fderiv ℝ (partialDeriv i f) x - fderiv ℝ (partialDeriv i g) x) x :=
    hf2.hasFDerivAt.sub hg2.hasFDerivAt
  rw [partialDeriv_sub_eq (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) i]
  have hpd : partialDeriv i (fun y ↦ partialDeriv i f y - partialDeriv i g y) x =
      partialDeriv i (partialDeriv i f) x - partialDeriv i (partialDeriv i g) x := by
    rw [partialDeriv_apply, hsub.fderiv, sub_apply, partialDeriv_apply, partialDeriv_apply]
  exact hpd.symm

private lemma partialDeriv_sum_finset {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Euc d → ℝ) (hf : ∀ k ∈ s, Differentiable ℝ (f k)) (i : Fin d) (x : Euc d) :
    partialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv i (f k) x := by
  rw [partialDeriv_apply, (HasFDerivAt.fun_sum fun k hk ↦ (hf k hk x).hasFDerivAt).fderiv,
    sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (partialDeriv_apply i (f k) x).symm

private lemma partialDeriv_const_mul_eq {d : ℕ} (c : ℝ) {f : Euc d → ℝ}
    (hf : Differentiable ℝ f) (i : Fin d) (x : Euc d) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  rw [partialDeriv_apply, ((hf x).hasFDerivAt.const_mul c).fderiv, smul_apply,
    smul_eq_mul, partialDeriv_apply]

private lemma laplacian_sum_finset {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Euc d → ℝ) (hf : ∀ k ∈ s, ContDiff ℝ (2 : WithTop ℕ∞) (f k)) (x : Euc d) :
    Δ (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, Δ (f k) x := by
  have hsum_cd : ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦ ∑ k ∈ s, f k y) :=
    ContDiff.sum fun k hk ↦ hf k hk
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hsum_cd.contDiffAt]
  have hswap : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun y ↦ ∑ k ∈ s, f k y)) x =
        ∑ k ∈ s, partialDeriv i (partialDeriv i (f k)) x := fun i ↦ by
    have h1 : ∀ y, partialDeriv i (fun z ↦ ∑ k ∈ s, f k z) y =
        ∑ k ∈ s, partialDeriv i (f k) y := fun y ↦
      partialDeriv_sum_finset s f (fun k hk ↦ (hf k hk).differentiable (by norm_num)) i y
    rw [funext h1]
    exact partialDeriv_sum_finset s (fun k ↦ partialDeriv i (f k)) (fun k hk ↦
      ((hf k hk).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const |>.differentiable
        one_ne_zero) i x
  simp_rw [hswap]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k hk ↦
    (laplacian_eq_sum_partialDeriv_of_contDiffAt (hf k hk).contDiffAt).symm

lemma laplacian_const_mul_eq {d : ℕ} (c : ℝ) {f : Euc d → ℝ}
    (hf : ContDiff ℝ (2 : WithTop ℕ∞) f) (x : Euc d) :
    Δ (fun y ↦ c * f y) x = c * Δ f x := by
  have h1 : ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦ c * f y) := contDiff_const.mul hf
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt h1.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpd : partialDeriv i (fun y ↦ c * f y) = fun y ↦ c * partialDeriv i f y :=
    funext fun y ↦ partialDeriv_const_mul_eq c (hf.differentiable (by norm_num)) i y
  rw [hpd]
  exact partialDeriv_const_mul_eq c
    (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero) i x

private lemma isPeriodicContDiff_C2_bound {d : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ∃ M ≥ (1 : ℝ), ∀ x : Euc d, |f x| ≤ M ∧ ‖∇ f x‖ ≤ M ∧ |Δ f x| ≤ M := by
  have hf1 : IsPeriodicContDiff 1 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf2 : IsPeriodicContDiff 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M1, _, hM1⟩ := (hf.of_le bot_le).bounded
  obtain ⟨M2, _, hM2⟩ := hf1.gradient_of_one.bounded
  obtain ⟨M3, _, hM3⟩ := (IsPeriodicContDiff.laplacian_periodic (n := 0) hf2).bounded
  refine ⟨max 1 (max M1 (max M2 M3)), le_max_left _ _, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · have h1 := hM1 x; rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_max_left M1 _).trans (le_max_right 1 _))
  · exact (hM2 x).trans ((le_max_left M2 M3).trans ((le_max_right M1 _).trans (le_max_right 1 _)))
  · have h3 := hM3 x; rw [Real.norm_eq_abs] at h3
    exact h3.trans ((le_max_right M2 M3).trans ((le_max_right M1 _).trans (le_max_right 1 _)))

private lemma norm_sum_trig_error_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (T : Finset (Fin d → ℤ)) (δ : ℝ) (hδ : 0 ≤ δ) (a b : (Fin d → ℤ) → ℝ)
    (ha : ∀ k, |a k| ≤ δ) (hb : ∀ k, |b k| ≤ δ)
    (expr : (Fin d → ℤ) → E)
    (g₁ g₂ : (Fin d → ℤ) → E) (w₁ w₂ : (Fin d → ℤ) → ℝ)
    (hg₁ : ∀ k, ‖g₁ k‖ ≤ w₁ k) (hg₂ : ∀ k, ‖g₂ k‖ ≤ w₂ k)
    (M : ℝ) (hM : ∑ k ∈ T, (w₁ k + w₂ k) ≤ M)
    (hexpr : ∀ k, ‖expr k‖ ≤ |a k| * ‖g₁ k‖ + |b k| * ‖g₂ k‖) :
    ‖∑ k ∈ T, expr k‖ ≤ δ * M := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ T, ‖expr k‖
      ≤ ∑ k ∈ T, δ * (w₁ k + w₂ k) := by
        refine Finset.sum_le_sum fun k _ ↦ (hexpr k).trans ?_
        rw [mul_add]
        exact add_le_add
          (mul_le_mul (ha k) (hg₁ k) (norm_nonneg _) hδ)
          (mul_le_mul (hb k) (hg₂ k) (norm_nonneg _) hδ)
    _ ≤ δ * M := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hM hδ

/-- Smooth `C^∞_per` functions can be uniformly approximated in `C^2` by `ratTrigPoly`. -/
theorem exists_ratTrigPoly_C2_close {d : ℕ} {φ : Euc d → ℝ}
    (hφ : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List ((Fin d → ℤ) × ℚ × ℚ), ∀ x : Euc d,
      |ratTrigPoly L x - φ x| < ε ∧
      ‖∇ (ratTrigPoly L) x - ∇ φ x‖ < ε ∧
      |Δ (ratTrigPoly L) x - Δ φ x| < ε := by
  let m := d + 5
  have hm2 : 2 ≤ m := by omega
  have hr2 : d < 2 * (m - 2) := by omega
  have hm0 : 0 < m := by omega
  have hr0 : d < 2 * m := by omega
  let uSob : UnitAddTorus.PeriodicSobolev d 1 m :=
    ⟨torusL2Equiv d (((hφ.of_le bot_le).memLp 2).toLp φ),
      memPeriodicSobolev_of_isPeriodicContDiff m (hφ.of_le (WithTop.coe_le_coe.mpr le_top))⟩
  obtain ⟨C, hC, hC_bd⟩ := exists_norm_iteratedFDeriv_fourierEval_le hm2 hr2
  have hscale : (0 : ℝ) < C * ((d : ℝ) + 1) := mul_pos hC (by positivity)
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp (UnitAddTorus.PeriodicSobolev.tendsto_freqTrunc uSob)
    (ε / (2 * (C * ((d : ℝ) + 1)))) (by positivity)
  let vS := UnitAddTorus.PeriodicSobolev.freqTrunc S uSob
  have hS_norm : ‖uSob - vS‖ < ε / (2 * (C * ((d : ℝ) + 1))) := by
    simpa [vS, dist_eq_norm, norm_sub_rev] using hS S Finset.Subset.rfl
  let F : Euc d → ℝ := symmTrigSum S uSob
  have hF_apply : F = fun x ↦ ∑ k ∈ S ∪ S.image Neg.neg,
      (torusCosCoeff uSob.val k * fourierCos k x -
        torusSinCoeff uSob.val k * fourierSin k x) :=
    funext (symmTrigSum_apply S uSob)
  have hF_cd : IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) F := by
    rw [hF_apply]
    induction (S ∪ S.image Neg.neg) using Finset.induction_on with
    | empty => simpa using isPeriodicContDiff_zero_fn (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hterm := ((isPeriodicContDiff_fourierCos a).smul (torusCosCoeff uSob.val a)).sub
        ((isPeriodicContDiff_fourierSin a).smul (torusSinCoeff uSob.val a))
      simpa only [smul_eq_mul] using hterm.add ih
  have heq_diff : fourierEval (uSob - vS) = fun x ↦ φ x - F x := by
    refine eq_of_isUnitPeriodic_of_continuous_of_ae_eq
      (fourierEval_isPeriodicContDiff hm2 hr2 (uSob - vS)).1.continuous
      (hφ.1.continuous.sub hF_cd.1.continuous)
      (fourierEval_isPeriodicContDiff hm2 hr2 (uSob - vS)).2 (hφ.2.sub hF_cd.2) ?_
    have h1 := fourierEval_ae_eq hm0 hr0 (uSob - vS)
    have h2 : toEucFun (uSob - vS).val =ᵐ[torusMeasure d]
        fun x ↦ toEucFun uSob.val x - toEucFun vS.val x := by
      have hlp : (memLp_toEucFun (uSob - vS).val).toLp (toEucFun (uSob - vS).val) =
          ((memLp_toEucFun uSob.val).sub (memLp_toEucFun vS.val)).toLp
            (fun x ↦ toEucFun uSob.val x - toEucFun vS.val x) := by
        rw [toLp_toEucFun, show (uSob - vS).val = uSob.val - vS.val from rfl, map_sub,
          ← toLp_toEucFun uSob.val, ← toLp_toEucFun vS.val, ← MemLp.toLp_sub]
        rfl
      exact (MemLp.toLp_eq_toLp_iff _ _).mp hlp
    filter_upwards [h1, h2, toEucFun_torusL2Equiv_ae ((hφ.of_le bot_le).memLp 2),
      symmTrigSum_ae_eq_freqTrunc S uSob] with x hx1 hx2 hx3 hx4
    dsimp only [F] at *
    rw [hx1, hx2, ← hx4]
    change toEucFun uSob.val x - toEucFun vS.val x = φ x - toEucFun vS.val x
    have hu_eq : toEucFun uSob.val x = φ x := by simpa [uSob] using hx3
    rw [hu_eq]
  have hF_close : ∀ x : Euc d,
      |F x - φ x| ≤ ε / 2 ∧ ‖∇ F x - ∇ φ x‖ ≤ ε / 2 ∧ |Δ F x - Δ φ x| ≤ ε / 2 := fun x ↦ by
    have hcd_diff := (fourierEval_isPeriodicContDiff hm2 hr2 (uSob - vS)).1
    have hcd_φ := hφ.1.of_le (WithTop.coe_le_coe.mpr (by simp : (2 : ℕ∞) ≤ ⊤))
    have hcd_F := hF_cd.1.of_le (WithTop.coe_le_coe.mpr (by simp : (2 : ℕ∞) ≤ ⊤))
    have hlt := mul_lt_mul_of_pos_left hS_norm hscale
    have heq_s : C * ((d : ℝ) + 1) * (ε / (2 * (C * ((d : ℝ) + 1)))) = ε / 2 := by field_simp
    have hb0 : C * ‖uSob - vS‖ ≤ ε / 2 := by
      have : 0 ≤ C * ‖uSob - vS‖ := mul_nonneg hC.le (norm_nonneg _)
      nlinarith
    have hb1 : (d : ℝ) * (C * ‖uSob - vS‖) ≤ ε / 2 := by
      have : 0 ≤ C * ‖uSob - vS‖ := mul_nonneg hC.le (norm_nonneg _)
      nlinarith
    refine ⟨?_, ?_, ?_⟩
    · have := hC_bd (uSob - vS) 0 (by omega) x
      rw [norm_iteratedFDeriv_zero, heq_diff, Real.norm_eq_abs, abs_sub_comm] at this
      exact this.trans hb0
    · have hgd : ∇ (fun y ↦ φ y - F y) x = ∇ φ x - ∇ F x := by
        have hfd : HasFDerivAt (fun y ↦ φ y - F y) (fderiv ℝ φ x - fderiv ℝ F x) x :=
          (hcd_φ.differentiable (by norm_num) x).hasFDerivAt.sub
            (hcd_F.differentiable (by norm_num) x).hasFDerivAt
        dsimp [gradient]
        rw [hfd.fderiv, map_sub]
      rw [norm_sub_rev, ← hgd, ← heq_diff]
      dsimp [gradient]
      rw [LinearIsometryEquiv.norm_map, ← norm_iteratedFDeriv_one]
      exact (hC_bd (uSob - vS) 1 (by omega) x).trans hb0
    · rw [abs_sub_comm, laplacian_sub_eq hcd_φ hcd_F, ← heq_diff]
      exact ((abs_laplacian_le_norm_iteratedFDeriv_two hcd_diff x).trans
        (mul_le_mul_of_nonneg_left (hC_bd (uSob - vS) 2 (by omega) x)
          (Nat.cast_nonneg d))).trans hb1
  let T : Finset (Fin d → ℤ) := S ∪ S.image Neg.neg
  have hcos_b := fun k : Fin d → ℤ ↦ isPeriodicContDiff_C2_bound (isPeriodicContDiff_fourierCos k)
  have hsin_b := fun k : Fin d → ℤ ↦ isPeriodicContDiff_C2_bound (isPeriodicContDiff_fourierSin k)
  let M : ℝ := 1 + ∑ k ∈ T, (Classical.choose (hcos_b k) + Classical.choose (hsin_b k))
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ k ∈ T, (Classical.choose (hcos_b k) + Classical.choose (hsin_b k)) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg
        (zero_le_one.trans (Classical.choose_spec (hcos_b k)).1)
        (zero_le_one.trans (Classical.choose_spec (hsin_b k)).1)
    linarith
  let δ := ε / (4 * M)
  have hδ : 0 < δ := by positivity
  let pRat : (Fin d → ℤ) → ℚ := fun k ↦
    Classical.choose (exists_rat_btwn (sub_lt_self (torusCosCoeff uSob.val k) hδ))
  let qRat : (Fin d → ℤ) → ℚ := fun k ↦
    Classical.choose (exists_rat_btwn (sub_lt_self (torusSinCoeff uSob.val k) hδ))
  have hpRat_bd : ∀ k, |(pRat k : ℝ) - torusCosCoeff uSob.val k| ≤ δ := fun k ↦ by
    have h := Classical.choose_spec (exists_rat_btwn (sub_lt_self (torusCosCoeff uSob.val k) hδ))
    exact (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩).le
  have hqRat_bd : ∀ k, |(qRat k : ℝ) - torusSinCoeff uSob.val k| ≤ δ := fun k ↦ by
    have h := Classical.choose_spec (exists_rat_btwn (sub_lt_self (torusSinCoeff uSob.val k) hδ))
    exact (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩).le
  let L : List ((Fin d → ℤ) × ℚ × ℚ) := T.toList.map fun k ↦ (k, pRat k, qRat k)
  refine ⟨L, fun x ↦ ?_⟩
  have hL_eq : ∀ y : Euc d, ratTrigPoly L y = ∑ k ∈ T,
      ((pRat k : ℝ) * fourierCos k y - (qRat k : ℝ) * fourierSin k y) := fun y ↦ by
    have hl : ratTrigPoly L y =
        (T.toList.map fun k ↦ (pRat k : ℝ) * fourierCos k y -
          (qRat k : ℝ) * fourierSin k y).sum := by
      dsimp [L]
      induction T.toList with
      | nil => rfl
      | cons a tl ih => simp [ratTrigPoly_cons, ih]
    rw [hl]
    have hm : (T.toList.map fun k ↦ (pRat k : ℝ) * fourierCos k y -
        (qRat k : ℝ) * fourierSin k y).sum =
        (T.1.map fun k ↦ (pRat k : ℝ) * fourierCos k y -
          (qRat k : ℝ) * fourierSin k y).sum := by
      rw [← T.coe_toList]; rfl
    rw [hm]; rfl
  have hdiff_eq : ∀ y : Euc d, ratTrigPoly L y - F y = ∑ k ∈ T,
      (((pRat k : ℝ) - torusCosCoeff uSob.val k) * fourierCos k y -
        ((qRat k : ℝ) - torusSinCoeff uSob.val k) * fourierSin k y) := fun y ↦ by
    rw [hL_eq y, hF_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm_cd : ∀ k : Fin d → ℤ, ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦
      ((pRat k : ℝ) - torusCosCoeff uSob.val k) * fourierCos k y -
        ((qRat k : ℝ) - torusSinCoeff uSob.val k) * fourierSin k y) := fun k ↦
    (contDiff_const.mul ((isPeriodicContDiff_fourierCos k).1.of_le
      (WithTop.coe_le_coe.mpr le_top))).sub
      (contDiff_const.mul ((isPeriodicContDiff_fourierSin k).1.of_le
        (WithTop.coe_le_coe.mpr le_top)))
  have hL2 : ContDiff ℝ (2 : WithTop ℕ∞) (ratTrigPoly L) :=
    (ratTrigPoly_isPeriodicContDiff L).1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hF2 : ContDiff ℝ (2 : WithTop ℕ∞) F := hF_cd.1.of_le (WithTop.coe_le_coe.mpr le_top)
  have hgrad_diff : ∇ (ratTrigPoly L) x - ∇ F x = ∑ k ∈ T,
      (((pRat k : ℝ) - torusCosCoeff uSob.val k) • ∇ (fourierCos k) x -
        ((qRat k : ℝ) - torusSinCoeff uSob.val k) • ∇ (fourierSin k) x) := by
    have hfd_sub : HasFDerivAt (fun y ↦ ratTrigPoly L y - F y)
        (fderiv ℝ (ratTrigPoly L) x - fderiv ℝ F x) x :=
      (hL2.differentiable (by norm_num) x).hasFDerivAt.sub
        (hF2.differentiable (by norm_num) x).hasFDerivAt
    dsimp [gradient]
    rw [← map_sub, ← hfd_sub.fderiv,
      show (fun y ↦ ratTrigPoly L y - F y) = fun y ↦ ∑ k ∈ T,
        (((pRat k : ℝ) - torusCosCoeff uSob.val k) * fourierCos k y -
          ((qRat k : ℝ) - torusSinCoeff uSob.val k) * fourierSin k y) from funext hdiff_eq,
      (HasFDerivAt.fun_sum fun k _ ↦
        ((hterm_cd k).differentiable (by norm_num) x).hasFDerivAt).fderiv, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc := ((isPeriodicContDiff_fourierCos k).1.of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero x |>.hasFDerivAt
    have hs := ((isPeriodicContDiff_fourierSin k).1.of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero x |>.hasFDerivAt
    have hfd_k : HasFDerivAt
        (fun y ↦ ((pRat k : ℝ) - torusCosCoeff uSob.val k) * fourierCos k y -
          ((qRat k : ℝ) - torusSinCoeff uSob.val k) * fourierSin k y)
        (((pRat k : ℝ) - torusCosCoeff uSob.val k) • fderiv ℝ (fourierCos k) x -
          ((qRat k : ℝ) - torusSinCoeff uSob.val k) • fderiv ℝ (fourierSin k) x) x :=
      (hc.const_mul _).sub (hs.const_mul _)
    rw [hfd_k.fderiv, map_sub, map_smul, map_smul]
  have hlap_diff : Δ (ratTrigPoly L) x - Δ F x = ∑ k ∈ T,
      (((pRat k : ℝ) - torusCosCoeff uSob.val k) * Δ (fourierCos k) x -
        ((qRat k : ℝ) - torusSinCoeff uSob.val k) * Δ (fourierSin k) x) := by
    rw [laplacian_sub_eq hL2 hF2,
      show (fun y ↦ ratTrigPoly L y - F y) = fun y ↦ ∑ k ∈ T,
        (((pRat k : ℝ) - torusCosCoeff uSob.val k) * fourierCos k y -
          ((qRat k : ℝ) - torusSinCoeff uSob.val k) * fourierSin k y) from funext hdiff_eq,
      laplacian_sum_finset T _ (fun k _ ↦ hterm_cd k) x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc2 := (isPeriodicContDiff_fourierCos k).1.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hs2 := (isPeriodicContDiff_fourierSin k).1.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    rw [← laplacian_sub_eq (contDiff_const.mul hc2) (contDiff_const.mul hs2) x,
      laplacian_const_mul_eq _ hc2 x, laplacian_const_mul_eq _ hs2 x]
  have hδM : δ * M = ε / 4 := by dsimp [δ]; field_simp
  have hM_le : ∑ k ∈ T, (Classical.choose (hcos_b k) + Classical.choose (hsin_b k)) ≤ M := by
    dsimp [M]; linarith
  have hF_bd := hF_close x
  refine ⟨?_, ?_, ?_⟩
  · have hb := norm_sum_trig_error_le T δ hδ.le _ _ hpRat_bd hqRat_bd
      (expr := fun k ↦ ((pRat k : ℝ) - torusCosCoeff uSob.val k) * fourierCos k x -
        ((qRat k : ℝ) - torusSinCoeff uSob.val k) * fourierSin k x)
      (fun k ↦ fourierCos k x) (fun k ↦ fourierSin k x) _ _
      (fun k ↦ by simpa [Real.norm_eq_abs] using (Classical.choose_spec (hcos_b k)).2 x |>.1)
      (fun k ↦ by simpa [Real.norm_eq_abs] using (Classical.choose_spec (hsin_b k)).2 x |>.1)
      M hM_le (fun k ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs])
    rw [← hdiff_eq x, Real.norm_eq_abs] at hb
    calc |ratTrigPoly L x - φ x| ≤ |ratTrigPoly L x - F x| + |F x - φ x| := abs_sub_le _ _ _
      _ ≤ δ * M + ε / 2 := add_le_add hb hF_bd.1
      _ = 3 * ε / 4 := by linarith
      _ < ε := by linarith
  · have hb := norm_sum_trig_error_le T δ hδ.le _ _ hpRat_bd hqRat_bd
      (expr := fun k ↦ ((pRat k : ℝ) - torusCosCoeff uSob.val k) • ∇ (fourierCos k) x -
        ((qRat k : ℝ) - torusSinCoeff uSob.val k) • ∇ (fourierSin k) x)
      (fun k ↦ ∇ (fourierCos k) x) (fun k ↦ ∇ (fourierSin k) x) _ _
      (fun k ↦ (Classical.choose_spec (hcos_b k)).2 x |>.2.1)
      (fun k ↦ (Classical.choose_spec (hsin_b k)).2 x |>.2.1)
      M hM_le (fun k ↦ by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
    rw [← hgrad_diff] at hb
    calc ‖∇ (ratTrigPoly L) x - ∇ φ x‖
        ≤ ‖∇ (ratTrigPoly L) x - ∇ F x‖ + ‖∇ F x - ∇ φ x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ * M + ε / 2 := add_le_add hb hF_bd.2.1
      _ = 3 * ε / 4 := by linarith
      _ < ε := by linarith
  · have hb := norm_sum_trig_error_le T δ hδ.le _ _ hpRat_bd hqRat_bd
      (expr := fun k ↦ ((pRat k : ℝ) - torusCosCoeff uSob.val k) * Δ (fourierCos k) x -
        ((qRat k : ℝ) - torusSinCoeff uSob.val k) * Δ (fourierSin k) x)
      (fun k ↦ Δ (fourierCos k) x) (fun k ↦ Δ (fourierSin k) x) _ _
      (fun k ↦ by simpa [Real.norm_eq_abs] using (Classical.choose_spec (hcos_b k)).2 x |>.2.2)
      (fun k ↦ by simpa [Real.norm_eq_abs] using (Classical.choose_spec (hsin_b k)).2 x |>.2.2)
      M hM_le (fun k ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs])
    rw [← hlap_diff, Real.norm_eq_abs] at hb
    calc |Δ (ratTrigPoly L) x - Δ φ x| ≤ |Δ (ratTrigPoly L) x - Δ F x| + |Δ F x - Δ φ x| :=
          abs_sub_le _ _ _
      _ ≤ δ * M + ε / 2 := add_le_add hb hF_bd.2.2
      _ = 3 * ε / 4 := by linarith
      _ < ε := by linarith

end RationalTrigDensity

/-! ### 2. Carathéodory Joint Measurability and Spatial Mollification on the Cylinder -/

section CaratheodoryAndSpatialMollification

private def dyadicCellMid (d n : ℕ) (α : Fin d → Fin (2 ^ n)) : Euc d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    (((α i : ℕ) : ℝ) + 1 / 2) / ((2 ^ n : ℕ) : ℝ) - 1 / 2

private lemma dyadicCellMid_mem {d n : ℕ} (α : Fin d → Fin (2 ^ n)) :
    dyadicCellMid d n α ∈ unitCube d := by
  intro i
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hlt : ((α i : ℕ) : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (α i).isLt
  have h0 : (0 : ℝ) < ((α i : ℕ) : ℝ) + 1 / 2 := by positivity
  have h1 : ((α i : ℕ) : ℝ) + 1 / 2 < ((2 ^ n : ℕ) : ℝ) := by linarith
  change ((((α i : ℕ) : ℝ) + 1 / 2) / ((2 ^ n : ℕ) : ℝ) - 1 / 2) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  rw [Set.mem_Ioo]
  have hdiv0 : 0 < (((α i : ℕ) : ℝ) + 1 / 2) / ((2 ^ n : ℕ) : ℝ) := div_pos h0 hNpos
  have hdiv1 : (((α i : ℕ) : ℝ) + 1 / 2) / ((2 ^ n : ℕ) : ℝ) < 1 := (div_lt_one hNpos).mpr h1
  exact ⟨by linarith, by linarith⟩

private def dyadicCellSet (d n : ℕ) (α : Fin d → Fin (2 ^ n)) : Set (Euc d) :=
  unitCube d ∩ {x : Euc d | ∀ i : Fin d, ⌊((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)⌋ = (α i : ℤ)}

private lemma measurableSet_dyadicCellSet (d n : ℕ) (α : Fin d → Fin (2 ^ n)) :
    MeasurableSet (dyadicCellSet d n α) := by
  have hset : dyadicCellSet d n α = unitCube d ∩
      ⋂ i : Fin d, {x : Euc d | ⌊((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)⌋ = (α i : ℤ)} := by
    ext x; simp [dyadicCellSet]
  rw [hset]
  refine (measurableSet_unitCube d).inter (MeasurableSet.iInter fun i ↦ ?_)
  have hpre : {x : Euc d | ⌊((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)⌋ = (α i : ℤ)} =
      (fun x : Euc d ↦ ((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)) ⁻¹'
        Set.Ico ((α i : ℤ) : ℝ) (((α i : ℤ) : ℝ) + 1) := by
    ext x; simp [Int.floor_eq_iff]
  rw [hpre]
  exact measurableSet_Ico.preimage
    (continuous_const.mul ((EuclideanSpace.proj i).continuous.add continuous_const)).measurable

private lemma exists_unique_dyadicCellSet {d n : ℕ} {x : Euc d} (hx : x ∈ unitCube d) :
    ∃! α : Fin d → Fin (2 ^ n), x ∈ dyadicCellSet d n α := by
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hbd : ∀ i : Fin d, 0 ≤ ⌊((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)⌋ ∧
      ⌊((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)⌋ < ((2 ^ n : ℕ) : ℤ) := fun i ↦ by
    have hxi := hx i
    rw [Set.mem_Ioo] at hxi
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg hNpos.le (by linarith)), Int.floor_lt.mpr ?_⟩
    exact_mod_cast (by nlinarith : ((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2) < ((2 ^ n : ℕ) : ℝ))
  let α : Fin d → Fin (2 ^ n) := fun i ↦
    ⟨⌊((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)⌋.toNat, by
      have h1 := (hbd i).1; have h2 := (hbd i).2; omega⟩
  refine ⟨α, ⟨hx, fun i ↦ ?_⟩, fun β hβ ↦ funext fun i ↦ Fin.ext ?_⟩
  · exact (Int.toNat_of_nonneg (hbd i).1).symm
  · have hβi : ⌊((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)⌋ = (β i : ℤ) := hβ.2 i
    have hαi : (α i : ℤ) = ⌊((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)⌋ :=
      Int.toNat_of_nonneg (hbd i).1
    exact Int.ofNat.inj (hβi.symm.trans hαi.symm)

private lemma dist_dyadicCellMid_le {d n : ℕ} {x : Euc d} {α : Fin d → Fin (2 ^ n)}
    (hx : x ∈ dyadicCellSet d n α) :
    dist (dyadicCellMid d n α) x ≤ Real.sqrt d / (2 : ℝ) ^ n := by
  have hNpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hcoord : ∀ i : Fin d, ‖dyadicCellMid d n α i - x i‖ ≤ 1 / ((2 ^ n : ℕ) : ℝ) := fun i ↦ by
    have hfl := Int.floor_le (((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2))
    have hfl1 := Int.lt_floor_add_one (((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2))
    rw [hx.2 i] at hfl hfl1
    have h0 : ((α i : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2) := by exact_mod_cast hfl
    have h1 : ((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2) < ((α i : ℕ) : ℝ) + 1 := by exact_mod_cast hfl1
    have hsub : |((α i : ℕ) : ℝ) + 1 / 2 - ((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have heq : dyadicCellMid d n α i - x i =
        (((α i : ℕ) : ℝ) + 1 / 2 - ((2 ^ n : ℕ) : ℝ) * (x i + 1 / 2)) / ((2 ^ n : ℕ) : ℝ) := by
      dsimp [dyadicCellMid]; field_simp; ring
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right hsub hNpos.le
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin d, dist (dyadicCellMid d n α i) (x i) ^ 2 ≤
      (d : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ 2 := by
    calc ∑ i : Fin d, dist (dyadicCellMid d n α i) (x i) ^ 2
        ≤ ∑ _i : Fin d, (1 / ((2 ^ n : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (by
            simpa [Real.dist_eq, Real.norm_eq_abs] using hcoord i) 2
      _ = (d : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ 2 := by simp; ring
  calc Real.sqrt (∑ i : Fin d, dist (dyadicCellMid d n α i) (x i) ^ 2)
      ≤ Real.sqrt ((d : ℝ) / ((2 ^ n : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d / (2 : ℝ) ^ n := by
        rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq hNpos.le]; norm_cast

/-- **Carathéodory joint `AEStronglyMeasurable` lifting** on `𝕋^d × (0, T)`. -/
theorem aestronglyMeasurable_cylinder_of_caratheodory {d : ℕ} {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] {F : Euc d × ℝ → E}
    (h_t : ∀ x ∈ unitCube d,
      AEStronglyMeasurable (fun t ↦ F (x, t)) (volume.restrict (Set.Ioo 0 T)))
    (h_x : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ContinuousOn (fun x ↦ F (x, t)) (unitCube d)) :
    AEStronglyMeasurable F (cylinderMeasure d T) := by
  let approx : ℕ → Euc d × ℝ → E := fun n p ↦
    ∑ α : Fin d → Fin (2 ^ n),
      (dyadicCellSet d n α ×ˢ (Set.univ : Set ℝ)).indicator
        (fun q ↦ F (dyadicCellMid d n α, q.2)) p
  have h_asm : ∀ n : ℕ, AEStronglyMeasurable (approx n) (cylinderMeasure d T) := fun n ↦ by
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d → Fin (2 ^ n)))
      fun α _ ↦ ?_
    exact ((h_t (dyadicCellMid d n α) (dyadicCellMid_mem α)).comp_snd
      (μ := torusMeasure d)).indicator ((measurableSet_dyadicCellSet d n α).prod MeasurableSet.univ)
  obtain ⟨N_t, hN_t_sub, hN_t_meas, hN_t_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp h_x)
  let goodSet : Set (Euc d × ℝ) := unitCube d ×ˢ N_tᶜ
  have hgood_meas : MeasurableSet goodSet := (measurableSet_unitCube d).prod hN_t_meas.compl
  have hgood_ae : ∀ᵐ p ∂cylinderMeasure d T, p ∈ goodSet := by
    refine (Measure.ae_prod_iff_ae_ae hgood_meas).mpr ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
    have hcomp : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), t ∉ N_t :=
      ae_iff.mpr (by simpa [compl_compl] using hN_t_null)
    filter_upwards [hcomp] with t ht
    exact ⟨hx, ht⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop h_asm ?_
  filter_upwards [hgood_ae] with p hp
  have hcont : ContinuousOn (fun x ↦ F (x, p.2)) (unitCube d) := by
    by_contra hnc; exact hp.2 (hN_t_sub hnc)
  have hdist_tend : Tendsto (fun n : ℕ ↦ (Real.sqrt d : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hmid_tend : Tendsto (fun n : ℕ ↦ dyadicCellMid d n
      (Classical.choose (exists_unique_dyadicCellSet (n := n) hp.1).exists)) atTop (𝓝 p.1) := by
    rw [Metric.tendsto_atTop] at hdist_tend ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hdist_tend ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle := dist_dyadicCellMid_le
      (Classical.choose_spec (exists_unique_dyadicCellSet (n := n) hp.1).exists)
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact hle.trans_lt hlt
  have hev : ∀ n : ℕ, approx n p =
      F (dyadicCellMid d n (Classical.choose (exists_unique_dyadicCellSet (n := n) hp.1).exists),
        p.2) := fun n ↦ by
    dsimp only [approx]
    let α₀ := Classical.choose (exists_unique_dyadicCellSet (n := n) hp.1).exists
    have hα₀ : p.1 ∈ dyadicCellSet d n α₀ :=
      Classical.choose_spec (exists_unique_dyadicCellSet (n := n) hp.1).exists
    have hsum : ∑ α : Fin d → Fin (2 ^ n),
        (dyadicCellSet d n α ×ˢ (Set.univ : Set ℝ)).indicator
          (fun q ↦ F (dyadicCellMid d n α, q.2)) p =
        (dyadicCellSet d n α₀ ×ˢ (Set.univ : Set ℝ)).indicator
          (fun q ↦ F (dyadicCellMid d n α₀, q.2)) p :=
      Finset.sum_eq_single α₀
        (fun β _ hβα ↦ Set.indicator_of_notMem
          (fun (hm : p ∈ dyadicCellSet d n β ×ˢ (Set.univ : Set ℝ)) ↦
            hβα ((exists_unique_dyadicCellSet (n := n) hp.1).unique hm.1 hα₀)) _)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))
    rw [hsum, Set.indicator_of_mem
      (show p ∈ dyadicCellSet d n α₀ ×ˢ (Set.univ : Set ℝ) from ⟨hα₀, Set.mem_univ _⟩)]
  simp_rw [hev]
  exact ((hcont.continuousWithinAt hp.1).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmid_tend
      (Eventually.of_forall fun n ↦ dyadicCellMid_mem _)))

lemma gradient_eq_sum_partialDeriv {d : ℕ} (φ : Euc d → ℝ) (x : Euc d) :
    ∇ φ x = ∑ i : Fin d, partialDeriv i φ x • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [WithLp.ofLp_sum, Finset.sum_apply, gradient_apply_eq_partialDeriv, EuclideanSpace.single,
    Pi.single_apply]

private lemma aestronglyMeasurable_slice_periodicMollify_pt {d : ℕ} {T δ : ℝ} (hδ : 0 < δ)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T))
    {z : Euc d} (hz : z ∈ unitCube d) :
    AEStronglyMeasurable (fun t ↦ periodicMollify δ hδ (fun y ↦ f (y, t)) z)
      (volume.restrict (Set.Ioo 0 T)) := by
  let s : ℕ → Set (Euc d) := fun k ↦ ball z (1 / ((k : ℝ) + 1)) ∩ unitCube d
  have hs_open : ∀ k : ℕ, IsOpen (s k) := fun k ↦ isOpen_ball.inter (isOpen_unitCube d)
  have hs_pos : ∀ k : ℕ, 0 < (volume (s k)).toReal := fun k ↦ by
    have hm_pos : 0 < volume (s k) :=
      (hs_open k).measure_pos volume ⟨z, mem_ball_self (by positivity), hz⟩
    have hm_lt : volume (s k) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt
        (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    exact ENNReal.toReal_pos hm_pos.ne' hm_lt.ne
  let g : ℕ → Euc d → ℝ := fun k ↦ (s k).indicator (fun _ ↦ (volume (s k)).toReal⁻¹)
  have hg_nn : ∀ k x, 0 ≤ g k x := fun k x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) x
  have hg_int : ∀ k : ℕ, Integrable (g k) (torusMeasure d) := fun k ↦ by
    rw [torusMeasure_eq]
    exact Integrable.indicator
      (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
      (hs_open k).measurableSet
  have hg_one : ∀ k : ℕ, ∫ x in unitCube d, g k x = 1 := fun k ↦ by
    simp only [g]
    have hset : ∫ x in unitCube d, (s k).indicator (fun _ ↦ (volume (s k)).toReal⁻¹) x =
        ∫ x in s k, (volume (s k)).toReal⁻¹ := by
      rw [setIntegral_indicator (hs_open k).measurableSet,
        Set.inter_comm (unitCube d) (s k), Set.inter_eq_self_of_subset_left Set.inter_subset_right]
    rw [hset, setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm,
      inv_mul_cancel₀ (hs_pos k).ne']
  let I : ℕ → ℝ → ℝ := fun k t ↦ ∫ x in unitCube d, periodicMollify δ hδ (g k) x * f (x, t)
  have hI_asm : ∀ k : ℕ, AEStronglyMeasurable (I k) (volume.restrict (Set.Ioo 0 T)) := fun k ↦ by
    have hm_prod : AEStronglyMeasurable
        (fun p : ℝ × Euc d ↦ periodicMollify δ hδ (g k) p.2 * f (p.2, p.1))
        ((volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)) :=
      (((isPeriodicContDiff_periodicMollify hδ
          (hg_int k)).1.continuous.aestronglyMeasurable).comp_snd).mul
        (hf.aestronglyMeasurable.comp_measurePreserving Measure.measurePreserving_swap)
    simpa only [I, torusMeasure_eq] using hm_prod.integral_prod_right'
  have hf1 : MemLp f 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr hf
  refine aestronglyMeasurable_of_tendsto_ae atTop hI_asm ?_
  filter_upwards [MemLp.ae_slice_memLp (by simp) hf1] with t ht
  have ht_int : Integrable (fun y ↦ f (y, t)) (torusMeasure d) := memLp_one_iff_integrable.mp ht
  let M := periodicMollify δ hδ (fun y ↦ f (y, t))
  have hM_cd := (isPeriodicContDiff_periodicMollify hδ ht_int).1
  have hI_eq : ∀ k : ℕ, I k t = ∫ x in unitCube d, g k x * M x := fun k ↦ by
    dsimp [I, M]; exact (integral_mul_periodicMollify_eq hδ ht_int (hg_int k)).symm
  simp_rw [hI_eq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp
    (hM_cd.continuous.continuousAt (x := z)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_lt : (1 : ℝ) / ((k : ℝ) + 1) < η :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)).trans_lt hN
  have hint_gM : Integrable (fun x ↦ g k x * M x) (torusMeasure d) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_periodicContDiff (hg_int k)
      ⟨hM_cd.of_le bot_le, isUnitPeriodic_periodicMollify hδ _⟩
  change dist (∫ x in unitCube d, g k x * M x) (M z) < ε
  rw [← mul_one (M z), ← hg_one k, Real.dist_eq]
  have hid : (∫ x in unitCube d, g k x * M x) - M z * ∫ x in unitCube d, g k x =
      ∫ x in unitCube d, g k x * (M x - M z) := by
    rw [← integral_const_mul, ← integral_sub (by simpa [torusMeasure_eq] using hint_gM)
      (by simpa [torusMeasure_eq] using (hg_int k).const_mul (M z))]
    refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by ring
  rw [hid]
  have hle : |∫ x in unitCube d, g k x * (M x - M z)| ≤ ∫ x in unitCube d, g k x * (ε / 2) := by
    rw [← Real.norm_eq_abs, ← torusMeasure_eq]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ norm_nonneg _) ((hg_int k).mul_const (ε / 2))
      (ae_of_all _ fun x ↦ ?_))
    dsimp only
    by_cases hx : x ∈ s k
    · have hdist : dist x z < η := (mem_ball.mp hx.1).trans hk_lt
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn k x)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hη_bd hdist).le) (hg_nn k x)
    · have hg0 : g k x = 0 := by simp [g, hx]
      simp [hg0]
  rw [integral_mul_const, hg_one k, one_mul] at hle
  linarith

private lemma aestronglyMeasurable_slice_slope_limit {d : ℕ} {T : ℝ}
    {F : ℝ → Euc d → ℝ}
    (hF_asm : ∀ z ∈ unitCube d,
      AEStronglyMeasurable (fun t ↦ F t z) (volume.restrict (Set.Ioo 0 T)))
    (hF_cd : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ContDiff ℝ (1 : WithTop ℕ∞) (F t))
    (j : Fin d) {z : Euc d} (hz : z ∈ unitCube d) :
    AEStronglyMeasurable (fun t ↦ partialDeriv j (F t) z) (volume.restrict (Set.Ioo 0 T)) := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_unitCube d) z hz
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hr₀
  let h : ℕ → ℝ := fun k ↦ 1 / ((k + k₀ : ℝ) + 1)
  have hh_pos : ∀ k : ℕ, 0 < h k := fun k ↦ by positivity
  have hh_lt : ∀ k : ℕ, h k < r₀ := fun k ↦
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : k₀ + 1 ≤ k + k₀ + 1))).trans_lt hk₀
  let e := EuclideanSpace.single j (1 : ℝ)
  have hz_shift : ∀ k : ℕ, z + h k • e ∈ unitCube d := fun k ↦ by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hh_pos k).le]
    calc h k * ‖e‖ ≤ h k * 1 :=
          mul_le_mul_of_nonneg_left (norm_euclideanSingle_le_one j) (hh_pos k).le
      _ < r₀ := by simpa using hh_lt k
  have hQ_asm : ∀ k : ℕ, AEStronglyMeasurable
      (fun t ↦ (h k)⁻¹ * (F t (z + h k • e) - F t z)) (volume.restrict (Set.Ioo 0 T)) :=
    fun k ↦ AEStronglyMeasurable.const_mul ((hF_asm _ (hz_shift k)).sub (hF_asm z hz)) _
  refine aestronglyMeasurable_of_tendsto_ae atTop hQ_asm ?_
  filter_upwards [hF_cd] with t ht
  have hd_F : HasFDerivAt (F t) (fderiv ℝ (F t) z) (z + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using (ht.differentiable one_ne_zero z).hasFDerivAt
  have hd_line : HasDerivAt (fun s : ℝ ↦ z + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hd_comp : HasDerivAt (F t ∘ fun s : ℝ ↦ z + s • e) ((fderiv ℝ (F t) z) e) 0 :=
    hd_F.comp_hasDerivAt 0 hd_line
  have hh_tend : Tendsto h atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun k ↦ (hh_pos k).ne')
    have ht_inv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + ((k₀ : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [h, add_assoc] using ht_inv
  have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hd_comp).comp hh_tend
  rw [partialDeriv_apply]
  simpa only [Function.comp_def, zero_add, zero_smul, add_zero, smul_eq_mul, e] using htend

/-- Joint `AEStronglyMeasurable` property of `periodicMollify` on `cylinderMeasure d T`. -/
theorem aestronglyMeasurable_periodicMollify_cylinder {d : ℕ} {T δ : ℝ} (hδ : 0 < δ)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun p : Euc d × ℝ ↦ periodicMollify δ hδ (fun y ↦ f (y, p.2)) p.1)
      (cylinderMeasure d T) := by
  have hf1 : MemLp f 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr hf
  refine aestronglyMeasurable_cylinder_of_caratheodory
    (fun x hx ↦ aestronglyMeasurable_slice_periodicMollify_pt hδ hf hx) ?_
  filter_upwards [MemLp.ae_slice_memLp (by simp) hf1] with t ht
  exact ((isPeriodicContDiff_periodicMollify hδ
    (memLp_one_iff_integrable.mp ht)).1.continuous).continuousOn

/-- Joint `AEStronglyMeasurable` property of `∇_x (periodicMollify δ (f(·, t)))` on
`cylinderMeasure d T`. -/
theorem aestronglyMeasurable_grad_periodicMollify_cylinder {d : ℕ} {T δ : ℝ} (hδ : 0 < δ)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun p : Euc d × ℝ ↦ ∇ (periodicMollify δ hδ (fun y ↦ f (y, p.2))) p.1)
      (cylinderMeasure d T) := by
  have hf1 : MemLp f 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr hf
  have hslice_int := MemLp.ae_slice_memLp (by simp) hf1
  have hF_cd : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ContDiff ℝ (1 : WithTop ℕ∞) (periodicMollify δ hδ (fun y ↦ f (y, t))) := by
    filter_upwards [hslice_int] with t ht
    exact (isPeriodicContDiff_periodicMollify hδ (memLp_one_iff_integrable.mp ht)).1.of_le
      (WithTop.coe_le_coe.mpr le_top)
  refine aestronglyMeasurable_cylinder_of_caratheodory (fun z hz ↦ ?_) ?_
  · have h_coord : ∀ i : Fin d, AEStronglyMeasurable
        (fun t ↦ partialDeriv i (periodicMollify δ hδ (fun y ↦ f (y, t))) z)
        (volume.restrict (Set.Ioo 0 T)) := fun i ↦
      aestronglyMeasurable_slice_slope_limit
        (fun x hx ↦ aestronglyMeasurable_slice_periodicMollify_pt hδ hf hx) hF_cd i hz
    have hfun : (fun t ↦ ∇ (periodicMollify δ hδ (fun y ↦ f (y, t))) z) =
        fun t ↦ ∑ i : Fin d,
          partialDeriv i (periodicMollify δ hδ (fun y ↦ f (y, t))) z •
            EuclideanSpace.single i (1 : ℝ) :=
      funext fun t ↦ gradient_eq_sum_partialDeriv _ z
    rw [hfun]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (h_coord i).smul_const _
  · filter_upwards [hslice_int] with t ht
    have hcd1 : IsPeriodicContDiff 1 (periodicMollify δ hδ (fun y ↦ f (y, t))) :=
      (isPeriodicContDiff_periodicMollify hδ (memLp_one_iff_integrable.mp ht)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
    exact hcd1.gradient_of_one.1.continuous.continuousOn

/-- Joint `AEStronglyMeasurable` property of `∂_j ∂_i (periodicMollify δ (f(·, t)))` on
`cylinderMeasure d T`. -/
theorem aestronglyMeasurable_hess_periodicMollify_cylinder {d : ℕ} {T δ : ℝ} (hδ : 0 < δ)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    AEStronglyMeasurable
      (fun p : Euc d × ℝ ↦ fun i j : Fin d ↦
        partialDeriv j (partialDeriv i (periodicMollify δ hδ (fun y ↦ f (y, p.2)))) p.1)
      (cylinderMeasure d T) := by
  have hf1 : MemLp f 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr hf
  have hslice_int := MemLp.ae_slice_memLp (by simp) hf1
  have hF_cd : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ContDiff ℝ (1 : WithTop ℕ∞) (periodicMollify δ hδ (fun y ↦ f (y, t))) := by
    filter_upwards [hslice_int] with t ht
    exact (isPeriodicContDiff_periodicMollify hδ (memLp_one_iff_integrable.mp ht)).1.of_le
      (WithTop.coe_le_coe.mpr le_top)
  refine aestronglyMeasurable_cylinder_of_caratheodory (fun z hz ↦ ?_) ?_
  · rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
    intro i
    rw [aemeasurable_pi_iff]
    intro j
    refine AEStronglyMeasurable.aemeasurable ?_
    have hF1_asm : ∀ w ∈ unitCube d, AEStronglyMeasurable
        (fun t ↦ partialDeriv i (periodicMollify δ hδ (fun y ↦ f (y, t))) w)
        (volume.restrict (Set.Ioo 0 T)) := fun w hw ↦
      aestronglyMeasurable_slice_slope_limit
        (fun x hx ↦ aestronglyMeasurable_slice_periodicMollify_pt hδ hf hx) hF_cd i hw
    have hF1_cd : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        ContDiff ℝ (1 : WithTop ℕ∞) (partialDeriv i (periodicMollify δ hδ (fun y ↦ f (y, t)))) := by
      filter_upwards [hslice_int] with t ht
      have htop := (isPeriodicContDiff_periodicMollify hδ (memLp_one_iff_integrable.mp ht)).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      exact (isPeriodicContDiff_partialDeriv (m := 1) htop i).1
    exact aestronglyMeasurable_slice_slope_limit hF1_asm hF1_cd j hz
  · filter_upwards [hslice_int] with t ht
    have htop := (isPeriodicContDiff_periodicMollify hδ (memLp_one_iff_integrable.mp ht)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hp1 : IsPeriodicContDiff 1 (partialDeriv i (periodicMollify δ hδ (fun y ↦ f (y, t)))) :=
      isPeriodicContDiff_partialDeriv (m := 1) htop i
    exact (isPeriodicContDiff_partialDeriv (m := 0) hp1 j).1.continuous.continuousOn

lemma innerSL_euclideanSingle_one_apply {d : ℕ} (i : Fin d) (v : Euc d) :
    innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) v = v i := by
  simp [innerSL_apply_apply, PiLp.inner_apply, EuclideanSpace.single]

/-- Commutation of second spatial derivatives with `periodicMollify` on `W^{2,p}(𝕋^d)`. -/
theorem partialDeriv_partialDeriv_periodicMollify_eq {d : ℕ} {p : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ)
    {u : Euc d → ℝ} (hu : MemPeriodicW2p p u) (x : Euc d) (i j : Fin d) :
    partialDeriv j (partialDeriv i (periodicMollify δ hδ u)) x =
      periodicMollify δ hδ (fun y ↦ periodicWeakHessian u y i j) x := by
  let g := periodicWeakGrad u
  let H := periodicWeakHessian u
  have hg := hu.memPeriodicW1p.hasPeriodicWeakGrad
  have hH := hu.hasPeriodicWeakHessian
  have hgrad_eq : ∇ (periodicMollify δ hδ u) = periodicMollify δ hδ g :=
    gradient_periodicMollify_eq hδ hg
  have hpd1 : partialDeriv i (periodicMollify δ hδ u) = periodicMollify δ hδ (fun y ↦ g y i) := by
    funext z
    rw [← gradient_apply_eq_partialDeriv, hgrad_eq]
    simpa only [innerSL_euclideanSingle_one_apply] using continuousLinearMap_comp_periodicMollify
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) hδ hg.integrable_grad z
  let rowH : Euc d → Euc d := fun y ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm (H y i)
  have hrowH_int : Integrable rowH (torusMeasure d) := by
    let L : (Fin d → Fin d → ℝ) →L[ℝ] Euc d :=
      { toLinearMap :=
          { toFun := fun M ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm (M i)
            map_add' := fun _ _ ↦ by ext k; rfl
            map_smul' := fun _ _ ↦ by ext k; rfl }
        cont := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_apply i) }
    exact L.integrable_comp hH.integrable
  have hgi_wg : HasPeriodicWeakGrad (fun y ↦ g y i) rowH :=
    hasPeriodicWeakGrad_of_forall_partialDeriv
      (integrable_euc_proj hg.integrable_grad i) hrowH_int fun φ hφ k ↦
      hH.integral_mul_partialDeriv hφ i k
  rw [hpd1, ← gradient_apply_eq_partialDeriv, gradient_periodicMollify_eq hδ hgi_wg]
  rw [← innerSL_euclideanSingle_one_apply j (periodicMollify δ hδ rowH x),
    continuousLinearMap_comp_periodicMollify (innerSL ℝ (EuclideanSpace.single j (1 : ℝ)))
      hδ hrowH_int x]
  simp_rw [innerSL_euclideanSingle_one_apply]
  rfl

end CaratheodoryAndSpatialMollification

end Papers.arxiv_2604_00681
