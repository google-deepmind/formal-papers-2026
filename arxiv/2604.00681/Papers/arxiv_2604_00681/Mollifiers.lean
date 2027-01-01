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

public import Papers.arxiv_2604_00681.TorusEmbeddings

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Spatial and Coefficient-Adapted Periodic Mollifiers

This module formalizes the stationary spatial mollifiers and coefficient-adapted
mollification lemma from Section 2.3.1 of *Weak-Strong Uniqueness for Second-Order
Mean-Field Games* (`main_final.tex`, `\label{R8}`, `\label{lem:adapted-mollification}`).

1. **Stationary radial periodic mollifiers** (`periodicMollify`): preserves `ℤ^d`-periodicity,
   produces `C^∞_per` functions, obeys symmetry (`\eqref{eq:propmoll}`), contracts `L^p(𝕋^d)`
   norms (`1 ≤ p ≤ ∞`), converges strongly in `L^p(𝕋^d)` (`1 ≤ p < ∞`) and uniformly on
   continuous periodic functions, commutes with weak gradients and weak Laplacians, and shows
   `C^∞_per` test functions suffice for `HasPeriodicWeakGrad` and `HasPeriodicWeakHessian`.
2. **Coefficient-adapted double mollification** (`Lemma 2.6`, `adaptedEta`, `adaptedV`):
   converges strongly in `L^r` and `W^{1,γ}` with sharp norm bounds and the exact
   variable-diffusion cancellation `\eqref{eq:int=0}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal Gradient Laplacian Pointwise

namespace Papers.arxiv_2604_00681

/-! ### 1. Stationary Radial Periodic Mollifiers -/

section PeriodicSpatialMollifiers

/-- Wrap-translation invariance on the torus: `x ↦ wrapUnit (x + a)` preserves
`torusMeasure d`. -/
theorem measurePreserving_wrapAdd {d : ℕ} (a : Euc d) :
    MeasurePreserving (fun x ↦ wrapUnit (x + a)) (torusMeasure d) (torusMeasure d) := by
  refine ⟨measurable_wrapUnit.comp (measurable_id.add_const a), ?_⟩
  ext s hs
  have hTm : Measurable (fun x ↦ wrapUnit (x + a)) :=
    measurable_wrapUnit.comp (measurable_id.add_const a)
  rw [Measure.map_apply hTm hs]
  let φ : Euc d → ℝ := (s.indicator 1) ∘ wrapUnit
  have hφ_per : IsUnitPeriodic φ := wrapUnit_isUnitPeriodic.comp (s.indicator 1)
  have hint := integral_torusMeasure_add_right hφ_per a
  have hlhs : ∫ x, φ (x + a) ∂torusMeasure d =
      (torusMeasure d).real ((fun x ↦ wrapUnit (x + a)) ⁻¹' s) := by
    have hpre : (fun x ↦ φ (x + a)) = ((fun x ↦ wrapUnit (x + a)) ⁻¹' s).indicator 1 := by
      ext x
      by_cases h : wrapUnit (x + a) ∈ s <;> simp [φ, h]
    rw [hpre, integral_indicator_one (hs.preimage hTm)]
  have hrhs : ∫ x, φ x ∂torusMeasure d = (torusMeasure d).real s := by
    have hmem : ∀ᵐ x ∂torusMeasure d, x ∈ unitCube d :=
      ae_restrict_mem (measurableSet_unitCube d)
    have hae : φ =ᵐ[torusMeasure d] s.indicator 1 := hmem.mono fun x hx ↦ by
      simp only [φ, Function.comp_apply, wrapUnit_eq_self hx]
    rw [integral_congr_ae hae, integral_indicator_one hs]
  have hreal : (torusMeasure d).real ((fun x ↦ wrapUnit (x + a)) ⁻¹' s) =
      (torusMeasure d).real s := hlhs.symm.trans (hint.trans hrhs)
  have hfin1 : torusMeasure d ((fun x ↦ wrapUnit (x + a)) ⁻¹' s) ≠ ∞ :=
    measure_ne_top (torusMeasure d) _
  have hfin2 : torusMeasure d s ≠ ∞ := measure_ne_top (torusMeasure d) _
  rw [Measure.real_def, Measure.real_def] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp hreal

/-- If two functions agree `torusMeasure d`-a.e., their periodic `wrapUnit` lifts agree
`volume`-a.e. on `ℝ^d`. -/
theorem ae_wrapUnit_of_ae_torusMeasure {d : ℕ} {F : Type*} {f g : Euc d → F}
    (h : f =ᵐ[torusMeasure d] g) :
    (f ∘ wrapUnit) =ᵐ[volume] (g ∘ wrapUnit) := by
  let N : Set (Euc d) := {x ∈ unitCube d | f x ≠ g x}
  have hN0 : volume N = 0 := by
    have htr : torusMeasure d {x | f x ≠ g x} = 0 := by
      simpa only [Filter.EventuallyEq, ae_iff] using h
    rw [torusMeasure_eq, Measure.restrict_apply₀' (measurableSet_unitCube d).nullMeasurableSet]
      at htr
    have hNsub : N ⊆ {x | f x ≠ g x} ∩ unitCube d := fun _ hx ↦ ⟨hx.2, hx.1⟩
    exact measure_mono_null hNsub htr
  have hU0 : volume (⋃ k : Fin d → ℤ, intVec k +ᵥ N) = 0 :=
    measure_iUnion_null fun k ↦ by rw [measure_vadd]; exact hN0
  have hcompl : volume (Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d) = 0 := by
    have hsub : Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d ⊆
        {x : Euc d | ∃ i : Fin d, ∃ n : ℤ, x i = n + 1 / 2} := by
      intro x hx
      by_contra hnone
      simp only [Set.mem_ofPred_eq, not_exists] at hnone
      let k : Fin d → ℤ := fun i ↦ ⌊x i + 1 / 2⌋
      apply hx.2
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      refine ⟨x - intVec k, fun i ↦ ?_, by simp⟩
      have hfl : (k i : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
      have hlt : x i + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
      have hne : x i ≠ k i - 1 / 2 := fun heq ↦ hnone i (k i - 1) (by push_cast; linarith)
      simp only [PiLp.sub_apply, intVec_apply, Set.mem_Ioo]
      exact ⟨lt_of_le_of_ne (by linarith) (fun heq ↦ hne (by linarith)), by linarith⟩
    refine measure_mono_null hsub ?_
    rcases Nat.eq_zero_or_pos d with rfl | _hd
    · have hemp : {x : Euc 0 | ∃ i : Fin 0, ∃ n : ℤ, x i = n + 1 / 2} = ∅ := by
        ext x; simp
      rw [hemp, measure_empty]
    · have hhyp : ∀ i : Fin d, ∀ n : ℤ, volume {x : Euc d | x i = (n : ℝ) + 1 / 2} = 0 := by
        intro i n
        let L : Euc d →ₗ[ℝ] ℝ := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).toLinearMap
        have hker : LinearMap.ker L ≠ ⊤ := fun ht ↦ by
          have hm : L (EuclideanSpace.single i (1 : ℝ)) = 0 :=
            LinearMap.mem_ker.mp (ht.symm ▸ Submodule.mem_top)
          simp [L, EuclideanSpace.single] at hm
        have hL0 : volume (LinearMap.ker L : Set (Euc d)) = 0 :=
          Measure.addHaar_submodule volume _ hker
        let v₀ : Euc d := ((n : ℝ) + 1 / 2) • EuclideanSpace.single i (1 : ℝ)
        have hLx : ∀ x : Euc d, L x = x i := fun x ↦ by
          simp [L, PiLp.inner_apply, EuclideanSpace.single]
        have hv₀ : L v₀ = (n : ℝ) + 1 / 2 := by simp [L, v₀, map_smul, EuclideanSpace.single]
        have hset : {x : Euc d | x i = (n : ℝ) + 1 / 2} =
            v₀ +ᵥ (LinearMap.ker L : Set (Euc d)) := by
          ext x
          constructor
          · intro hx
            refine ⟨x - v₀, ?_, by simp⟩
            rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hLx, hx, hv₀, sub_self]
          · rintro ⟨w, hw, rfl⟩
            rw [SetLike.mem_coe, LinearMap.mem_ker] at hw
            change (v₀ + w) i = _
            rw [← hLx (v₀ + w), map_add, hv₀, hw, add_zero]
        rw [hset, measure_vadd]
        exact hL0
      have hsub2 : {x : Euc d | ∃ i : Fin d, ∃ n : ℤ, x i = n + 1 / 2} =
          ⋃ i : Fin d, ⋃ n : ℤ, {x : Euc d | x i = (n : ℝ) + 1 / 2} := by
        ext x; simp
      rw [hsub2]
      exact measure_iUnion_null fun i ↦ measure_iUnion_null fun n ↦ hhyp i n
  have hbad : volume ((Set.univ \ ⋃ k : Fin d → ℤ, intVec k +ᵥ unitCube d) ∪
      ⋃ k : Fin d → ℤ, intVec k +ᵥ N) = 0 :=
    measure_union_null hcompl hU0
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hbad
  by_contra hnot
  have h1 : ∃ k : Fin d → ℤ, x ∈ intVec k +ᵥ unitCube d :=
    by_contradiction fun hno ↦
      hnot (Or.inl ⟨Set.mem_univ x, by simpa only [Set.mem_iUnion] using hno⟩)
  have h2 : ∀ k : Fin d → ℤ, x ∉ intVec k +ᵥ N :=
    fun k hk ↦ hnot (Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩))
  rcases h1 with ⟨k, y, hy, rfl⟩
  have hwy : wrapUnit (intVec k + y) = y := by
    have heq : intVec k + y = y + intVec k := add_comm _ _
    rw [heq, wrapUnit_isUnitPeriodic y k, wrapUnit_eq_self hy]
  simp only [Set.mem_ofPred_eq, vadd_eq_add, Function.comp_apply, hwy] at hx
  exact h2 k ⟨y, ⟨hy, hx⟩, rfl⟩

/-- A property holding a.e. for `torusMeasure d` holds at `wrapUnit x` for Lebesgue-a.e. `x`. -/
theorem ae_wrapUnit_of_ae {d : ℕ} {P : Euc d → Prop}
    (h : ∀ᵐ x ∂torusMeasure d, P x) :
    ∀ᵐ x : Euc d ∂volume, P (wrapUnit x) := by
  classical
  have hfn : (fun x : Euc d ↦ if P x then (0 : ℝ) else 1) =ᵐ[torusMeasure d] fun _ ↦ 0 :=
    h.mono fun x hx ↦ by simp [hx]
  refine (ae_wrapUnit_of_ae_torusMeasure hfn).mono fun x hx ↦ ?_
  by_contra hnot; simp [hnot] at hx

/-- Any `IsUnitPeriodic` function agrees with its periodic `wrapUnit` composition everywhere. -/
theorem IsUnitPeriodic.comp_wrapUnit {d : ℕ} {F : Type*} {f : Euc d → F}
    (hf : IsUnitPeriodic f) : f ∘ wrapUnit = f := by
  funext x
  let k : Fin d → ℤ := fun i ↦ ⌊x i + 1 / 2⌋
  have hwrap : wrapUnit x + intVec k = x := by
    ext i
    simp only [PiLp.add_apply, wrapUnit_apply, intVec_apply, wrapCoord, k]
    ring
  calc f (wrapUnit x) = f (wrapUnit x + intVec k) := (hf (wrapUnit x) k).symm
    _ = f x := by rw [hwrap]

/-- Two continuous `IsUnitPeriodic` functions that agree `torusMeasure d`-a.e. agree everywhere. -/
theorem eq_of_isUnitPeriodic_of_continuous_of_ae_eq {d : ℕ} {F : Type*}
    [TopologicalSpace F] [T2Space F] {f g : Euc d → F}
    (hf : Continuous f) (hg : Continuous g) (hfp : IsUnitPeriodic f) (hgp : IsUnitPeriodic g)
    (hae : f =ᵐ[torusMeasure d] g) : f = g := by
  let U : Set (Euc d) := {x ∈ unitCube d | f x ≠ g x}
  have hU_open : IsOpen U := (isOpen_unitCube d).inter (isOpen_ne_fun hf hg)
  have hU_zero : volume U = 0 := by
    have htr : torusMeasure d {x | f x ≠ g x} = 0 := by
      simpa only [Filter.EventuallyEq, ae_iff] using hae
    rw [torusMeasure_eq, Measure.restrict_apply₀' (measurableSet_unitCube d).nullMeasurableSet]
      at htr
    have hUsub : U ⊆ {x | f x ≠ g x} ∩ unitCube d := fun _ hx ↦ ⟨hx.2, hx.1⟩
    exact measure_mono_null hUsub htr
  have hU_empty : U = ∅ := by
    by_contra hne
    exact (hU_open.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hne)).ne' hU_zero
  have hcube : ∀ x ∈ unitCube d, f x = g x := fun x hx ↦ by
    by_contra hne
    have hmem : x ∈ U := ⟨hx, hne⟩
    rw [hU_empty] at hmem
    exact hmem
  have hcl : ∀ x ∈ closure (unitCube d), f x = g x := fun x hx ↦
    (isClosed_eq hf hg).closure_subset_iff.mpr hcube hx
  funext x
  have hwx : wrapUnit x ∈ closure (unitCube d) := by
    rw [closure_unitCube d]
    intro i
    rw [wrapUnit_apply, Set.mem_Icc]
    have hfl : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
    have hlt : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    simp only [wrapCoord]
    exact ⟨by linarith, by linarith⟩
  calc f x = f (wrapUnit x) := (congrFun hfp.comp_wrapUnit x).symm
    _ = g (wrapUnit x) := hcl _ hwx
    _ = g x := congrFun hgp.comp_wrapUnit x

/-- Continuous `IsUnitPeriodic` functions are uniformly continuous on `Euc d`. -/
theorem uniformContinuous_of_isUnitPeriodic_of_continuous {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] {f : Euc d → F} (hfc : Continuous f) (hfp : IsUnitPeriodic f) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  let K : Set (Euc d) := {x : Euc d | ∀ i : Fin d, |x i| ≤ 2}
  have hKc : IsCompact K := by
    have hclosed : IsClosed K := by
      have hset : K = ⋂ i : Fin d, (fun x : Euc d ↦ x i) ⁻¹' Set.Icc (-2) 2 := by
        ext x; simp [K, abs_le]
      rw [hset]
      exact isClosed_iInter fun i ↦
        isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous
    have hbdd : Bornology.IsBounded K := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨2 * Real.sqrt d, fun x hx ↦ ?_⟩
      calc ‖x‖ ≤ Real.sqrt (∑ _i : Fin d, (2 : ℝ) ^ 2) := by
            rw [EuclideanSpace.norm_eq]
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
        _ = 2 * Real.sqrt d := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [Real.sqrt_mul (by positivity), show (2 : ℝ) ^ 2 = 2 * 2 by ring,
              Real.sqrt_mul_self (by norm_num), mul_comm]
    exact isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hfc.continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun {x y} hxy ↦ ?_⟩
  let k : Fin d → ℤ := fun i ↦ ⌊x i + 1 / 2⌋
  let x' := wrapUnit x
  let y' := y - intVec k
  have hx'K : x' ∈ K := fun i ↦ by
    have hfl : (k i : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
    have hlt : x i + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [wrapUnit_apply, wrapCoord]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hxy_d : dist x' y' < min δ₀ 1 := by
    have hsub : x' = x - intVec k := by
      ext i
      simp only [x', wrapUnit_apply, wrapCoord, intVec_apply, PiLp.sub_apply, k]
      ring
    rw [hsub, dist_eq_norm]
    simpa [y', sub_sub_sub_cancel_right, dist_eq_norm] using hxy
  have hy'K : y' ∈ K := fun i ↦ by
    have hi1 : |(x' - y') i| < 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ i).trans_lt
        (by simpa [dist_eq_norm] using hxy_d.trans_le (min_le_right _ _))
    have hfl : (k i : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
    have hlt : x i + 1 / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
    have hx'b : |x' i| ≤ 1 / 2 := by
      rw [wrapUnit_apply, wrapCoord]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [PiLp.sub_apply, abs_lt] at hi1
    rw [abs_le] at hx'b ⊢
    exact ⟨by linarith [hi1.1, hi1.2, hx'b.1, hx'b.2],
      by linarith [hi1.1, hi1.2, hx'b.1, hx'b.2]⟩
  have hwrap : wrapUnit x + intVec k = x := by
    ext i
    simp only [PiLp.add_apply, wrapUnit_apply, wrapCoord, intVec_apply, k]
    ring
  have hf_eq : dist (f x) (f y) = dist (f x') (f y') := by
    have h1 : f x = f x' := by rw [← hwrap, hfp x' k]
    have h2 : f y = f y' := by
      have hy : y' + intVec k = y := sub_add_cancel _ _
      rw [← hy, hfp y' k]
    rw [h1, h2]
  rw [hf_eq]
  exact huc x' hx'K y' hy'K (hxy_d.trans_le (min_le_left _ _))

private def spatialBump (d : ℕ) (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : Euc d) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩

/-- Normalized radial spatial mollification kernel `θ_δ` supported in `B(0, δ) ⊂ ℝ^d`. -/
def spatialMollKernel (d : ℕ) (δ : ℝ) (hδ : 0 < δ) : Euc d → ℝ :=
  (spatialBump d δ hδ).normed volume

/-- Periodic radial mollification `θ_δ * f_#` on `ℝ^d` (`Section 2.3.1` / `R8`), convolving
the normalized radial bump `(spatialBump d δ hδ).normed volume` with `f ∘ wrapUnit`. -/
def periodicMollify {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (δ : ℝ) (hδ : 0 < δ) (f : Euc d → F) : Euc d → F :=
  (spatialBump d δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ wrapUnit)

theorem periodicMollify_eq_convolution {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (δ : ℝ) (hδ : 0 < δ) (f : Euc d → F) :
    periodicMollify δ hδ f =
      spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ wrapUnit) := by
  rfl

theorem contDiff_spatialMollKernel {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (spatialMollKernel d δ hδ) :=
  (spatialBump d δ hδ).contDiff_normed (n := ⊤)

theorem hasCompactSupport_spatialMollKernel {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (spatialMollKernel d δ hδ) :=
  (spatialBump d δ hδ).hasCompactSupport_normed (μ := volume)

theorem spatialMollKernel_nonneg {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Euc d) :
    0 ≤ spatialMollKernel d δ hδ x :=
  (spatialBump d δ hδ).nonneg_normed x

theorem integral_spatialMollKernel {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, spatialMollKernel d δ hδ x ∂volume = 1 :=
  (spatialBump d δ hδ).integral_normed

theorem integrable_spatialMollKernel {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (spatialMollKernel d δ hδ) volume :=
  (spatialBump d δ hδ).integrable_normed

theorem isUnitPeriodic_periodicMollify {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {δ : ℝ} (hδ : 0 < δ) (f : Euc d → F) :
    IsUnitPeriodic (periodicMollify δ hδ f) := fun x k ↦ by
  simp only [periodicMollify, convolution_def, ContinuousLinearMap.lsmul_apply]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  congr 1
  have hsub : x + intVec k - t = (x - t) + intVec k := by abel
  rw [Function.comp_apply, Function.comp_apply, hsub, wrapUnit_isUnitPeriodic]

theorem isPeriodicContDiff_periodicMollify {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {δ : ℝ} (hδ : 0 < δ) {f : Euc d → F}
    (hf : Integrable f (torusMeasure d)) :
    IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (periodicMollify δ hδ f) := by
  refine ⟨?_, isUnitPeriodic_periodicMollify hδ f⟩
  exact ((spatialBump d δ hδ).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((spatialBump d δ hδ).contDiff_normed (n := ⊤))
    (locallyIntegrable_wrapUnit hf)

theorem continuousLinearMap_comp_periodicMollify {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {δ : ℝ} (hδ : 0 < δ) {f : Euc d → E}
    (hf : Integrable f (torusMeasure d)) (x : Euc d) :
    L (periodicMollify δ hδ f x) = periodicMollify δ hδ (fun y ↦ L (f y)) x := by
  have hex := ((spatialBump d δ hδ).hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (spatialBump d δ hδ).continuous_normed
    (locallyIntegrable_wrapUnit hf) x
  simpa only [periodicMollify, Function.comp_def] using
    (L.convolution_lsmul_comp_comm hex).symm

private lemma exists_bound_spatialBump (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Euc d, ‖(spatialBump d δ hδ).normed volume y‖ ≤ C := by
  let b := spatialBump d δ hδ
  have hpos : 0 < ∫ t, b t ∂volume := b.integral_pos
  refine ⟨(∫ t, b t ∂volume)⁻¹, inv_nonneg.mpr hpos.le, fun y ↦ ?_⟩
  rw [Real.norm_of_nonneg (b.nonneg_normed y), ContDiffBump.normed_def, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) b.le_one

private lemma lintegral_normed_spatialBump (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ y : Euc d, ‖(spatialBump d δ hδ).normed volume y‖ₑ ∂volume = 1 := by
  let b := spatialBump d δ hδ
  have hi : Integrable (b.normed volume) volume := b.integrable_normed
  have hnorm : (fun y ↦ ‖b.normed volume y‖) = b.normed volume :=
    funext fun y ↦ Real.norm_of_nonneg (b.nonneg_normed y)
  have heq : ∫⁻ y, ‖b.normed volume y‖ₑ ∂volume =
      ENNReal.ofReal (∫ y, ‖b.normed volume y‖ ∂volume) :=
    (ofReal_integral_norm_eq_lintegral_eNorm hi).symm
  rw [heq, hnorm, b.integral_normed, ENNReal.ofReal_one]

/-- Joint product integrability helper for `g₀(wrap x) * K(y) * h₀(wrap(x - y))`. -/
private lemma integrable_kernel_prod_wrapUnit {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g₀ h₀ : Euc d → ℝ} (hg₀ : Measurable g₀) (hh₀ : Measurable h₀)
    (hg : Integrable g₀ (torusMeasure d)) (hh : Integrable h₀ (torusMeasure d)) :
    Integrable (fun p : Euc d × Euc d ↦
      (spatialBump d δ hδ).normed volume p.2 * (g₀ ∘ wrapUnit) p.1 *
        (h₀ ∘ wrapUnit) (p.1 - p.2)) ((torusMeasure d).prod volume) := by
  let b := spatialBump d δ hδ
  let K := b.normed volume
  obtain ⟨CK, hCK0, hCK⟩ := exists_bound_spatialBump d hδ
  obtain ⟨M, hM⟩ := exists_nat_ge (δ + 1)
  let Φ : Euc d × Euc d → ℝ := fun p ↦ K p.2 * (g₀ ∘ wrapUnit) p.1 * (h₀ ∘ wrapUnit) (p.1 - p.2)
  have hΦ_meas : AEStronglyMeasurable Φ ((torusMeasure d).prod volume) :=
    (((b.continuous_normed.measurable.comp measurable_snd).mul
      ((hg₀.comp measurable_wrapUnit).comp measurable_fst)).mul
      ((hh₀.comp measurable_wrapUnit).comp
        (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  let C_h : ℝ := ((cubeBoxFinset d (M + 1)).card : ℝ) * ∫ z, ‖h₀ z‖ ∂torusMeasure d
  have hmem_Q : ∀ᵐ x ∂torusMeasure d, x ∈ unitCube d :=
    ae_restrict_mem (measurableSet_unitCube d)
  have hrow_norm : ∀ x ∈ unitCube d,
      eLpNorm (h₀ ∘ wrapUnit) 1 (volume.restrict (closedBall x δ)) ≤
        ((cubeBoxFinset d (M + 1)).card : ℝ≥0∞) * eLpNorm h₀ 1 (torusMeasure d) := by
    intro x hx
    refine eLpNorm_wrapUnit_le_card_mul le_rfl hh.aestronglyMeasurable
      isClosed_closedBall.measurableSet fun z hz i ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzi : |(z - x) i| ≤ δ := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ i).trans hz
    have hxi := hx i
    rw [Set.mem_Ioo] at hxi
    rw [PiLp.sub_apply, abs_le] at hzi
    exact abs_le.mpr ⟨by linarith [hxi.1, hzi.1], by linarith [hxi.2, hzi.2]⟩
  have hrow_int : ∀ x ∈ unitCube d,
      Integrable (fun y ↦ (closedBall (0 : Euc d) δ).indicator
        (fun y ↦ ‖(h₀ ∘ wrapUnit) (x - y)‖) y) volume := by
    intro x hx
    have hh_mem : MemLp h₀ 1 (torusMeasure d) := memLp_one_iff_integrable.mpr hh
    have hwrap_int : Integrable (fun z ↦ ‖(h₀ ∘ wrapUnit) z‖)
        (volume.restrict (closedBall x δ)) := by
      have hm_wrap : AEStronglyMeasurable (h₀ ∘ wrapUnit)
          (volume.restrict (closedBall x δ)) :=
        (locallyIntegrable_wrapUnit hh).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self
      have hl1 : eLpNorm (fun z ↦ ‖(h₀ ∘ wrapUnit) z‖) 1
          (volume.restrict (closedBall x δ)) < ∞ := by
        rw [eLpNorm_norm _ hm_wrap]
        exact (hrow_norm x hx).trans_lt
          (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hh_mem.eLpNorm_lt_top)
      exact memLp_one_iff_integrable.mp (memLp_iff.mpr hl1)
    have hind : Integrable ((closedBall x δ).indicator (fun z ↦ ‖(h₀ ∘ wrapUnit) z‖)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr hwrap_int
    have hcomp : Integrable (fun y ↦
        (closedBall x δ).indicator (fun z ↦ ‖(h₀ ∘ wrapUnit) z‖) (x - y)) volume :=
      (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
        (measurableEmbedding_subLeft x) |>.mpr hind
    refine hcomp.congr (ae_of_all _ fun y ↦ ?_)
    by_cases hdy : y ∈ closedBall (0 : Euc d) δ
    · have hdx : x - y ∈ closedBall x δ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_neg] using hdy
      simp [Set.indicator_of_mem hdy, Set.indicator_of_mem hdx]
    · have hdx : x - y ∉ closedBall x δ := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_neg] using hdy
      simp [Set.indicator_of_notMem hdy, Set.indicator_of_notMem hdx]
  rw [integrable_prod_iff hΦ_meas]
  constructor
  · refine hmem_Q.mono fun x hx ↦ ?_
    have hmeas_y : AEStronglyMeasurable (fun y ↦ Φ (x, y)) volume :=
      (((b.continuous_normed.measurable.mul_const ((g₀ ∘ wrapUnit) x)).mul
        ((hh₀.comp measurable_wrapUnit).comp
          (measurable_const.sub measurable_id)))).aestronglyMeasurable
    refine Integrable.mono' ((hrow_int x hx).const_mul (CK * ‖g₀ x‖)) hmeas_y ?_
    filter_upwards with y
    by_cases hy : y ∈ closedBall (0 : Euc d) δ
    · simp only [Φ, Set.indicator_of_mem hy, norm_mul]
      calc ‖K y‖ * ‖(g₀ ∘ wrapUnit) x‖ * ‖(h₀ ∘ wrapUnit) (x - y)‖
          ≤ CK * ‖g₀ x‖ * ‖(h₀ ∘ wrapUnit) (x - y)‖ := by
            gcongr
            · exact hCK y
            · rw [Function.comp_apply, wrapUnit_eq_self hx]
        _ = CK * ‖g₀ x‖ * ‖(h₀ ∘ wrapUnit) (x - y)‖ := rfl
    · have hKy0 : K y = 0 := by
        rw [← Function.notMem_support]
        exact fun hm ↦ hy ((b.tsupport_normed_eq (μ := volume)) ▸ subset_tsupport K hm)
      simp [Φ, K, hKy0, Set.indicator_of_notMem hy]
  · have hdom : Integrable (fun x ↦ CK * ‖g₀ x‖ * C_h) (torusMeasure d) :=
      (hg.norm.const_mul CK).mul_const C_h
    refine Integrable.mono' hdom hΦ_meas.norm.integral_prod_right' ?_
    filter_upwards [hmem_Q] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hset : ∫ y in closedBall x δ, ‖(h₀ ∘ wrapUnit) y‖ ∂volume =
        ∫ y, (closedBall (0 : Euc d) δ).indicator
          (fun y ↦ ‖(h₀ ∘ wrapUnit) (x - y)‖) y ∂volume := by
      have hcongr_y : (fun y ↦ (closedBall (0 : Euc d) δ).indicator
          (fun y ↦ ‖(h₀ ∘ wrapUnit) (x - y)‖) y) =
          fun y ↦ (closedBall x δ).indicator (fun z ↦ ‖(h₀ ∘ wrapUnit) z‖) (x - y) := by
        ext y
        by_cases hdy : y ∈ closedBall (0 : Euc d) δ
        · have hdx : x - y ∈ closedBall x δ := by
            simpa [Metric.mem_closedBall, dist_eq_norm, norm_neg] using hdy
          simp [Set.indicator_of_mem hdy, Set.indicator_of_mem hdx]
        · have hdx : x - y ∉ closedBall x δ := by
            simpa [Metric.mem_closedBall, dist_eq_norm, norm_neg] using hdy
          simp [Set.indicator_of_notMem hdy, Set.indicator_of_notMem hdx]
      rw [hcongr_y, integral_sub_left_eq_self
        (fun z ↦ (closedBall x δ).indicator (fun w ↦ ‖(h₀ ∘ wrapUnit) w‖) z) volume x]
      exact (integral_indicator measurableSet_closedBall).symm
    have hint_le : ∫ y, ‖Φ (x, y)‖ ∂volume ≤
        CK * ‖g₀ x‖ * ∫ y in closedBall x δ, ‖(h₀ ∘ wrapUnit) y‖ ∂volume := by
      rw [hset, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        ((hrow_int x hx).const_mul _) (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ closedBall (0 : Euc d) δ
      · simp only [Φ, Set.indicator_of_mem hy, norm_mul]
        gcongr
        · exact hCK y
        · rw [Function.comp_apply, wrapUnit_eq_self hx]
      · have hKy0 : K y = 0 := by
          rw [← Function.notMem_support]
          exact fun hm ↦ hy ((b.tsupport_normed_eq (μ := volume)) ▸ subset_tsupport K hm)
        simp [Φ, K, hKy0, Set.indicator_of_notMem hy]
    have hch_le : ∫ y in closedBall x δ, ‖(h₀ ∘ wrapUnit) y‖ ∂volume ≤ C_h := by
      have hm_z : AEStronglyMeasurable (fun z ↦ (h₀ ∘ wrapUnit) z)
          (volume.restrict (closedBall x δ)) :=
        (locallyIntegrable_wrapUnit hh).aestronglyMeasurable.mono_measure Measure.restrict_le_self
      have hl1 : eLpNorm (h₀ ∘ wrapUnit) 1 (volume.restrict (closedBall x δ)) =
          ENNReal.ofReal (∫ y in closedBall x δ, ‖(h₀ ∘ wrapUnit) y‖ ∂volume) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hm_z, ofReal_integral_norm_eq_lintegral_eNorm]
        exact (locallyIntegrable_wrapUnit hh).integrableOn_isCompact (isCompact_closedBall x δ)
      have hrh : eLpNorm h₀ 1 (torusMeasure d) = ENNReal.ofReal (∫ z, ‖h₀ z‖ ∂torusMeasure d) := by
        rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
          ofReal_integral_norm_eq_lintegral_eNorm hh]
      have hwrap_norm := hrow_norm x hx
      rw [hl1, hrh, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        at hwrap_norm
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _)
        (integral_nonneg fun _ ↦ norm_nonneg _))).mp hwrap_norm
    calc ∫ y, ‖Φ (x, y)‖ ∂volume
        ≤ CK * ‖g₀ x‖ * ∫ y in closedBall x δ, ‖(h₀ ∘ wrapUnit) y‖ ∂volume := hint_le
      _ ≤ CK * ‖g₀ x‖ * C_h := mul_le_mul_of_nonneg_left hch_le (mul_nonneg hCK0 (norm_nonneg _))

/-- **Symmetry of stationary periodic mollification** (`\eqref{eq:propmoll}`). -/
theorem integral_mul_periodicMollify_eq {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {f g : Euc d → ℝ}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d)) :
    ∫ x in unitCube d, g x * periodicMollify δ hδ f x =
      ∫ x in unitCube d, periodicMollify δ hδ g x * f x := by
  let b := spatialBump d δ hδ
  let K := b.normed volume
  let f₀ := hf.aestronglyMeasurable.mk f
  let g₀ := hg.aestronglyMeasurable.mk g
  have hf₀_meas : Measurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_meas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_int : Integrable f₀ (torusMeasure d) := hf.congr hf.aestronglyMeasurable.ae_eq_mk
  have hg₀_int : Integrable g₀ (torusMeasure d) := hg.congr hg.aestronglyMeasurable.ae_eq_mk
  have hf_ae : (f ∘ wrapUnit) =ᵐ[volume] (f₀ ∘ wrapUnit) :=
    ae_wrapUnit_of_ae_torusMeasure hf.aestronglyMeasurable.ae_eq_mk
  have hg_ae : (g ∘ wrapUnit) =ᵐ[volume] (g₀ ∘ wrapUnit) :=
    ae_wrapUnit_of_ae_torusMeasure hg.aestronglyMeasurable.ae_eq_mk
  let Φ : Euc d × Euc d → ℝ := fun p ↦ K p.2 * (g₀ ∘ wrapUnit) p.1 * (f₀ ∘ wrapUnit) (p.1 - p.2)
  let Ψ : Euc d × Euc d → ℝ := fun p ↦ K p.2 * (g₀ ∘ wrapUnit) (p.1 - p.2) * (f₀ ∘ wrapUnit) p.1
  have hΦ_int : Integrable Φ ((torusMeasure d).prod volume) :=
    integrable_kernel_prod_wrapUnit hδ hg₀_meas hf₀_meas hg₀_int hf₀_int
  have hΨ_int : Integrable Ψ ((torusMeasure d).prod volume) := by
    refine (integrable_kernel_prod_wrapUnit hδ hf₀_meas hg₀_meas hf₀_int hg₀_int).congr
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Ψ]; ring
  have hLHS : ∫ x in unitCube d, g x * periodicMollify δ hδ f x =
      ∫ p : Euc d × Euc d, Φ p ∂((torusMeasure d).prod volume) := by
    rw [integral_prod _ hΦ_int, ← torusMeasure_eq]
    refine integral_congr_ae ?_
    filter_upwards [hg.aestronglyMeasurable.ae_eq_mk,
      ae_restrict_mem (measurableSet_unitCube d)] with x hgx hx
    have hcon : (fun y ↦ K y * ((f ∘ wrapUnit) (x - y))) =ᵐ[volume]
        fun y ↦ K y * ((f₀ ∘ wrapUnit) (x - y)) :=
      ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hf_ae).mono
        fun y hy ↦ by dsimp only; rw [hy]
    have hpm : periodicMollify δ hδ f x = ∫ y, K y * (f₀ ∘ wrapUnit) (x - y) ∂volume := by
      simp only [periodicMollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact integral_congr_ae hcon
    rw [hpm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Φ, Function.comp_apply, wrapUnit_eq_self hx, hgx]; ring
  have hswap : ∫ p : Euc d × Euc d, Φ p ∂((torusMeasure d).prod volume) =
      ∫ y, K y *
        ∫ x in unitCube d, (g₀ ∘ wrapUnit) x * (f₀ ∘ wrapUnit) (x - y) ∂volume ∂volume := by
    rw [integral_prod_symm _ hΦ_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Φ]
    rw [← torusMeasure_eq, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hshift : ∀ y : Euc d,
      ∫ x in unitCube d, (g₀ ∘ wrapUnit) x * (f₀ ∘ wrapUnit) (x - y) =
        ∫ x in unitCube d, (g₀ ∘ wrapUnit) (x + y) * (f₀ ∘ wrapUnit) x := fun y ↦ by
    let ψ : Euc d → ℝ := fun x ↦ (g₀ ∘ wrapUnit) x * (f₀ ∘ wrapUnit) (x - y)
    have hψ_per : IsUnitPeriodic ψ := fun x k ↦ by
      have h1 : wrapUnit (x + intVec k) = wrapUnit x := wrapUnit_isUnitPeriodic x k
      have h2 : wrapUnit (x + intVec k - y) = wrapUnit (x - y) := by
        rw [show x + intVec k - y = (x - y) + intVec k by abel]
        exact wrapUnit_isUnitPeriodic (x - y) k
      simp only [ψ, Function.comp_apply, h1, h2]
    simpa [ψ, add_sub_cancel_right] using (setIntegral_unitCube_add_right hψ_per y).symm
  have hneg : ∫ y, K y * ∫ x in unitCube d, (g₀ ∘ wrapUnit) x * (f₀ ∘ wrapUnit) (x - y) =
      ∫ y, K y * ∫ x in unitCube d, (g₀ ∘ wrapUnit) (x - y) * (f₀ ∘ wrapUnit) x := by
    simp_rw [hshift]
    rw [← integral_neg_eq_self _ volume]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hKy : K (-y) = K y := b.normed_neg y
    simp [K, hKy, sub_eq_add_neg]
  have hRHS : ∫ y, K y * ∫ x in unitCube d, (g₀ ∘ wrapUnit) (x - y) * (f₀ ∘ wrapUnit) x =
      ∫ x in unitCube d, periodicMollify δ hδ g x * f x := by
    have hsw2 : ∫ y, K y * ∫ x in unitCube d, (g₀ ∘ wrapUnit) (x - y) * (f₀ ∘ wrapUnit) x =
        ∫ p : Euc d × Euc d, Ψ p ∂((torusMeasure d).prod volume) := by
      rw [integral_prod_symm _ hΨ_int]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [Ψ]
      rw [← torusMeasure_eq, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hsw2, integral_prod _ hΨ_int, ← torusMeasure_eq]
    refine integral_congr_ae ?_
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk,
      ae_restrict_mem (measurableSet_unitCube d)] with x hfx hx
    have hcon : (fun y ↦ K y * ((g ∘ wrapUnit) (x - y))) =ᵐ[volume]
        fun y ↦ K y * ((g₀ ∘ wrapUnit) (x - y)) :=
      ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hg_ae).mono
        fun y hy ↦ by dsimp only; rw [hy]
    have hpm : periodicMollify δ hδ g x = ∫ y, K y * (g₀ ∘ wrapUnit) (x - y) ∂volume := by
      simp only [periodicMollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact integral_congr_ae hcon
    rw [hpm, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Ψ, f₀, Function.comp_apply, wrapUnit_eq_self hx, hfx]
  exact hLHS.trans (hswap.trans (hneg.trans hRHS))

/-- **Young's `L^p` contraction on the torus**: `‖periodicMollify δ f‖_{L^p} ≤ ‖f‖_{L^p}` for
every `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_periodicMollify_le {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {f : Euc d → F}
    (hf : MemLp f p (torusMeasure d)) :
    eLpNorm (periodicMollify δ hδ f) p (torusMeasure d) ≤ eLpNorm f p (torusMeasure d) := by
  let b := spatialBump d δ hδ
  let K := b.normed volume
  have hf_int : Integrable f (torusMeasure d) :=
    memLp_one_iff_integrable.mp (hf.mono_exponent hp)
  have hf_loc : LocallyIntegrable (f ∘ wrapUnit) volume := locallyIntegrable_wrapUnit hf_int
  have hK_sm := (b.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (b.contDiff_normed (n := ⊤)) hf_loc
  have hpm_meas : AEStronglyMeasurable (periodicMollify δ hδ f) (torusMeasure d) :=
    hK_sm.continuous.aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hpm_meas, eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
    have hpt : ‖periodicMollify δ hδ f x‖ₑ ≤
        ∫⁻ y, ‖K y‖ₑ * ‖(f ∘ wrapUnit) (x - y)‖ₑ ∂volume := by
      simp only [periodicMollify, convolution_def]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
      simp only [ContinuousLinearMap.lsmul_apply]
      rw [← ofReal_norm, norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    have hfx : ∀ᵐ y ∂volume, ‖(f ∘ wrapUnit) (x - y)‖ₑ ≤ eLpNormEssSup f (torusMeasure d) := by
      have hae_ess : ∀ᵐ z ∂torusMeasure d, ‖f z‖ₑ ≤ eLpNormEssSup f (torusMeasure d) :=
        ae_le_eLpNormEssSup
      have hae_eq : (fun z ↦ ‖f z‖ₑ ≤ eLpNormEssSup f (torusMeasure d)) =ᵐ[torusMeasure d]
          fun _ ↦ True := hae_ess.mono fun _ hz ↦ eq_true hz
      exact ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
        (ae_wrapUnit_of_ae_torusMeasure hae_eq)).mono fun _ hy ↦ of_eq_true hy
    calc ‖periodicMollify δ hδ f x‖ₑ
        ≤ ∫⁻ y, ‖K y‖ₑ * ‖(f ∘ wrapUnit) (x - y)‖ₑ ∂volume := hpt
      _ ≤ ∫⁻ y, ‖K y‖ₑ * eLpNormEssSup f (torusMeasure d) ∂volume :=
          lintegral_mono_ae (hfx.mono fun y hy ↦ by gcongr)
      _ = (∫⁻ y, ‖K y‖ₑ ∂volume) * eLpNormEssSup f (torusMeasure d) :=
          lintegral_mul_const'' _ b.continuous_normed.measurable.eNorm.aemeasurable
      _ = eLpNormEssSup f (torusMeasure d) := by
          rw [lintegral_normed_spatialBump d hδ, one_mul]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
    have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
    set r := p.toReal
    let f₀ := hf.aestronglyMeasurable.mk f
    have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hf_ae : (f ∘ wrapUnit) =ᵐ[volume] (f₀ ∘ wrapUnit) :=
      ae_wrapUnit_of_ae_torusMeasure hf.aestronglyMeasurable.ae_eq_mk
    let F : Euc d → Euc d → ℝ≥0∞ := fun x y ↦
      (unitCube d).indicator (fun _ ↦ ‖K y‖ₑ * ‖(f₀ ∘ wrapUnit) (x - y)‖ₑ) x
    have hF_meas : AEMeasurable (Function.uncurry F) ((torusMeasure d).prod volume) := by
      classical
      have hind : Measurable fun p : Euc d × Euc d ↦
          if p.1 ∈ unitCube d then (1 : ℝ≥0∞) else 0 :=
        Measurable.ite ((measurableSet_unitCube d).preimage measurable_fst)
          measurable_const measurable_const
      have hK_m : Measurable fun p : Euc d × Euc d ↦ ‖K p.2‖ₑ :=
        b.continuous_normed.measurable.eNorm.comp measurable_snd
      have hf_m : Measurable fun p : Euc d × Euc d ↦ ‖(f₀ ∘ wrapUnit) (p.1 - p.2)‖ₑ :=
        ((hf₀_sm.comp_measurable measurable_wrapUnit).comp_measurable
          (measurable_fst.sub measurable_snd)).eNorm
      have heq : Function.uncurry F = fun p : Euc d × Euc d ↦
          (if p.1 ∈ unitCube d then (1 : ℝ≥0∞) else 0) *
            (‖K p.2‖ₑ * ‖(f₀ ∘ wrapUnit) (p.1 - p.2)‖ₑ) := by
        ext ⟨x, y⟩; simp [F, Set.indicator_apply]
      rw [heq]
      exact (hind.mul (hK_m.mul hf_m)).aemeasurable
    have hpt : ∀ x ∈ unitCube d, ‖periodicMollify δ hδ f x‖ₑ ≤ ∫⁻ y, F x y ∂volume := by
      intro x hx
      simp only [periodicMollify, convolution_def]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
        hf_ae] with y hy
      simp only [F, Set.indicator_of_mem hx, ContinuousLinearMap.lsmul_apply, hy]
      rw [← ofReal_norm, norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    have hrow : ∀ x ∈ unitCube d, ‖periodicMollify δ hδ f x‖ₑ ^ r ≤
        (∫⁻ y, F x y ∂volume) ^ r := fun x hx ↦
      ENNReal.rpow_le_rpow (hpt x hx) hr0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hpm_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable]
    have hstep1 : ∫⁻ x, ‖periodicMollify δ hδ f x‖ₑ ^ r ∂torusMeasure d ≤
        ∫⁻ x, (∫⁻ y, F x y ∂volume) ^ r ∂torusMeasure d :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_unitCube d)).mono hrow)
    have hmink : (∫⁻ x, (∫⁻ y, F x y ∂volume) ^ r ∂torusMeasure d) ^ (1 / r) ≤
        ∫⁻ y, (∫⁻ x, F x y ^ r ∂torusMeasure d) ^ (1 / r) ∂volume :=
      TauCeti.lintegral_Lp_lintegral_le hF_meas hr
    have hcol : ∀ y : Euc d, (∫⁻ x, F x y ^ r ∂torusMeasure d) ^ (1 / r) =
        ‖K y‖ₑ * (∫⁻ x, ‖f x‖ₑ ^ r ∂torusMeasure d) ^ (1 / r) := fun y ↦ by
      have hae_x : (fun x ↦ F x y ^ r) =ᵐ[torusMeasure d]
          fun x ↦ ‖K y‖ₑ ^ r * ‖(f₀ ∘ wrapUnit) (x + (-y))‖ₑ ^ r := by
        filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
        rw [show F x y = ‖K y‖ₑ * ‖(f₀ ∘ wrapUnit) (x - y)‖ₑ by simp [F, Set.indicator_of_mem hx],
          ENNReal.mul_rpow_of_nonneg _ _ hr0.le, show x - y = x + (-y) by abel]
      rw [lintegral_congr_ae hae_x]
      have hm_in : AEMeasurable (fun x ↦ ‖(f₀ ∘ wrapUnit) (x + (-y))‖ₑ ^ r) (torusMeasure d) :=
        ((hf₀_sm.comp_measurable measurable_wrapUnit).comp_measurable
          (measurable_id.add_const (-y))).eNorm.pow_const r |>.aemeasurable
      have hinv : ∫⁻ x, ‖(f₀ ∘ wrapUnit) (x + (-y))‖ₑ ^ r ∂torusMeasure d =
          ∫⁻ x, ‖f₀ x‖ₑ ^ r ∂torusMeasure d := by
        have hmp := measurePreserving_wrapAdd (d := d) (-y)
        calc ∫⁻ x, ‖f₀ (wrapUnit (x + (-y)))‖ₑ ^ r ∂torusMeasure d
            = ∫⁻ z, ‖f₀ z‖ₑ ^ r ∂((torusMeasure d).map fun x ↦ wrapUnit (x + (-y))) :=
              (lintegral_map (hf₀_sm.eNorm.pow_const r) hmp.measurable).symm
          _ = ∫⁻ z, ‖f₀ z‖ₑ ^ r ∂torusMeasure d := by rw [hmp.map_eq]
      have hcongr_f : ∫⁻ x, ‖f₀ x‖ₑ ^ r ∂torusMeasure d = ∫⁻ x, ‖f x‖ₑ ^ r ∂torusMeasure d :=
        lintegral_congr_ae (hf.aestronglyMeasurable.ae_eq_mk.symm.mono fun x hx ↦ by
          dsimp only [f₀]; rw [hx])
      rw [lintegral_const_mul'' _ hm_in, hinv, hcongr_f,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    calc (∫⁻ x, ‖periodicMollify δ hδ f x‖ₑ ^ r ∂torusMeasure d) ^ (1 / r)
        ≤ (∫⁻ x, (∫⁻ y, F x y ∂volume) ^ r ∂torusMeasure d) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hstep1 (by positivity)
      _ ≤ ∫⁻ y, (∫⁻ x, F x y ^ r ∂torusMeasure d) ^ (1 / r) ∂volume := hmink
      _ = ∫⁻ y, ‖K y‖ₑ * (∫⁻ x, ‖f x‖ₑ ^ r ∂torusMeasure d) ^ (1 / r) ∂volume :=
          lintegral_congr hcol
      _ = (∫⁻ y, ‖K y‖ₑ ∂volume) * (∫⁻ x, ‖f x‖ₑ ^ r ∂torusMeasure d) ^ (1 / r) :=
          lintegral_mul_const'' _ b.continuous_normed.measurable.eNorm.aemeasurable
      _ = (∫⁻ x, ‖f x‖ₑ ^ r ∂torusMeasure d) ^ (1 / r) := by
          rw [lintegral_normed_spatialBump d hδ, one_mul]

theorem memLp_periodicMollify {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {f : Euc d → F}
    (hf : MemLp f p (torusMeasure d)) : MemLp (periodicMollify δ hδ f) p (torusMeasure d) :=
  memLp_iff.mpr ((eLpNorm_periodicMollify_le hp hδ hf).trans_lt hf.eLpNorm_lt_top)

/-- **Strong `L^p(𝕋^d)` convergence of `periodicMollify δ f`** as `δ → 0+` (`1 ≤ p < ∞`). -/
theorem tendsto_periodicMollify_eLpNorm {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {f : Euc d → F}
    (hf : MemLp f p (torusMeasure d)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      eLpNorm (periodicMollify δ hδ f - f) p (torusMeasure d) ≤ ε := by
  intro ε hε
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  set r := p.toReal
  have hf_int : Integrable f (torusMeasure d) := memLp_one_iff_integrable.mp (hf.mono_exponent hp)
  have hb_enlarged : ∀ x ∈ enlargedCube d, ∀ i : Fin d, |x i| ≤ (2 : ℕ) + 1 / 2 := fun x hx i ↦
    abs_le.mpr ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hwrap_mem : MemLp (f ∘ wrapUnit) p (volume.restrict (enlargedCube d)) := by
    rw [memLp_iff]
    exact (eLpNorm_wrapUnit_le_card_mul hp hf.aestronglyMeasurable
      (isOpen_enlargedCube d).measurableSet hb_enlarged).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hf.eLpNorm_lt_top)
  let g : Euc d → F := (enlargedCube d).indicator (f ∘ wrapUnit)
  have hg : MemLp g p volume :=
    (memLp_indicator_iff_restrict (isOpen_enlargedCube d).measurableSet.nullMeasurableSet).mpr
      hwrap_mem
  have : Fact (1 ≤ p) := ⟨hp⟩
  have htr : Continuous fun h : Euc d ↦ (volume : Measure (Euc d)).translateLp p h (hg.toLp g) :=
    Measure.continuous_translateLp hp_top (hg.toLp g)
  let εr : ℝ := if ε = ∞ then 1 else min 1 (ε.toReal / 2)
  have hεr_pos : 0 < εr := by
    by_cases htop : ε = ∞
    · simp [εr, htop]
    · simp only [εr, htop, ↓reduceIte, lt_min_iff, zero_lt_one, true_and]
      exact half_pos (ENNReal.toReal_pos hε.ne' htop)
  have hεr_le : ENNReal.ofReal εr ≤ ε := by
    by_cases htop : ε = ∞
    · simp [εr, htop]
    · simp only [εr, htop, ↓reduceIte]
      calc ENNReal.ofReal (min 1 (ε.toReal / 2)) ≤ ENNReal.ofReal (ε.toReal / 2) :=
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = ε := ENNReal.ofReal_toReal htop
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuous_iff.mp htr 0 εr hεr_pos
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun δ hδ hδ_lt ↦ ?_⟩
  let b := spatialBump d δ hδ
  let K := b.normed volume
  have hpm_meas : AEStronglyMeasurable (periodicMollify δ hδ f - f) (torusMeasure d) :=
    (((b.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (b.contDiff_normed (n := ⊤))
      (locallyIntegrable_wrapUnit hf_int)).continuous.aestronglyMeasurable).sub
      hf.aestronglyMeasurable
  let f₀ := hf.aestronglyMeasurable.mk f
  have hg₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf_ae : (f ∘ wrapUnit) =ᵐ[volume] (f₀ ∘ wrapUnit) :=
    ae_wrapUnit_of_ae_torusMeasure hf.aestronglyMeasurable.ae_eq_mk
  let F : Euc d → Euc d → ℝ≥0∞ := fun x y ↦
    (unitCube d).indicator (fun _ ↦ ‖K y‖ₑ * ‖(f₀ ∘ wrapUnit) x - (f₀ ∘ wrapUnit) (x - y)‖ₑ) x
  have hF_meas : AEMeasurable (Function.uncurry F) ((torusMeasure d).prod volume) := by
    classical
    have hind : Measurable fun p : Euc d × Euc d ↦
        if p.1 ∈ unitCube d then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite ((measurableSet_unitCube d).preimage measurable_fst)
        measurable_const measurable_const
    have hK_m : Measurable fun p : Euc d × Euc d ↦ ‖K p.2‖ₑ :=
      b.continuous_normed.measurable.eNorm.comp measurable_snd
    have hd_m : Measurable fun p : Euc d × Euc d ↦
        ‖(f₀ ∘ wrapUnit) p.1 - (f₀ ∘ wrapUnit) (p.1 - p.2)‖ₑ :=
      (((hg₀_sm.comp_measurable measurable_wrapUnit).comp_measurable measurable_fst).sub
        ((hg₀_sm.comp_measurable measurable_wrapUnit).comp_measurable
          (measurable_fst.sub measurable_snd))).eNorm
    have heq : Function.uncurry F = fun p : Euc d × Euc d ↦
        (if p.1 ∈ unitCube d then (1 : ℝ≥0∞) else 0) * (‖K p.2‖ₑ *
          ‖(f₀ ∘ wrapUnit) p.1 - (f₀ ∘ wrapUnit) (p.1 - p.2)‖ₑ) := by
      ext ⟨x, y⟩; simp [F, Set.indicator_apply]
    rw [heq]
    exact (hind.mul (hK_m.mul hd_m)).aemeasurable
  have hpt : ∀ᵐ x ∂torusMeasure d, ‖(periodicMollify δ hδ f - f) x‖ₑ ≤ ∫⁻ y, F x y ∂volume := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk,
      ae_restrict_mem (measurableSet_unitCube d)] with x hfx hx
    have hfx₀ : f x = f₀ x := hfx
    have hin : ‖(f ∘ wrapUnit) x - periodicMollify δ hδ f x‖ₑ ≤
        ∫⁻ w, ‖K (x - w)‖ₑ * ‖(f ∘ wrapUnit) x - (f ∘ wrapUnit) w‖ₑ ∂volume :=
      enorm_sub_convolution_lsmul_le b.continuous_normed b.hasCompactSupport_normed
        b.integral_normed (locallyIntegrable_wrapUnit hf_int) x
    have hchg : ∫⁻ w, ‖K (x - w)‖ₑ * ‖(f ∘ wrapUnit) x - (f ∘ wrapUnit) w‖ₑ ∂volume =
        ∫⁻ y, ‖K y‖ₑ * ‖(f ∘ wrapUnit) x - (f ∘ wrapUnit) (x - y)‖ₑ ∂volume := by
      have hmp : MeasurePreserving (fun y ↦ x - y) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hm_y : Measurable fun w ↦
          ‖K (x - w)‖ₑ * ‖(f₀ ∘ wrapUnit) x - (f₀ ∘ wrapUnit) w‖ₑ :=
        (b.continuous_normed.measurable.comp (measurable_const.sub measurable_id)).eNorm.mul
          ((stronglyMeasurable_const.sub (hg₀_sm.comp_measurable measurable_wrapUnit)).eNorm)
      have hae1 : (fun w ↦ ‖K (x - w)‖ₑ * ‖(f ∘ wrapUnit) x - (f ∘ wrapUnit) w‖ₑ) =ᵐ[volume]
          fun w ↦ ‖K (x - w)‖ₑ * ‖(f₀ ∘ wrapUnit) x - (f₀ ∘ wrapUnit) w‖ₑ :=
        hf_ae.mono fun w hw ↦ by
          have hw' : f (wrapUnit w) = f₀ (wrapUnit w) := hw
          simp only [Function.comp_apply, wrapUnit_eq_self hx, hw', hfx₀]
      have hae2 : (fun y ↦ ‖K y‖ₑ * ‖(f₀ ∘ wrapUnit) x - (f₀ ∘ wrapUnit) (x - y)‖ₑ) =ᵐ[volume]
          fun y ↦ ‖K y‖ₑ * ‖(f ∘ wrapUnit) x - (f ∘ wrapUnit) (x - y)‖ₑ :=
        ((Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hf_ae).mono
          fun y hy ↦ by
            have hy' : f (wrapUnit (x - y)) = f₀ (wrapUnit (x - y)) := hy
            simp only [Function.comp_apply, wrapUnit_eq_self hx, hy', hfx₀]
      rw [lintegral_congr_ae hae1, ← (hmp.lintegral_comp hm_y)]
      simp_rw [sub_sub_cancel]
      exact lintegral_congr_ae hae2
    have hcongr_y : (fun y ↦ ‖K y‖ₑ * ‖(f ∘ wrapUnit) x - (f ∘ wrapUnit) (x - y)‖ₑ) =ᵐ[volume]
        fun y ↦ F x y := by
      filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
        hf_ae] with y hy
      have hy' : f (wrapUnit (x - y)) = f₀ (wrapUnit (x - y)) := hy
      simp only [F, Set.indicator_of_mem hx, Function.comp_apply, wrapUnit_eq_self hx, hfx₀, hy']
    calc ‖(periodicMollify δ hδ f - f) x‖ₑ
        = ‖(f ∘ wrapUnit) x - periodicMollify δ hδ f x‖ₑ := by
          rw [Pi.sub_apply, Function.comp_apply, wrapUnit_eq_self hx,
            ← ofReal_norm, ← ofReal_norm, norm_sub_rev]
      _ ≤ ∫⁻ w, ‖K (x - w)‖ₑ * ‖(f ∘ wrapUnit) x - (f ∘ wrapUnit) w‖ₑ ∂volume := hin
      _ = ∫⁻ y, ‖K y‖ₑ * ‖(f ∘ wrapUnit) x - (f ∘ wrapUnit) (x - y)‖ₑ ∂volume := hchg
      _ = ∫⁻ y, F x y ∂volume := lintegral_congr_ae hcongr_y
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hpm_meas]
  have hstep1 : ∫⁻ x, ‖(periodicMollify δ hδ f - f) x‖ₑ ^ r ∂torusMeasure d ≤
      ∫⁻ x, (∫⁻ y, F x y ∂volume) ^ r ∂torusMeasure d :=
    lintegral_mono_ae (hpt.mono fun x hx ↦ ENNReal.rpow_le_rpow hx hr0.le)
  have hmink : (∫⁻ x, (∫⁻ y, F x y ∂volume) ^ r ∂torusMeasure d) ^ (1 / r) ≤
      ∫⁻ y, (∫⁻ x, F x y ^ r ∂torusMeasure d) ^ (1 / r) ∂volume :=
    TauCeti.lintegral_Lp_lintegral_le hF_meas hr
  have hcol_le : ∀ y : Euc d, (∫⁻ x, F x y ^ r ∂torusMeasure d) ^ (1 / r) ≤
      ‖K y‖ₑ * ENNReal.ofReal εr := by
    intro y
    by_cases hy : y ∈ ball (0 : Euc d) δ
    · have hy_n : ‖-y‖ < δ₀ := by
        simpa [dist_eq_norm, norm_neg] using (Metric.mem_ball.mp hy).trans
          (hδ_lt.trans_le (min_le_left _ _))
      have htr_n : eLpNorm (fun x ↦ g (x + (-y)) - g x) p volume ≤ ENNReal.ofReal εr := by
        have heq_tr : eLpNorm (fun x ↦ g (x + (-y)) - g x) p volume =
            ‖(volume : Measure (Euc d)).translateLp p (-y) (hg.toLp g) - hg.toLp g‖ₑ := by
          rw [Measure.enorm_translateLp_sub (-y) (hg.toLp g)]
          have hae : (fun x ↦ (hg.toLp g) (x + (-y)) - (hg.toLp g) x) =ᵐ[volume]
              fun x ↦ g (x + (-y)) - g x := by
            have hmp := (measurePreserving_add_right volume (-y)).quasiMeasurePreserving
            filter_upwards [hmp.ae hg.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
            rw [hx1, hx2]
          exact (eLpNorm_congr_ae hae).symm
        rw [heq_tr, ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlt := hcont (-y) (by simpa [dist_zero_right] using hy_n)
        simpa [dist_eq_norm, Measure.translateLp_zero] using hlt.le
      have hcol_g : (∫⁻ x, F x y ^ r ∂torusMeasure d) ^ (1 / r) ≤
          ‖K y‖ₑ * eLpNorm (fun x ↦ g (x + (-y)) - g x) p volume := by
        have hsub_ae : (fun x ↦ F x y ^ r) =ᵐ[torusMeasure d]
            fun x ↦ ‖K y‖ₑ ^ r * ‖g (x + (-y)) - g x‖ₑ ^ r := by
          have hae_sub : (fun x ↦ (f₀ ∘ wrapUnit) (x - y)) =ᵐ[torusMeasure d]
              fun x ↦ (f ∘ wrapUnit) (x - y) := by
            have h1 : f₀ =ᵐ[torusMeasure d] f := hf.aestronglyMeasurable.ae_eq_mk.symm
            simpa only [Filter.EventuallyEq, Function.comp_apply, sub_eq_add_neg] using
              (measurePreserving_wrapAdd (d := d) (-y)).quasiMeasurePreserving.ae h1
          filter_upwards [ae_restrict_mem (measurableSet_unitCube d),
            hf.aestronglyMeasurable.ae_eq_mk, hae_sub] with x hx hfx hy_eq
          have hy1 : ‖y‖ < 1 := by
            simpa [dist_zero_right] using (Metric.mem_ball.mp hy).trans
              (hδ_lt.trans_le (min_le_right _ _))
          have hxy_e : x - y ∈ enlargedCube d := fun i ↦ by
            have hxi := hx i; rw [Set.mem_Ioo] at hxi
            have hyi : |y i| < 1 := by
              rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ i).trans_lt hy1
            rw [PiLp.sub_apply, Set.mem_Ioo]; rw [abs_lt] at hyi
            exact ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩
          have hx_e : x ∈ enlargedCube d :=
            subset_closure.trans (closure_unitCube_subset_enlargedCube d) hx
          have hgx : g x = f x := by
            simp [g, Set.indicator_of_mem hx_e, wrapUnit_eq_self hx]
          have hgxy : g (x + (-y)) = (f ∘ wrapUnit) (x - y) := by
            simp [g, show x + (-y) = x - y by abel, Set.indicator_of_mem hxy_e]
          have hsub_en : ‖(f₀ ∘ wrapUnit) x - (f₀ ∘ wrapUnit) (x - y)‖ₑ =
              ‖g (x + (-y)) - g x‖ₑ := by
            have hx0 : (f₀ ∘ wrapUnit) x = f x := by
              simpa only [Function.comp_apply, wrapUnit_eq_self hx] using hfx.symm
            rw [hx0, hy_eq, ← hgx, ← hgxy, ← ofReal_norm, norm_sub_rev, ofReal_norm]
          rw [show F x y = ‖K y‖ₑ * ‖(f₀ ∘ wrapUnit) x - (f₀ ∘ wrapUnit) (x - y)‖ₑ by
              simp [F, Set.indicator_of_mem hx], ENNReal.mul_rpow_of_nonneg _ _ hr0.le, hsub_en]
        rw [lintegral_congr_ae hsub_ae]
        have hm_g_vol : AEStronglyMeasurable (fun x ↦ g (x + (-y)) - g x) volume :=
          (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_add_right volume (-y)).quasiMeasurePreserving).sub
            hg.aestronglyMeasurable
        have hm_g : AEMeasurable (fun x ↦ ‖g (x + (-y)) - g x‖ₑ ^ r) (torusMeasure d) :=
          (hm_g_vol.mono_measure
            (by rw [torusMeasure_eq]; exact Measure.restrict_le_self)).eNorm.pow_const r
        rw [lintegral_const_mul'' _ hm_g, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
        gcongr
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm_g_vol]
        gcongr
        rw [torusMeasure_eq]
        exact Measure.restrict_le_self
      exact hcol_g.trans (by gcongr)
    · have hKy0 : K y = 0 := by
        rw [← Function.notMem_support, b.support_normed_eq]
        exact hy
      have hzero : ∫⁻ x, F x y ^ r ∂torusMeasure d = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [Pi.zero_apply, show F x y = 0 by simp [F, K, hKy0], ENNReal.zero_rpow_of_pos hr0]
      rw [hzero, one_div, ENNReal.zero_rpow_of_pos (inv_pos.mpr hr0)]
      exact bot_le
  calc (∫⁻ x, ‖(periodicMollify δ hδ f - f) x‖ₑ ^ r ∂torusMeasure d) ^ (1 / r)
      ≤ (∫⁻ x, (∫⁻ y, F x y ∂volume) ^ r ∂torusMeasure d) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hstep1 (by positivity)
    _ ≤ ∫⁻ y, (∫⁻ x, F x y ^ r ∂torusMeasure d) ^ (1 / r) ∂volume := hmink
    _ ≤ ∫⁻ y, ‖K y‖ₑ * ENNReal.ofReal εr ∂volume := lintegral_mono hcol_le
    _ = (∫⁻ y, ‖K y‖ₑ ∂volume) * ENNReal.ofReal εr :=
        lintegral_mul_const'' _ b.continuous_normed.measurable.eNorm.aemeasurable
    _ = ENNReal.ofReal εr := by rw [lintegral_normed_spatialBump d hδ, one_mul]
    _ ≤ ε := hεr_le

/-- Uniform convergence of `periodicMollify δ f` to `f` for continuous periodic `f`. -/
theorem tendsto_periodicMollify_uniform {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : Euc d → F}
    (hfc : Continuous f) (hfp : IsUnitPeriodic f) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < δ₀ →
      ∀ x : Euc d, ‖periodicMollify δ hδ f x - f x‖ ≤ ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp
    (uniformContinuous_of_isUnitPeriodic_of_continuous hfc hfp) ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ hδ_lt x ↦ ?_⟩
  let b := spatialBump d δ hδ
  let K := b.normed volume
  have hcomp : f ∘ wrapUnit = f := hfp.comp_wrapUnit
  have hint_eq : periodicMollify δ hδ f x - f x = ∫ y, K y • (f (x - y) - f x) ∂volume := by
    simp only [periodicMollify, convolution_def, hcomp, ContinuousLinearMap.lsmul_apply]
    have hK_sm : Integrable (fun y ↦ K y • f (x - y)) volume :=
      (b.hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed hfc.locallyIntegrable x
    have hK_c : Integrable (fun y ↦ K y • f x) volume := b.integrable_normed.smul_const (f x)
    have hfx_eq : f x = ∫ y, K y • f x ∂volume := by
      rw [integral_smul_const, b.integral_normed, one_smul]
    have hsub_eq : (∫ t, (spatialBump d δ hδ).normed volume t • f (x - t)) - f x =
        ∫ y, K y • f (x - y) - K y • f x ∂volume := by
      change (∫ y, K y • f (x - y)) - f x = _
      conv_lhs => rw [hfx_eq]
      exact (integral_sub hK_sm hK_c).symm
    rw [hsub_eq]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (smul_sub (K y) (f (x - y)) (f x)).symm)
  rw [hint_eq]
  calc ‖∫ y, K y • (f (x - y) - f x) ∂volume‖
      ≤ ∫ y, K y * ε ∂volume := by
        refine norm_integral_le_of_norm_le (b.integrable_normed.mul_const ε)
          (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ ball (0 : Euc d) δ
        · rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed y)]
          have hxy : dist (x - y) x < δ₀ := by
            simpa [dist_eq_norm, norm_neg] using (Metric.mem_ball.mp hy).trans hδ_lt
          exact mul_le_mul_of_nonneg_left (dist_eq_norm (f (x - y)) (f x) ▸ (huc hxy).le)
            (b.nonneg_normed y)
        · have hKy0 : K y = 0 := by
            rw [← Function.notMem_support, b.support_normed_eq]
            exact hy
          simp [K, hKy0]
    _ = ε := by rw [integral_mul_const, b.integral_normed, one_mul]

/-- Partial derivatives commute with `periodicMollify` on `IsPeriodicContDiff 1` functions. -/
theorem partialDeriv_periodicMollify_of_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {φ : Euc d → ℝ}
    (hφ : IsPeriodicContDiff 1 φ) (i : Fin d) :
    partialDeriv i (periodicMollify δ hδ φ) = periodicMollify δ hδ (partialDeriv i φ) := by
  let b := spatialBump d δ hδ
  let K := b.normed volume
  have hφ_comp : φ ∘ wrapUnit = φ := hφ.2.comp_wrapUnit
  have hf_per : IsUnitPeriodic (fderiv ℝ φ) := fun x k ↦ by
    have heq : (fun y ↦ φ (y + intVec k)) = φ := funext fun y ↦ hφ.2 y k
    have hd := ((hφ.1.differentiable one_ne_zero (x + intVec k)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (intVec k))).fderiv
    rw [Function.comp_def] at hd
    simpa [heq] using hd.symm
  have hf_perC : IsPeriodicContDiff 0 (fderiv ℝ φ) :=
    ⟨contDiff_zero.mpr (hφ.1.continuous_fderiv one_ne_zero), hf_per⟩
  obtain ⟨M, hM0, hM⟩ := hf_perC.bounded
  have hderiv : ∀ x₀ : Euc d, HasFDerivAt (periodicMollify δ hδ φ)
      (∫ y, K y • fderiv ℝ φ (x₀ - y) ∂volume) x₀ := fun x₀ ↦ by
    let F : Euc d → Euc d → ℝ := fun x y ↦ K y * φ (x - y)
    let F' : Euc d → Euc d → Euc d →L[ℝ] ℝ := fun x y ↦ K y • fderiv ℝ φ (x - y)
    have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) volume :=
      Eventually.of_forall fun x ↦
        (b.continuous_normed.mul
          (hφ.1.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hF_int : Integrable (F x₀) volume := by
      have hex := (b.hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed
        (hφ.1.continuous.locallyIntegrable (μ := volume)) x₀
      simpa only [F, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hex.integrable
    have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
      (b.continuous_normed.smul ((hφ.1.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hbound : ∀ᵐ y ∂volume, ∀ x ∈ (Set.univ : Set (Euc d)), ‖F' x y‖ ≤ K y * M :=
      ae_of_all _ fun y x _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hM (x - y)) (b.nonneg_normed y)
    have hdiff : ∀ᵐ y ∂volume, ∀ x ∈ (Set.univ : Set (Euc d)),
        HasFDerivAt (F · y) (F' x y) x := ae_of_all _ fun y x _ ↦ by
      have h1 : HasFDerivAt (fun z ↦ φ (z - y)) (fderiv ℝ φ (x - y)) x := by
        simpa [Function.comp_def] using
          ((hφ.1.differentiable one_ne_zero _).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y))
      exact h1.const_mul (K y)
    have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
      hF'_meas hbound (b.integrable_normed.mul_const M) hdiff
    have hpeq : periodicMollify δ hδ φ = fun x ↦ ∫ y, F x y ∂volume := by
      funext x
      simp [periodicMollify, convolution_def, hφ_comp, F, K, b]
    rw [hpeq]
    exact hint
  funext x₀
  have hfd := (hderiv x₀).fderiv
  have heval : fderiv ℝ (periodicMollify δ hδ φ) x₀ (EuclideanSpace.single i (1 : ℝ)) =
      (∫ y, K y • fderiv ℝ φ (x₀ - y) ∂volume) (EuclideanSpace.single i (1 : ℝ)) := by
    rw [hfd]
  let evalL : (Euc d →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have hint_F' : Integrable (fun y ↦ K y • fderiv ℝ φ (x₀ - y)) volume := by
    have hF'_meas : AEStronglyMeasurable (fun y ↦ K y • fderiv ℝ φ (x₀ - y)) volume :=
      (b.continuous_normed.smul ((hφ.1.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
    refine Integrable.mono' (b.integrable_normed.mul_const M) hF'_meas
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (b.nonneg_normed y)]
    exact mul_le_mul_of_nonneg_left (hM (x₀ - y)) (b.nonneg_normed y)
  have hcomm := evalL.integral_comp_comm hint_F'
  have hp_per : IsUnitPeriodic (partialDeriv i φ) := hφ.partialDeriv_of_one i |>.2
  have heq_f : partialDeriv i φ ∘ wrapUnit = partialDeriv i φ := hp_per.comp_wrapUnit
  simp only [partialDeriv_apply] at heval ⊢
  rw [heval]
  change evalL (∫ y, K y • fderiv ℝ φ (x₀ - y) ∂volume) = _
  rw [← hcomm]
  simp only [periodicMollify, convolution_def, heq_f, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [evalL, K, b, partialDeriv_apply]
  rw [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul]

/-- Laplacian commutation on `IsPeriodicContDiff 2` functions. -/
theorem laplacian_periodicMollify_of_contDiff {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {φ : Euc d → ℝ}
    (hφ : IsPeriodicContDiff 2 φ) :
    Δ (periodicMollify δ hδ φ) = periodicMollify δ hδ (Δ φ) := by
  funext x
  have hφ_sm := isPeriodicContDiff_periodicMollify hδ
    ((hφ.of_le (zero_le : (0 : WithTop ℕ∞) ≤ 2)).integrable)
  have hΔφ_eq : Δ φ = fun y ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i φ) y :=
    funext fun y ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt hφ.1.contDiffAt
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt
    (hφ_sm.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt, hΔφ_eq]
  have hcomm_i : ∀ i : Fin d, partialDeriv i (partialDeriv i (periodicMollify δ hδ φ)) x =
      periodicMollify δ hδ (fun y ↦ partialDeriv i (partialDeriv i φ) y) x := fun i ↦ by
    have h1 : IsPeriodicContDiff 1 (partialDeriv i φ) := by
      have hφ' : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) φ := by
        simpa only [one_add_one_eq_two] using hφ
      exact hφ'.partialDeriv_periodic i
    have hle12 : (1 : WithTop ℕ∞) ≤ 2 := by
      rw [← one_add_one_eq_two]
      exact le_self_add
    rw [partialDeriv_periodicMollify_of_contDiff hδ (hφ.of_le hle12) i,
      partialDeriv_periodicMollify_of_contDiff hδ h1 i]
  simp_rw [hcomm_i]
  simp only [periodicMollify, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
    Function.comp_apply]
  have hsum_int : ∀ i : Fin d, Integrable
      (fun t ↦ (spatialBump d δ hδ).normed volume t *
        (fun y ↦ partialDeriv i (partialDeriv i φ) y) (wrapUnit (x - t))) volume := fun i ↦ by
    have hi : IsPeriodicContDiff 0 (fun y ↦ partialDeriv i (partialDeriv i φ) y) := by
      have hφ' : IsPeriodicContDiff ((1 : WithTop ℕ∞) + 1) φ := by
        simpa only [one_add_one_eq_two] using hφ
      exact (hφ'.partialDeriv_periodic i).partialDeriv_of_one i
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Function.comp_apply] using
      (((spatialBump d δ hδ).hasCompactSupport_normed (μ := volume)).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (spatialBump d δ hδ).continuous_normed
        (locallyIntegrable_wrapUnit hi.integrable) x).integrable
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hsum_int i]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [Finset.mul_sum]

/-- Linearity of `periodicMollify` under subtraction. -/
theorem periodicMollify_sub {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ : ℝ} (hδ : 0 < δ) {f g : Euc d → F}
    (hf : Integrable f (torusMeasure d)) (hg : Integrable g (torusMeasure d)) :
    periodicMollify δ hδ (f - g) = periodicMollify δ hδ f - periodicMollify δ hδ g := by
  funext x
  simp only [periodicMollify, convolution_def, Pi.sub_apply, ContinuousLinearMap.lsmul_apply]
  have hf_ex := ((spatialBump d δ hδ).hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (spatialBump d δ hδ).continuous_normed
    (locallyIntegrable_wrapUnit hf) x
  have hg_ex := ((spatialBump d δ hδ).hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (spatialBump d δ hδ).continuous_normed
    (locallyIntegrable_wrapUnit hg) x
  have hfun : (fun t ↦ (spatialBump d δ hδ).normed volume t • (((f - g) ∘ wrapUnit) (x - t))) =
      fun t ↦ (spatialBump d δ hδ).normed volume t • ((f ∘ wrapUnit) (x - t)) -
        (spatialBump d δ hδ).normed volume t • ((g ∘ wrapUnit) (x - t)) := by
    funext t; simp [Function.comp_apply, smul_sub]
  have hf_int : Integrable
      (fun t ↦ (spatialBump d δ hδ).normed volume t • ((f ∘ wrapUnit) (x - t))) volume := by
    simpa only [ContinuousLinearMap.lsmul_apply] using hf_ex.integrable
  have hg_int : Integrable
      (fun t ↦ (spatialBump d δ hδ).normed volume t • ((g ∘ wrapUnit) (x - t))) volume := by
    simpa only [ContinuousLinearMap.lsmul_apply] using hg_ex.integrable
  rw [hfun, integral_sub hf_int hg_int]

end PeriodicSpatialMollifiers

end Papers.arxiv_2604_00681
