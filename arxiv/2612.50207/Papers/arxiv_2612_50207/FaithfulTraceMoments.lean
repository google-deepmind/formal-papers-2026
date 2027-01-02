/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Recovering a positive operator norm from trace moments -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign

open Filter MeasureTheory Set
open scoped Topology

private theorem const_moment_root_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ ↦ b ^ ((k : ℝ)⁻¹)) atTop (𝓝 1) := by
  simpa only [Real.rpow_zero, Function.comp_def] using
    (Real.continuousAt_const_rpow (b := (0:ℝ)) hb.ne').tendsto.comp tendsto_inv_atTop_nhds_zero_nat

private theorem moment_roots_squeeze (a : ℕ → ℝ) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 < C)
    (ha : ∀ j, 0 ≤ a j) (hup : ∀ j, a j ≤ C * L^j)
    (hlo : ∀ t, 0 < t → t < L → ∃ b > 0, ∀ j, b * t^j ≤ a j) :
    Tendsto (fun j : ℕ ↦ (a j)^((j : ℝ)⁻¹)) atTop (𝓝 L) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    by_cases hr₀ : r < 0
    · exact .of_forall fun j ↦ hr₀.trans_le (Real.rpow_nonneg (ha _) _)
    obtain ⟨t,hrt,htL⟩ := exists_between hr
    have ht := (le_of_not_gt hr₀).trans_lt hrt
    obtain ⟨b,hb,hb'⟩ := hlo t ht htL
    have h := (const_moment_root_tendsto hb).mul_const t
    rw [one_mul] at h
    filter_upwards [h.eventually_const_lt hrt, eventually_gt_atTop (0:ℕ)] with j hj hj₀
    apply hj.trans_le
    have hpow := Real.rpow_le_rpow (mul_nonneg hb.le (pow_nonneg ht.le j)) (hb' j)
      (inv_nonneg.mpr (Nat.cast_nonneg j : 0 ≤ (j:ℝ)))
    rwa [Real.mul_rpow hb.le (pow_nonneg ht.le _), Real.pow_rpow_inv_natCast ht.le hj₀.ne'] at hpow
  · intro r hr
    have h := (const_moment_root_tendsto hC).mul_const L
    rw [one_mul] at h
    filter_upwards [h.eventually_lt_const hr, eventually_gt_atTop (0:ℕ)] with j hj hj₀
    apply lt_of_le_of_lt _ hj
    have hpow := Real.rpow_le_rpow (ha _) (hup j)
      (inv_nonneg.mpr (Nat.cast_nonneg j : 0 ≤ (j:ℝ)))
    rwa [Real.mul_rpow hC.le (pow_nonneg hL _), Real.pow_rpow_inv_natCast hL hj₀.ne'] at hpow

/-- For a bounded nonnegative variable, positive mass arbitrarily close to L
from below suffices for the roots of the moments to converge to L. -/
theorem momentRoots_tendsto_of_upper_support {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (X : α → ℝ) (hX : Measurable X)
    {L : ℝ} (hL : 0 ≤ L) (hbound : ∀ᵐ z ∂μ, 0 ≤ X z ∧ X z ≤ L)
    (hfull : ∀ t, 0 < t → t < L → 0 < μ {z | t < X z}) :
    Tendsto (fun j : ℕ ↦ (∫ z, (X z)^j ∂μ)^((j : ℝ)⁻¹)) atTop (𝓝 L) := by
  have hI (j : ℕ) : Integrable (fun z ↦ (X z)^j) μ :=
    (integrable_const (L^j)).mono' (hX.pow_const j).aestronglyMeasurable (by
      filter_upwards [hbound] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 j)]
      exact pow_le_pow_left₀ hz.1 hz.2 j)
  apply moment_roots_squeeze _ hL (C := 1) zero_lt_one
  · intro j
    exact integral_nonneg_of_ae (hbound.mono fun z hz ↦ pow_nonneg hz.1 j)
  · intro j
    simpa using integral_mono_ae (hI j) (integrable_const (L^j))
      (hbound.mono fun z hz ↦ pow_le_pow_left₀ hz.1 hz.2 j)
  · intro t ht htL
    let s := {z | t < X z}
    have hs : MeasurableSet s := measurableSet_lt measurable_const hX
    refine ⟨μ.real s, ENNReal.toReal_pos (hfull t ht htL).ne' (measure_ne_top _ _), ?_⟩
    intro j
    calc
      μ.real s * t^j = ∫ z in s, t^j ∂μ := by simp [smul_eq_mul]
      _ ≤ ∫ z in s, (X z)^j ∂μ := integral_mono_ae (integrable_const _) (hI j).integrableOn <|
        (ae_restrict_mem hs).mono fun z hz ↦ pow_le_pow_left₀ ht.le (le_of_lt hz) j
      _ ≤ ∫ z, (X z)^j ∂μ := setIntegral_le_integral (hI j)
        (hbound.mono fun z hz ↦ pow_nonneg hz.1 j)

/-- A faithful positive linear functional recovers the norm of every positive
element from the roots of its moments. No normalization or trace symmetry
is needed, so the same formula applies to restriction to a nonzero corner. -/
theorem faithfulState_momentRoots_tendsto {A : Type*} [CStarAlgebra A] [Nontrivial A]
    [PartialOrder A] [StarOrderedRing A] (τ : A →ₗ[ℝ] ℝ) (hmono : Monotone τ)
    (hfaith : ∀ a, 0 ≤ a → τ a = 0 → a = 0) (X : A) (hX : 0 ≤ X) :
    Tendsto (fun j : ℕ ↦ (τ (X^j))^((j : ℝ)⁻¹)) atTop (𝓝 ‖X‖) := by
  have hsa : IsSelfAdjoint X := .of_nonneg hX
  have hτpos {a : A} (ha : 0 ≤ a) (hna : a ≠ 0) : 0 < τ a :=
    lt_of_le_of_ne (by simpa using hmono ha) (fun h ↦ hna (hfaith a ha h.symm))
  apply moment_roots_squeeze _ (norm_nonneg _) (hτpos zero_le_one one_ne_zero)
  · intro j
    have h := cfc_nonneg (a := X) (f := fun x : ℝ ↦ x^j) fun x hx ↦
      pow_nonneg (spectrum_nonneg_of_nonneg hX hx) j
    rw [cfc_pow_id (ha := hsa)] at h
    simpa using hmono h
  · intro j
    have h : cfc (fun x : ℝ ↦ x^j) X ≤ cfc (fun _ : ℝ ↦ ‖X‖^j) X :=
      cfc_mono fun x hx ↦ pow_le_pow_left₀ (spectrum_nonneg_of_nonneg hX hx)
        ((le_abs_self x).trans (IsometricContinuousFunctionalCalculus.norm_spectrum_le X hx hsa)) j
    rw [cfc_pow_id (ha := hsa), cfc_const _ _ hsa, Algebra.algebraMap_eq_smul_one] at h
    simpa [smul_eq_mul, mul_comm] using hmono h
  · intro t ht htL
    let f (x : ℝ) := min 1 (max 0 (x-t))
    have hf : Continuous f := continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))
    have hp (x : ℝ) : 0 ≤ f x := le_min zero_le_one (le_max_left ..)
    have hn : cfc f X ≠ 0 := by
      intro hzero
      have h := norm_apply_le_norm_cfc f X (CStarAlgebra.norm_mem_spectrum_of_nonneg X hX)
        hf.continuousOn hsa
      have hstrict : 0 < f ‖X‖ := lt_min zero_lt_one ((sub_pos.mpr htL).trans_le (le_max_right ..))
      rw [hzero, norm_zero, Real.norm_eq_abs, abs_of_pos hstrict] at h
      exact hstrict.not_ge h
    refine ⟨τ (cfc f X), hτpos (cfc_nonneg fun x _ ↦ hp x) hn, ?_⟩
    intro j
    have h : cfc (fun x ↦ (t^j) • f x) X ≤ cfc (fun x : ℝ ↦ x^j) X := by
      refine cfc_mono (a := X) (f := fun x : ℝ ↦ (t^j) • f x) (g := fun x : ℝ ↦ x^j)
        ?_ ((hf.const_smul (t^j)).continuousOn) ((continuous_id.pow j).continuousOn)
      intro x hx
      change t^j * f x ≤ x^j
      by_cases hxt : x ≤ t
      · simp [f, max_eq_left (sub_nonpos.mpr hxt), pow_nonneg (spectrum_nonneg_of_nonneg hX hx)]
      · exact (mul_le_of_le_one_right (pow_nonneg ht.le _) (min_le_left ..)).trans
          (pow_le_pow_left₀ ht.le (le_of_not_ge hxt) j)
    rw [cfc_pow_id (ha := hsa), cfc_smul (t^j) f X hf.continuousOn] at h
    simpa [smul_eq_mul, mul_comm] using hmono h

open scoped ComplexOrder

/-- Translating a self-adjoint operator above its norm and compressing it
by a self-adjoint element leaves a positive operator. -/
theorem corner_translate_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (E U : A) (he : IsSelfAdjoint E) (hu : IsSelfAdjoint U) :
    0 ≤ E * (algebraMap ℝ A (‖U‖+1) + U) * E := by
  have h := add_le_add_left (IsSelfAdjoint.neg_algebraMap_norm_le_self U hu) (algebraMap ℝ A ‖U‖)
  rw [neg_add_cancel, add_comm U] at h
  have hp : 0 ≤ algebraMap ℝ A (‖U‖+1) + U := by
    rw [map_add, map_one, add_right_comm]
    exact add_nonneg h zero_le_one
  simpa only [he.star_eq] using star_left_conjugate_nonneg hp E

/-- The real part of a normalized faithful positive complex functional has
all the order properties used in the moment limit. -/
theorem realPart_faithfulState {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a) (hunit : τ 1 = 1)
    (hfaith : ∀ a, 0 ≤ a → τ a = 0 → a = 0) :
    let φ := Complex.reCLM.toLinearMap.comp (τ.restrictScalars ℝ)
    Monotone φ ∧ φ 1 = 1 ∧ ∀ a, 0 ≤ a → φ a = 0 → a = 0 := by
  intro φ
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have h := (Complex.nonneg_iff.mp (hpos (b-a) (sub_nonneg.mpr hab))).1
    rw [map_sub, Complex.sub_re] at h
    exact sub_nonneg.mp h
  · change (τ 1).re = 1
    simp [hunit]
  · intro a ha h
    apply hfaith a ha
    apply Complex.ext
    · exact h
    · exact (Complex.nonneg_iff.mp (hpos a ha)).2.symm

end Papers.arxiv_2612_50207.SphericalDesign
