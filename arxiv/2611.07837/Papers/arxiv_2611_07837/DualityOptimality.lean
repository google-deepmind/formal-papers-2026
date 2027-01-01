/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo A. Gomes,
   "Quantifying and minimizing collision intensity in stationary crowd flow", arXiv:2611.07837
   (v2), https://arxiv.org/abs/2611.07837. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_07837.BDGaussGreen
public import Papers.arxiv_2611_07837.StrictRecoveryRelaxation

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Section 5.5: Duality and Optimality Conditions

Formalizes Propositions 5.7 and 5.8 of `arXiv:2611.07837v2`:

* `AdmissibleVariations`: `𝒱₀ = {h ∈ W^{1,1}_0(Ω) : TD²h ∈ L¹(Ω; ℝ²)}`.
* `DualAdmissible`: `𝒵 = {Z ∈ L^∞(Ω; ℝ²) : |Z| ≤ 1 a.e., ∫_Ω Z · TD²h = 0 ∀ h ∈ 𝒱₀}`.
* `exists_lp_infty_of_dual_l1_r2`: vector Riesz representation for `(L¹(Ω; ℝ²))^*` with exact
  Euclidean `L^∞` bound via `MeasureTheory.Lp.dualOneEquiv`.
* `proposition_5_7_duality` (Proposition 5.7, `prop:dense_duality`): exact strong duality
  `min_ℬ 𝒥 = inf_𝒜 J = (1 / π) max_{Z ∈ 𝒵} ∫_Ω Z · TD²ψ_b`, attainment of the dual maximum, iff
  optimality certificate `(5.14)`, and pointwise complementary slackness.
* `vectorMeasurePairing`: `∫_Ω Z · dμ = ∫_Ω Z₀ dμ₀ + ∫_Ω Z₁ dμ₁`, with
  `tendsto_vectorMeasurePairing_of_strict` under weak* + total-variation convergence.
* `proposition_5_8_smooth_optimality` (Proposition 5.8, `prop:dense_smooth_optimality`): lifts
  `integral_inner_td2_eq_zero_of_smooth_BC` to `h ∈ W^{1,1}_0(Ω) ∩ 𝒳_T(Ω)` via
  `strict_recovery_of_mem_XT`, yielding optimality in `ℬ` and (when `ψ_* ∈ 𝒜`) in `𝒜`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped CompactlySupported ContDiff Distributions ENNReal InnerProductSpace NNReal Real
  Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Admissible Variations, Dual Fields, and Vector `L¹` Duality -/

/-- Admissible variations `𝒱₀ := {h ∈ W^{1,1}_0(Ω) : TD²h ∈ L¹(Ω; ℝ²)}`. -/
def AdmissibleVariations (Ω : Opens R2) : Set (W1p volume Ω 1) :=
  {h | h ∈ w1p0Submodule volume Ω 1 ∧
    ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)), HasDistTD2L1 Ω h g}

theorem mem_admissibleVariations_iff {Ω : Opens R2} {h : W1p volume Ω 1} :
    h ∈ AdmissibleVariations Ω ↔
      h ∈ w1p0Submodule volume Ω 1 ∧
      ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)), HasDistTD2L1 Ω h g := Iff.rfl

/-- Dual admissible set `𝒵` of fields `Z ∈ L^∞(Ω; ℝ²)` with `|Z| ≤ 1` a.e. orthogonal to
`TD²(𝒱₀)`. -/
def DualAdmissible (Ω : Opens R2) : Set (Lp R2 ∞ (volume.restrict (Ω : Set R2))) :=
  {Z | (∀ᵐ x ∂volume.restrict (Ω : Set R2), ‖Z x‖ ≤ 1) ∧
    ∀ (h : W1p volume Ω 1) (g : Lp R2 1 (volume.restrict (Ω : Set R2))),
      h ∈ w1p0Submodule volume Ω 1 → HasDistTD2L1 Ω h g →
      ∫ x in (Ω : Set R2), ⟪Z x, g x⟫_ℝ = 0}

theorem mem_dualAdmissible_iff {Ω : Opens R2} {Z : Lp R2 ∞ (volume.restrict (Ω : Set R2))} :
    Z ∈ DualAdmissible Ω ↔
      (∀ᵐ x ∂volume.restrict (Ω : Set R2), ‖Z x‖ ≤ 1) ∧
      ∀ (h : W1p volume Ω 1) (g : Lp R2 1 (volume.restrict (Ω : Set R2))),
        h ∈ w1p0Submodule volume Ω 1 → HasDistTD2L1 Ω h g →
        ∫ x in (Ω : Set R2), ⟪Z x, g x⟫_ℝ = 0 := Iff.rfl

/-- Uniqueness of the `L¹` distributional `TD²` density. -/
theorem hasDistTD2L1_unique {Ω : Opens R2} {ψ : W1p volume Ω 1}
    {g₁ g₂ : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (h₁ : HasDistTD2L1 Ω ψ g₁) (h₂ : HasDistTD2L1 Ω ψ g₂) : g₁ = g₂ := by
  have hΩ_open : IsOpen (Ω : Set R2) := Ω.isOpen
  apply Lp.ext
  have hcoord : ∀ i : Fin 2, (fun x : R2 ↦ g₁ x i) =ᵐ[volume.restrict (Ω : Set R2)]
      fun x : R2 ↦ g₂ x i := fun i ↦ by
    have hdiff : ∀ᵐ x : R2 ∂volume.restrict (Ω : Set R2), g₁ x i - g₂ x i = 0 := by
      have hi1 : IntegrableOn (fun x : R2 ↦ g₁ x i) (Ω : Set R2) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (L1.integrable_coeFn g₁)
      have hi2 : IntegrableOn (fun x : R2 ↦ g₂ x i) (Ω : Set R2) volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (L1.integrable_coeFn g₂)
      rw [ae_restrict_iff' hΩ_open.measurableSet]
      refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ_open
        (hi1.sub hi2).locallyIntegrableOn fun φ hφ hφc hφs ↦ ?_
      let θ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
      obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ.continuous
      have hmul : ∀ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
          IntegrableOn (fun x ↦ θ x * g x i) (Ω : Set R2) volume := fun g ↦
        (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (L1.integrable_coeFn g)).norm.const_mul
          (max M 0)).mono'
          (hφ.continuous.aestronglyMeasurable.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
              (L1.integrable_coeFn g)).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (abs_nonneg _))
      have heq : ∫ x : R2, φ x • (g₁ x i - g₂ x i) =
          (∫ x in (Ω : Set R2), θ x * g₁ x i) - ∫ x in (Ω : Set R2), θ x * g₂ x i := by
        rw [← integral_sub (hmul g₁) (hmul g₂), ← integral_indicator hΩ_open.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ (Ω : Set R2)
        · simp only [indicator_of_mem hx, smul_eq_mul]
          change φ x * (g₁ x i - g₂ x i) = φ x * g₁ x i - φ x * g₂ x i
          ring
        · have hnot : x ∉ tsupport φ := fun hm ↦ hx (hφs hm)
          simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hnot]
      rw [heq]
      fin_cases i
      · change (∫ x in (Ω : Set R2), θ x * g₁ x 0) - ∫ x in (Ω : Set R2), θ x * g₂ x 0 = 0
        rw [← h₁.1 θ, ← h₂.1 θ, sub_self]
      · change (∫ x in (Ω : Set R2), θ x * g₁ x 1) - ∫ x in (Ω : Set R2), θ x * g₂ x 1 = 0
        rw [← h₁.2 θ, ← h₂.2 θ, sub_self]
    exact hdiff.mono fun x hx ↦ sub_eq_zero.mp hx
  filter_upwards [hcoord 0, hcoord 1] with x h0 h1
  ext i; fin_cases i <;> assumption

/-- Linearity helpers for `HasDistTD2L1`. -/
private lemma integrableOn_value_mul_cpt {Ω : Opens R2} (ψ : W1p volume Ω 1)
    {t : R2 → ℝ} (ht : Continuous t ∧ HasCompactSupport t) :
    IntegrableOn (fun x ↦ W1p.value ψ x * t x) (Ω : Set R2) volume := by
  obtain ⟨M, hM⟩ := ht.2.exists_bound_of_continuous ht.1
  exact ((L1.integrable_coeFn (W1p.value ψ)).norm.const_mul (max M 0)).mono'
    ((L1.integrable_coeFn (W1p.value ψ)).aestronglyMeasurable.mul ht.1.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _))

private lemma integrableOn_test_mul_coord {Ω : Opens R2}
    (g : Lp R2 1 (volume.restrict (Ω : Set R2))) (φ : 𝓓(Ω, ℝ)) (i : Fin 2) :
    IntegrableOn (fun x ↦ φ x * g x i) (Ω : Set R2) volume := by
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (L1.integrable_coeFn g)).norm.const_mul
    (max M 0)).mono'
    (φ.continuous.aestronglyMeasurable.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
        (L1.integrable_coeFn g)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (norm_nonneg _))

theorem HasDistTD2L1.sub {Ω : Opens R2} {ψ₁ ψ₂ : W1p volume Ω 1}
    {g₁ g₂ : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (h₁ : HasDistTD2L1 Ω ψ₁ g₁) (h₂ : HasDistTD2L1 Ω ψ₂ g₂) :
    HasDistTD2L1 Ω (ψ₁ - ψ₂) (g₁ - g₂) := by
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hL : ∫ x in (Ω : Set R2), W1p.value (ψ₁ - ψ₂) x * td2Test0 Ω φ x =
        (∫ x in (Ω : Set R2), W1p.value ψ₁ x * td2Test0 Ω φ x) -
        ∫ x in (Ω : Set R2), W1p.value ψ₂ x * td2Test0 Ω φ x := by
      rw [← integral_sub (integrableOn_value_mul_cpt ψ₁ (td2Test0_cont_cpt Ω φ))
        (integrableOn_value_mul_cpt ψ₂ (td2Test0_cont_cpt Ω φ))]
      exact integral_congr_ae ((W1p.value_sub_ae ψ₁ ψ₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply, sub_mul])
    have hR : ∫ x in (Ω : Set R2), φ x * (g₁ - g₂) x 0 =
        (∫ x in (Ω : Set R2), φ x * g₁ x 0) - ∫ x in (Ω : Set R2), φ x * g₂ x 0 := by
      rw [← integral_sub (integrableOn_test_mul_coord g₁ φ 0)
        (integrableOn_test_mul_coord g₂ φ 0)]
      exact integral_congr_ae ((Lp.coeFn_sub g₁ g₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply, PiLp.sub_apply, mul_sub])
    rw [hL, hR, h₁.1 φ, h₂.1 φ]
  · have hL : ∫ x in (Ω : Set R2), W1p.value (ψ₁ - ψ₂) x * td2Test1 Ω φ x =
        (∫ x in (Ω : Set R2), W1p.value ψ₁ x * td2Test1 Ω φ x) -
        ∫ x in (Ω : Set R2), W1p.value ψ₂ x * td2Test1 Ω φ x := by
      rw [← integral_sub (integrableOn_value_mul_cpt ψ₁ (td2Test1_cont_cpt Ω φ))
        (integrableOn_value_mul_cpt ψ₂ (td2Test1_cont_cpt Ω φ))]
      exact integral_congr_ae ((W1p.value_sub_ae ψ₁ ψ₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply, sub_mul])
    have hR : ∫ x in (Ω : Set R2), φ x * (g₁ - g₂) x 1 =
        (∫ x in (Ω : Set R2), φ x * g₁ x 1) - ∫ x in (Ω : Set R2), φ x * g₂ x 1 := by
      rw [← integral_sub (integrableOn_test_mul_coord g₁ φ 1)
        (integrableOn_test_mul_coord g₂ φ 1)]
      exact integral_congr_ae ((Lp.coeFn_sub g₁ g₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply, PiLp.sub_apply, mul_sub])
    rw [hL, hR, h₁.2 φ, h₂.2 φ]

theorem HasDistTD2L1.add {Ω : Opens R2} {ψ₁ ψ₂ : W1p volume Ω 1}
    {g₁ g₂ : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (h₁ : HasDistTD2L1 Ω ψ₁ g₁) (h₂ : HasDistTD2L1 Ω ψ₂ g₂) :
    HasDistTD2L1 Ω (ψ₁ + ψ₂) (g₁ + g₂) := by
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hL : ∫ x in (Ω : Set R2), W1p.value (ψ₁ + ψ₂) x * td2Test0 Ω φ x =
        (∫ x in (Ω : Set R2), W1p.value ψ₁ x * td2Test0 Ω φ x) +
        ∫ x in (Ω : Set R2), W1p.value ψ₂ x * td2Test0 Ω φ x := by
      rw [← integral_add (integrableOn_value_mul_cpt ψ₁ (td2Test0_cont_cpt Ω φ))
        (integrableOn_value_mul_cpt ψ₂ (td2Test0_cont_cpt Ω φ))]
      exact integral_congr_ae ((W1p.value_add_ae ψ₁ ψ₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.add_apply, add_mul])
    have hR : ∫ x in (Ω : Set R2), φ x * (g₁ + g₂) x 0 =
        (∫ x in (Ω : Set R2), φ x * g₁ x 0) + ∫ x in (Ω : Set R2), φ x * g₂ x 0 := by
      rw [← integral_add (integrableOn_test_mul_coord g₁ φ 0)
        (integrableOn_test_mul_coord g₂ φ 0)]
      exact integral_congr_ae ((Lp.coeFn_add g₁ g₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.add_apply, PiLp.add_apply, mul_add])
    rw [hL, hR, h₁.1 φ, h₂.1 φ]
  · have hL : ∫ x in (Ω : Set R2), W1p.value (ψ₁ + ψ₂) x * td2Test1 Ω φ x =
        (∫ x in (Ω : Set R2), W1p.value ψ₁ x * td2Test1 Ω φ x) +
        ∫ x in (Ω : Set R2), W1p.value ψ₂ x * td2Test1 Ω φ x := by
      rw [← integral_add (integrableOn_value_mul_cpt ψ₁ (td2Test1_cont_cpt Ω φ))
        (integrableOn_value_mul_cpt ψ₂ (td2Test1_cont_cpt Ω φ))]
      exact integral_congr_ae ((W1p.value_add_ae ψ₁ ψ₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.add_apply, add_mul])
    have hR : ∫ x in (Ω : Set R2), φ x * (g₁ + g₂) x 1 =
        (∫ x in (Ω : Set R2), φ x * g₁ x 1) + ∫ x in (Ω : Set R2), φ x * g₂ x 1 := by
      rw [← integral_add (integrableOn_test_mul_coord g₁ φ 1)
        (integrableOn_test_mul_coord g₂ φ 1)]
      exact integral_congr_ae ((Lp.coeFn_add g₁ g₂).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.add_apply, PiLp.add_apply, mul_add])
    rw [hL, hR, h₁.2 φ, h₂.2 φ]

theorem HasDistTD2L1.smul {Ω : Opens R2} (c : ℝ) {ψ : W1p volume Ω 1}
    {g : Lp R2 1 (volume.restrict (Ω : Set R2))} (h : HasDistTD2L1 Ω ψ g) :
    HasDistTD2L1 Ω (c • ψ) (c • g) := by
  refine ⟨fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hL : ∫ x in (Ω : Set R2), W1p.value (c • ψ) x * td2Test0 Ω φ x =
        c * ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test0 Ω φ x := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((W1p.value_smul_ae c ψ).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])
    have hR : ∫ x in (Ω : Set R2), φ x * (c • g) x 0 =
        c * ∫ x in (Ω : Set R2), φ x * g x 0 := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((Lp.coeFn_smul c g).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    rw [hL, hR, h.1 φ]
  · have hL : ∫ x in (Ω : Set R2), W1p.value (c • ψ) x * td2Test1 Ω φ x =
        c * ∫ x in (Ω : Set R2), W1p.value ψ x * td2Test1 Ω φ x := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((W1p.value_smul_ae c ψ).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])
    have hR : ∫ x in (Ω : Set R2), φ x * (c • g) x 1 =
        c * ∫ x in (Ω : Set R2), φ x * g x 1 := by
      rw [← integral_const_mul]
      exact integral_congr_ae ((Lp.coeFn_smul c g).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    rw [hL, hR, h.2 φ]

theorem hasDistTD2L1_zero (Ω : Opens R2) : HasDistTD2L1 Ω 0 0 :=
  have hz : ∀ᵐ x ∂volume.restrict (Ω : Set R2),
      W1p.value (0 : W1p volume Ω 1) x = 0 := by
    rw [W1p.value_zero]; exact Lp.coeFn_zero ℝ 1 _
  ⟨fun φ ↦ by
    have hL : ∫ x in (Ω : Set R2), W1p.value (0 : W1p volume Ω 1) x * td2Test0 Ω φ x = 0 :=
      (integral_congr_ae (hz.mono fun x hx ↦ by
        rw [hx, zero_mul])).trans (integral_zero R2 ℝ)
    have hR : ∫ x in (Ω : Set R2),
        φ x * (0 : Lp R2 1 (volume.restrict (Ω : Set R2))) x 0 = 0 :=
      (integral_congr_ae ((Lp.coeFn_zero R2 1 (volume.restrict (Ω : Set R2))).mono
        fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, PiLp.zero_apply, mul_zero])).trans
        (integral_zero R2 ℝ)
    rw [hL, hR],
  fun φ ↦ by
    have hL : ∫ x in (Ω : Set R2), W1p.value (0 : W1p volume Ω 1) x * td2Test1 Ω φ x = 0 :=
      (integral_congr_ae (hz.mono fun x hx ↦ by
        rw [hx, zero_mul])).trans (integral_zero R2 ℝ)
    have hR : ∫ x in (Ω : Set R2),
        φ x * (0 : Lp R2 1 (volume.restrict (Ω : Set R2))) x 1 = 0 :=
      (integral_congr_ae ((Lp.coeFn_zero R2 1 (volume.restrict (Ω : Set R2))).mono
        fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, PiLp.zero_apply, mul_zero])).trans
        (integral_zero R2 ℝ)
    rw [hL, hR]⟩

/-- Vector Riesz representation on `L¹(μ; ℝ²)` for a finite measure `μ`: every
`F : StrongDual ℝ (Lp R2 1 μ)` with `‖F‖ ≤ 1` is represented by `Z ∈ Lp R2 ∞ μ` with
`‖Z x‖ ≤ 1` `μ`-a.e. -/
theorem exists_lp_infty_of_dual_l1_r2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (F : StrongDual ℝ (Lp R2 1 μ)) (hF : ‖F‖ ≤ 1) :
    ∃ Z : Lp R2 ∞ μ,
      (∀ᵐ x ∂μ, ‖Z x‖ ≤ 1) ∧
      ∀ g : Lp R2 1 μ, F g = ∫ x, ⟪Z x, g x⟫_ℝ ∂μ := by
  have hsm_mem : ∀ (i : Fin 2) (f : Lp ℝ 1 μ),
      MemLp (fun x ↦ f x • EuclideanSpace.single i (1 : ℝ)) 1 μ := fun i f ↦
    memLp_one_iff_integrable.mpr ((L1.integrable_coeFn f).smul_const _)
  let incl : Fin 2 → Lp ℝ 1 μ →L[ℝ] Lp R2 1 μ := fun i ↦
    LinearMap.mkContinuous
      { toFun := fun f ↦ (hsm_mem i f).toLp _
        map_add' := fun f₁ f₂ ↦ by
          apply Lp.ext
          filter_upwards [(hsm_mem i (f₁ + f₂)).coeFn_toLp, Lp.coeFn_add f₁ f₂,
            Lp.coeFn_add ((hsm_mem i f₁).toLp _) ((hsm_mem i f₂).toLp _),
            (hsm_mem i f₁).coeFn_toLp, (hsm_mem i f₂).coeFn_toLp] with x h12 ha hadd h1 h2
          rw [h12, ha, Pi.add_apply, add_smul, hadd, Pi.add_apply, h1, h2]
        map_smul' := fun c f ↦ by
          apply Lp.ext
          filter_upwards [(hsm_mem i (c • f)).coeFn_toLp, Lp.coeFn_smul c f,
            Lp.coeFn_smul c ((hsm_mem i f).toLp _), (hsm_mem i f).coeFn_toLp]
            with x hcf hs hsc hf
          rw [hcf, hs, Pi.smul_apply, RingHom.id_apply, hsc, Pi.smul_apply, hf, smul_eq_mul,
            mul_smul] }
      1 fun f ↦ by
        change ‖(hsm_mem i f).toLp _‖ ≤ 1 * ‖f‖
        rw [one_mul, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
        refine le_of_eq (integral_congr_ae ((hsm_mem i f).coeFn_toLp.mono fun x hx ↦ ?_))
        dsimp only
        rw [hx, norm_smul, PiLp.norm_single, Real.norm_eq_abs, norm_one, mul_one]
  let z : Fin 2 → Lp ℝ ∞ μ := fun i ↦ (Lp.dualOneEquiv ℝ μ).symm (F.comp (incl i))
  let z_fn : α → R2 := fun x ↦
    (z 0 x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    (z 1 x) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hcoord_mem : ∀ (g : Lp R2 1 μ) (i : Fin 2), MemLp (fun x ↦ g x i) 1 μ := fun g i ↦
    memLp_one_iff_integrable.mpr
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (L1.integrable_coeFn g))
  have hcoord_rep : ∀ (g : Lp R2 1 μ) (i : Fin 2),
      Integrable (fun x ↦ z i x * g x i) μ := fun g i ↦
    memLp_one_iff_integrable.mp ((Lp.memLp (z i)).mul (hcoord_mem g i))
  have hpair_raw : ∀ g : Lp R2 1 μ, F g = ∫ x, ⟪z_fn x, g x⟫_ℝ ∂μ := fun g ↦ by
    let gi : Fin 2 → Lp ℝ 1 μ := fun i ↦ (hcoord_mem g i).toLp _
    have hg_decomp : g = incl 0 (gi 0) + incl 1 (gi 1) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (incl 0 (gi 0)) (incl 1 (gi 1)),
        (hsm_mem 0 (gi 0)).coeFn_toLp, (hsm_mem 1 (gi 1)).coeFn_toLp,
        (hcoord_mem g 0).coeFn_toLp, (hcoord_mem g 1).coeFn_toLp] with x hadd h0 h1 hg0 hg1
      rw [hadd, Pi.add_apply]
      change g x = (hsm_mem 0 (gi 0)).toLp _ x + (hsm_mem 1 (gi 1)).toLp _ x
      rw [h0, h1, hg0, hg1]
      ext i; fin_cases i <;> simp
    calc F g = F (incl 0 (gi 0)) + F (incl 1 (gi 1)) := by
          conv_lhs => rw [hg_decomp, map_add]
      _ = (∫ x, z 0 x * gi 0 x ∂μ) + ∫ x, z 1 x * gi 1 x ∂μ := by
          change (F.comp (incl 0)) (gi 0) + (F.comp (incl 1)) (gi 1) = _
          rw [← Lp.integral_dualOneEquiv_symm_mul (F.comp (incl 0)) (gi 0),
            ← Lp.integral_dualOneEquiv_symm_mul (F.comp (incl 1)) (gi 1)]
      _ = (∫ x, z 0 x * g x 0 ∂μ) + ∫ x, z 1 x * g x 1 ∂μ := by
          congr 1
          · exact integral_congr_ae ((hcoord_mem g 0).coeFn_toLp.mono fun x hx ↦ by
              dsimp only [gi]; rw [hx])
          · exact integral_congr_ae ((hcoord_mem g 1).coeFn_toLp.mono fun x hx ↦ by
              dsimp only [gi]; rw [hx])
      _ = ∫ x, ⟪z_fn x, g x⟫_ℝ ∂μ := by
          rw [← integral_add (hcoord_rep g 0) (hcoord_rep g 1)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
          simp [z_fn, mul_comm]
  have hz_sm : AEStronglyMeasurable z_fn μ :=
    ((Lp.aestronglyMeasurable (z 0)).smul_const _).add
      ((Lp.aestronglyMeasurable (z 1)).smul_const _)
  let z_rep : α → R2 := hz_sm.mk z_fn
  have hrep_sm : StronglyMeasurable z_rep := hz_sm.stronglyMeasurable_mk
  have hrep_ae : z_fn =ᵐ[μ] z_rep := hz_sm.ae_eq_mk
  let E : Set α := {x | 1 < ‖z_rep x‖}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hrep_sm.norm.measurable
  let g_test_fn : α → R2 := E.indicator fun x ↦ (‖z_rep x‖)⁻¹ • z_rep x
  have hgtest_bd : ∀ x : α, ‖g_test_fn x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ E
    · have hpos : 0 < ‖z_rep x‖ := lt_trans zero_lt_one hx
      simp [g_test_fn, indicator_of_mem hx, norm_smul, inv_mul_cancel₀ hpos.ne']
    · simp [g_test_fn, indicator_of_notMem hx]
  have hgtest_sm : AEStronglyMeasurable g_test_fn μ :=
    ((Measurable.smul (hrep_sm.norm.measurable.inv) hrep_sm.measurable).indicator
      hE_meas).aestronglyMeasurable
  have hgtest_mem : MemLp g_test_fn 1 μ :=
    memLp_one_iff_integrable.mpr ((integrable_const (1 : ℝ)).mono' hgtest_sm
      (ae_of_all _ hgtest_bd))
  let g_test : Lp R2 1 μ := hgtest_mem.toLp g_test_fn
  have hE_zero : μ E = 0 := by
    have h1 : ∫ x in E, ‖z_rep x‖ ∂μ = F g_test := by
      rw [hpair_raw g_test, ← integral_indicator hE_meas]
      refine integral_congr_ae ?_
      filter_upwards [hrep_ae, hgtest_mem.coeFn_toLp] with x hrx hgx
      rw [hrx, hgx]
      by_cases hx : x ∈ E
      · have hpos : 0 < ‖z_rep x‖ := lt_trans zero_lt_one hx
        simp only [g_test_fn, indicator_of_mem hx, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      · simp [g_test_fn, indicator_of_notMem hx]
    have h2 : F g_test ≤ μ.real E := by
      calc F g_test ≤ |F g_test| := le_abs_self _
        _ = ‖F g_test‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖F‖ * ‖g_test‖ := F.le_opNorm g_test
        _ ≤ 1 * ‖g_test‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg _)
        _ = ∫ x, ‖g_test x‖ ∂μ := by rw [one_mul, L1.norm_eq_integral_norm]
        _ = ∫ x in E, (1 : ℝ) ∂μ := by
            rw [← integral_indicator hE_meas]
            refine integral_congr_ae (hgtest_mem.coeFn_toLp.mono fun x hgx ↦ ?_)
            change ‖g_test x‖ = _
            rw [hgx]
            by_cases hx : x ∈ E
            · have hpos : 0 < ‖z_rep x‖ := lt_trans zero_lt_one hx
              simp [g_test_fn, indicator_of_mem hx, norm_smul, inv_mul_cancel₀ hpos.ne']
            · simp [g_test_fn, indicator_of_notMem hx]
        _ = μ.real E := by simp
    have hz_intE : IntegrableOn (fun x ↦ ‖z_rep x‖) E μ := by
      have hi : Integrable (fun x ↦ ⟪z_rep x, g_test_fn x⟫_ℝ) μ := by
        refine ((hcoord_rep g_test 0).add (hcoord_rep g_test 1)).congr ?_
        filter_upwards [hrep_ae, hgtest_mem.coeFn_toLp] with x hrx hgx
        change z 0 x * g_test x 0 + z 1 x * g_test x 1 = _
        rw [← hrx, hgx, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [z_fn, mul_comm]
      exact (integrable_indicator_iff hE_meas).mp (hi.congr (ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ E
        · have hpos : 0 < ‖z_rep x‖ := lt_trans zero_lt_one hx
          simp only [g_test_fn, indicator_of_mem hx, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
        · simp [g_test_fn, indicator_of_notMem hx]))
    have hdiff_le : ∫ x in E, (‖z_rep x‖ - 1) ∂μ ≤ 0 := by
      rw [integral_sub hz_intE (integrableOn_const (measure_ne_top μ E))]
      simp only [setIntegral_const, smul_eq_mul, mul_one]; linarith
    have hae_E : ∀ᵐ x ∂μ.restrict E, ‖z_rep x‖ - 1 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem hE_meas).mono fun x hx ↦ sub_nonneg.mpr (le_of_lt hx))
        (hz_intE.sub (integrableOn_const (measure_ne_top μ E)))).mp
        (le_antisymm hdiff_le (integral_nonneg_of_ae
          ((ae_restrict_mem hE_meas).mono fun x hx ↦ sub_nonneg.mpr (le_of_lt hx))))
    have hbot : μ.restrict E = 0 := by
      by_contra hne
      have hpos : ∀ᵐ x ∂μ.restrict E, ‖z_rep x‖ - 1 ≠ 0 :=
        (ae_restrict_mem hE_meas).mono fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx)
      have hf : ∀ᵐ _x ∂μ.restrict E, False := (hae_E.and hpos).mono fun _ h ↦ h.2 h.1
      rw [ae_iff, not_false_eq_true, Set.ofPred_true] at hf
      exact hne (Measure.measure_univ_eq_zero.mp hf)
    have h0 := congrArg (fun m : Measure α ↦ m Set.univ) hbot
    rw [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at h0
    exact h0
  have hz_le_one : ∀ᵐ x ∂μ, ‖z_fn x‖ ≤ 1 := by
    have hnotE : ∀ᵐ x ∂μ, x ∉ E := by
      rw [ae_iff]; convert hE_zero using 2; ext x; simp
    filter_upwards [hrep_ae, hnotE] with x hrx hx
    rw [hrx]; exact not_lt.mp hx
  have hz_mem : MemLp z_fn ∞ μ := memLp_top_of_bound hz_sm 1 hz_le_one
  refine ⟨hz_mem.toLp z_fn, ?_, fun g ↦ ?_⟩
  · filter_upwards [hz_mem.coeFn_toLp, hz_le_one] with x htx hbd
    rwa [htx]
  · rw [hpair_raw g]
    exact integral_congr_ae (hz_mem.coeFn_toLp.mono fun x htx ↦ by
      change ⟪z_fn x, g x⟫_ℝ = ⟪hz_mem.toLp z_fn x, g x⟫_ℝ; rw [htx])

/-! ### 2. Proposition 5.7: Duality and Optimality Certificate -/

private lemma exists_hahn_banach_annihilating {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : Subspace ℝ E) (x₀ : E) {d : ℝ} (hd : 0 < d)
    (hdist : ∀ s ∈ M, d ≤ ‖x₀ + s‖) :
    ∃ F : StrongDual ℝ E, ‖F‖ ≤ 1 ∧ (∀ s ∈ M, F s = 0) ∧ F x₀ = d := by
  have hx₀_notM : x₀ ∉ M := fun hmem ↦ by
    have := hdist (-x₀) (M.neg_mem hmem)
    simp only [add_neg_cancel, norm_zero] at this; linarith
  let P : Subspace ℝ E := M ⊔ Submodule.span ℝ {x₀}
  have hdecomp_unique : ∀ {s₁ s₂ : E} {t₁ t₂ : ℝ},
      s₁ ∈ M → s₂ ∈ M → s₁ + t₁ • x₀ = s₂ + t₂ • x₀ → t₁ = t₂ := by
    intro s₁ s₂ t₁ t₂ hs₁ hs₂ heq
    by_contra hne
    have ht : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
    have hsm : (t₁ - t₂) • x₀ = s₂ - s₁ := by
      have : (t₁ - t₂) • x₀ = (s₁ + t₁ • x₀) - (s₁ + t₂ • x₀) := by rw [sub_smul]; abel
      rw [this, heq]; abel
    exact hx₀_notM (by
      have := M.smul_mem (t₁ - t₂)⁻¹ (M.sub_mem hs₂ hs₁)
      rwa [← hsm, inv_smul_smul₀ ht] at this)
  have hbound : ∀ {s : E} {t : ℝ}, s ∈ M → |t| * d ≤ ‖s + t • x₀‖ := by
    intro s t hs
    by_cases ht : t = 0
    · simp [ht]
    · have h1 := hdist (t⁻¹ • s) (M.smul_mem t⁻¹ hs)
      calc |t| * d ≤ |t| * ‖x₀ + t⁻¹ • s‖ := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
        _ = ‖t • (x₀ + t⁻¹ • s)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖s + t • x₀‖ := by rw [smul_add, smul_inv_smul₀ ht, add_comm]
  have hP_mem : ∀ x : P, ∃ (s : E) (t : ℝ), s ∈ M ∧ (x : E) = s + t • x₀ := fun ⟨x, hx⟩ ↦ by
    rw [Submodule.mem_sup] at hx
    obtain ⟨s, hs, y, hy, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨s, t, hs, rfl⟩
  let partM : P → E := fun x ↦ (hP_mem x).choose
  let coeff : P → ℝ := fun x ↦ (hP_mem x).choose_spec.choose
  have hspec : ∀ x : P, partM x ∈ M ∧ (x : E) = partM x + coeff x • x₀ :=
    fun x ↦ (hP_mem x).choose_spec.choose_spec
  let f_lin : P →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ coeff x * d
      map_add' := fun x₁ x₂ ↦ by
        obtain ⟨hm1, he1⟩ := hspec x₁
        obtain ⟨hm2, he2⟩ := hspec x₂
        obtain ⟨hm12, he12⟩ := hspec (x₁ + x₂)
        have heq : coeff (x₁ + x₂) = coeff x₁ + coeff x₂ :=
          hdecomp_unique hm12 (M.add_mem hm1 hm2) (by
            have hadd : (x₁ + x₂ : E) = partM x₁ + partM x₂ + (coeff x₁ + coeff x₂) • x₀ := by
              rw [he1, he2, add_smul]; abel
            exact he12.symm.trans hadd)
        rw [heq, add_mul]
      map_smul' := fun c x ↦ by
        obtain ⟨hm1, he1⟩ := hspec x
        obtain ⟨hmc, hec⟩ := hspec (c • x)
        have heq : coeff (c • x) = c * coeff x :=
          hdecomp_unique hmc (M.smul_mem c hm1) (by
            have hsm : (c • (x : E)) = c • partM x + (c * coeff x) • x₀ := by
              rw [he1, smul_add, mul_smul]
            exact hec.symm.trans hsm)
        simp only [RingHom.id_apply, smul_eq_mul, heq]; ring }
  let f_cont : StrongDual ℝ P := LinearMap.mkContinuous f_lin 1 fun x ↦ by
    obtain ⟨hm1, he1⟩ := hspec x
    change |coeff x * d| ≤ 1 * ‖(x : E)‖
    rw [one_mul, abs_mul, abs_of_pos hd, he1]
    exact hbound hm1
  have hf_norm : ‖f_cont‖ ≤ 1 := LinearMap.mkContinuous_norm_le f_lin zero_le_one _
  obtain ⟨F, hF_ext, hF_norm⟩ := exists_extension_norm_eq P f_cont
  refine ⟨F, hF_norm.le.trans hf_norm, fun s hs ↦ ?_, ?_⟩
  · have hsp : s ∈ P := Submodule.mem_sup_left hs
    rw [hF_ext ⟨s, hsp⟩]
    change coeff ⟨s, hsp⟩ * d = 0
    obtain ⟨hm, he⟩ := hspec ⟨s, hsp⟩
    have heq : coeff ⟨s, hsp⟩ = 0 :=
      hdecomp_unique hm hs (by simpa [zero_smul, add_zero] using he.symm)
    rw [heq, zero_mul]
  · have hgp : x₀ ∈ P := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x₀))
    rw [hF_ext ⟨x₀, hgp⟩]
    change coeff ⟨x₀, hgp⟩ * d = d
    obtain ⟨hm, he⟩ := hspec ⟨x₀, hgp⟩
    have heq : coeff ⟨x₀, hgp⟩ = 1 :=
      hdecomp_unique hm M.zero_mem (by simpa [one_smul, zero_add] using he.symm)
    rw [heq, one_mul]

private lemma exists_dual_maximizer_zero {Ω : Opens R2}
    {g₀ : Lp R2 1 (volume.restrict (Ω : Set R2))} :
    ∃ Z_star ∈ DualAdmissible Ω,
      (1 / π) * ∫ x in (Ω : Set R2), ⟪Z_star x, g₀ x⟫_ℝ = 0 := by
  refine ⟨0, mem_dualAdmissible_iff.mpr ⟨?_, fun _ _ _ _ ↦ ?_⟩, ?_⟩
  · filter_upwards [Lp.coeFn_zero R2 ∞ (volume.restrict (Ω : Set R2))] with x hx
    rw [hx, Pi.zero_apply, norm_zero]; exact zero_le_one
  · refine (integral_congr_ae ?_).trans (integral_zero R2 ℝ)
    filter_upwards [Lp.coeFn_zero R2 ∞ (volume.restrict (Ω : Set R2))] with x hx
    rw [hx, Pi.zero_apply, inner_zero_left]
  · have hz : ∫ x in (Ω : Set R2),
        ⟪(0 : Lp R2 ∞ (volume.restrict (Ω : Set R2))) x, g₀ x⟫_ℝ = 0 :=
      (integral_congr_ae ((Lp.coeFn_zero R2 ∞ (volume.restrict (Ω : Set R2))).mono
        fun x hx ↦ by rw [hx, Pi.zero_apply, inner_zero_left])).trans (integral_zero R2 ℝ)
    rw [hz, mul_zero]

private def td2L1Subspace (Ω : Opens R2) : Subspace ℝ (Lp R2 1 (volume.restrict (Ω : Set R2))) where
  carrier := {g | ∃ h ∈ w1p0Submodule volume Ω 1, HasDistTD2L1 Ω h g}
  add_mem' := by
    rintro _ _ ⟨h₁, hh₁, hg₁⟩ ⟨h₂, hh₂, hg₂⟩
    exact ⟨h₁ + h₂, Submodule.add_mem _ hh₁ hh₂, HasDistTD2L1.add hg₁ hg₂⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, hasDistTD2L1_zero Ω⟩
  smul_mem' := by
    rintro c _ ⟨h, hh, hg⟩
    exact ⟨c • h, Submodule.smul_mem _ c hh, HasDistTD2L1.smul c hg⟩

private lemma exists_dual_maximizer {Ω : Opens R2} (hΩ : AdmissibleDomain Ω)
    {ψb : W1p volume Ω 1} (hψb : FiniteEnergyLifting Ω ψb)
    {g₀ : Lp R2 1 (volume.restrict (Ω : Set R2))} (hg₀ : HasDistTD2L1 Ω ψb g₀) :
    ∃ Z_star ∈ DualAdmissible Ω,
      (1 / π) * ∫ x in (Ω : Set R2), ⟪Z_star x, g₀ x⟫_ℝ =
        sInf {E : ℝ | ∃ ψ ∈ AdmissibleA Ω ψb,
          ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
            HasDistTD2L1 Ω ψ g ∧ E = denseEnergyL1 Ω g} := by
  let S : Set ℝ := {E : ℝ | ∃ ψ ∈ AdmissibleA Ω ψb,
    ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
      HasDistTD2L1 Ω ψ g ∧ E = denseEnergyL1 Ω g}
  have hA_ne : S.Nonempty := ⟨denseEnergyL1 Ω g₀, ψb, hψb.mem_admissibleA, g₀, hg₀, rfl⟩
  have hA_bdd : BddBelow S :=
    ⟨0, fun _ ⟨_, _, g, _, he⟩ ↦ by rw [he]; exact denseEnergyL1_nonneg Ω g⟩
  have hp_nn : 0 ≤ sInf S :=
    le_csInf hA_ne fun _ ⟨_, _, g, _, he⟩ ↦ by rw [he]; exact denseEnergyL1_nonneg Ω g
  by_cases hp0 : sInf S = 0
  · change ∃ Z_star ∈ DualAdmissible Ω, _ = sInf S
    rw [hp0]; exact exists_dual_maximizer_zero
  have hp_pos : 0 < sInf S := lt_of_le_of_ne hp_nn (Ne.symm hp0)
  have : IsFiniteMeasure (volume.restrict (Ω : Set R2)) := hΩ.isFiniteMeasure
  have hd_eq : ∀ s ∈ td2L1Subspace Ω, π * sInf S ≤ ‖g₀ + s‖ := fun s ⟨h, hh, hs⟩ ↦ by
    have hmem : ψb + h ∈ AdmissibleA Ω ψb :=
      mem_admissibleA_iff.mpr ⟨⟨g₀ + s, HasDistTD2L1.add hg₀ hs⟩, by rwa [add_sub_cancel_left]⟩
    have hinf_le : sInf S ≤ denseEnergyL1 Ω (g₀ + s) :=
      csInf_le hA_bdd ⟨ψb + h, hmem, g₀ + s, HasDistTD2L1.add hg₀ hs, rfl⟩
    rw [denseEnergyL1_def, ← L1.norm_eq_integral_norm] at hinf_le
    calc π * sInf S ≤ π * ((1 / π) * ‖g₀ + s‖) :=
          mul_le_mul_of_nonneg_left hinf_le Real.pi_pos.le
      _ = ‖g₀ + s‖ := by rw [← mul_assoc, one_div, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
  obtain ⟨F, hF_norm, hF_M, hF_g₀⟩ :=
    exists_hahn_banach_annihilating (td2L1Subspace Ω) g₀ (mul_pos Real.pi_pos hp_pos) hd_eq
  obtain ⟨Z_star, hZ_bd, hZ_rep⟩ := exists_lp_infty_of_dual_l1_r2 F hF_norm
  refine ⟨Z_star, mem_dualAdmissible_iff.mpr ⟨hZ_bd, fun h g hh hg ↦ ?_⟩, ?_⟩
  · exact (hZ_rep g).symm.trans (hF_M g ⟨h, hh, hg⟩)
  · change (1 / π) * ∫ x in (Ω : Set R2), ⟪Z_star x, g₀ x⟫_ℝ = sInf S
    rw [← hZ_rep g₀, hF_g₀, ← mul_assoc, one_div, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]

/-- **Proposition 5.7 (`prop:dense_duality`)**: strong duality between the relaxed collision
problem on `ℬ`, the unrelaxed problem on `𝒜`, and the dual problem on `𝒵`, together with dual
attainment, the weak Euler–Lagrange optimality certificate `(5.14)`, and complementary slackness
for every dual maximizer and every minimizer in `𝒜`. -/
theorem proposition_5_7_duality {Ω : Opens R2} (hΩ : AdmissibleDomain Ω)
    {ψb : W1p volume Ω 1} (hψb : FiniteEnergyLifting Ω ψb)
    {g₀ : Lp R2 1 (volume.restrict (Ω : Set R2))} (hg₀ : HasDistTD2L1 Ω ψb g₀) :
    let primalInf : ℝ := sInf {E : ℝ | ∃ ψ ∈ AdmissibleA Ω ψb,
      ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
        HasDistTD2L1 Ω ψ g ∧ E = denseEnergyL1 Ω g}
    let dualObj : Lp R2 ∞ (volume.restrict (Ω : Set R2)) → ℝ :=
      fun Z ↦ (1 / π) * ∫ x in (Ω : Set R2), ⟪Z x, g₀ x⟫_ℝ
    (∃ Z_star ∈ DualAdmissible Ω,
      (∀ Z ∈ DualAdmissible Ω, dualObj Z ≤ dualObj Z_star) ∧
      dualObj Z_star = primalInf ∧
      (∃ ψ_star ∈ AdmissibleB Ω ψb,
        (∀ ψ ∈ AdmissibleB Ω ψb, relaxedEnergy Ω ψ_star ≤ relaxedEnergy Ω ψ) ∧
        relaxedEnergy Ω ψ_star = primalInf)) ∧
    (∀ ψ ∈ AdmissibleA Ω ψb, ∀ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
      HasDistTD2L1 Ω ψ g →
      ((∀ ψ' ∈ AdmissibleA Ω ψb, ∀ g' : Lp R2 1 (volume.restrict (Ω : Set R2)),
          HasDistTD2L1 Ω ψ' g' → denseEnergyL1 Ω g ≤ denseEnergyL1 Ω g') ↔
        ∃ Z ∈ DualAdmissible Ω,
          ∀ᵐ x ∂volume.restrict (Ω : Set R2), ⟪Z x, g x⟫_ℝ = ‖g x‖)) ∧
    (∀ ψ ∈ AdmissibleA Ω ψb, ∀ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
      HasDistTD2L1 Ω ψ g →
      (∀ ψ' ∈ AdmissibleA Ω ψb, ∀ g' : Lp R2 1 (volume.restrict (Ω : Set R2)),
        HasDistTD2L1 Ω ψ' g' → denseEnergyL1 Ω g ≤ denseEnergyL1 Ω g') →
      ∀ Z ∈ DualAdmissible Ω,
        (∀ Z' ∈ DualAdmissible Ω, dualObj Z' ≤ dualObj Z) →
        ∀ᵐ x ∂volume.restrict (Ω : Set R2), ⟪Z x, g x⟫_ℝ = ‖g x‖) := by
  intro primalInf dualObj
  have hZ_int : ∀ (Z : Lp R2 ∞ (volume.restrict (Ω : Set R2)))
      (g : Lp R2 1 (volume.restrict (Ω : Set R2))),
      (∀ᵐ x ∂volume.restrict (Ω : Set R2), ‖Z x‖ ≤ 1) →
      IntegrableOn (fun x ↦ ⟪Z x, g x⟫_ℝ) (Ω : Set R2) volume := fun Z g hZ ↦
    (L1.integrable_coeFn g).norm.mono'
      ((Lp.aestronglyMeasurable Z).inner (Lp.aestronglyMeasurable g))
      (hZ.mono fun x hx ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx))
  have hgap_eq : ∀ (Z : Lp R2 ∞ (volume.restrict (Ω : Set R2))) (hZ : Z ∈ DualAdmissible Ω)
      (ψ : W1p volume Ω 1) (g : Lp R2 1 (volume.restrict (Ω : Set R2))),
      ψ ∈ AdmissibleA Ω ψb → HasDistTD2L1 Ω ψ g →
      denseEnergyL1 Ω g - dualObj Z =
        (1 / π) * ∫ x in (Ω : Set R2), (‖g x‖ - ⟪Z x, g x⟫_ℝ) := by
    intro Z hZ ψ g hψ hg
    have hZ_mem := mem_dualAdmissible_iff.mp hZ
    have hψ_mem := mem_admissibleA_iff.mp hψ
    have horth : ∫ x in (Ω : Set R2), ⟪Z x, (g - g₀) x⟫_ℝ = 0 :=
      hZ_mem.2 (ψ - ψb) (g - g₀) hψ_mem.2 (hg.sub hg₀)
    have hZ_eq : ∫ x in (Ω : Set R2), ⟪Z x, g x⟫_ℝ = ∫ x in (Ω : Set R2), ⟪Z x, g₀ x⟫_ℝ := by
      have hsub : ∫ x in (Ω : Set R2), ⟪Z x, (g - g₀) x⟫_ℝ =
          (∫ x in (Ω : Set R2), ⟪Z x, g x⟫_ℝ) - ∫ x in (Ω : Set R2), ⟪Z x, g₀ x⟫_ℝ := by
        rw [← integral_sub (hZ_int Z g hZ_mem.1) (hZ_int Z g₀ hZ_mem.1)]
        exact integral_congr_ae ((Lp.coeFn_sub g g₀).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.sub_apply, inner_sub_right])
      linarith
    simp only [denseEnergyL1_def, dualObj, ← hZ_eq, ← mul_sub]
    rw [integral_sub (L1.integrable_coeFn g).norm (hZ_int Z g hZ_mem.1)]
  have hweak : ∀ (Z : Lp R2 ∞ (volume.restrict (Ω : Set R2))) (hZ : Z ∈ DualAdmissible Ω)
      (ψ : W1p volume Ω 1) (g : Lp R2 1 (volume.restrict (Ω : Set R2))),
      ψ ∈ AdmissibleA Ω ψb → HasDistTD2L1 Ω ψ g →
      dualObj Z ≤ denseEnergyL1 Ω g := fun Z hZ ψ g hψ hg ↦ by
    have hZ_mem := mem_dualAdmissible_iff.mp hZ
    have hnn : 0 ≤ ∫ x in (Ω : Set R2), (‖g x‖ - ⟪Z x, g x⟫_ℝ) :=
      integral_nonneg_of_ae (hZ_mem.1.mono fun x hx ↦ sub_nonneg.mpr
        ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hx))))
    linarith [hgap_eq Z hZ ψ g hψ hg,
      mul_nonneg (show (0 : ℝ) ≤ 1 / π by positivity) hnn]
  have hA_ne : ({E : ℝ | ∃ ψ ∈ AdmissibleA Ω ψb,
      ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
        HasDistTD2L1 Ω ψ g ∧ E = denseEnergyL1 Ω g}).Nonempty :=
    ⟨denseEnergyL1 Ω g₀, ψb, hψb.mem_admissibleA, g₀, hg₀, rfl⟩
  have hA_bdd : BddBelow {E : ℝ | ∃ ψ ∈ AdmissibleA Ω ψb,
      ∃ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
        HasDistTD2L1 Ω ψ g ∧ E = denseEnergyL1 Ω g} :=
    ⟨0, fun _ ⟨_, _, g, _, he⟩ ↦ he ▸ denseEnergyL1_nonneg Ω g⟩
  have hweak_inf : ∀ Z ∈ DualAdmissible Ω, dualObj Z ≤ primalInf := fun Z hZ ↦
    le_csInf hA_ne fun _ ⟨ψ, hψ, g, hg, he⟩ ↦ he ▸ hweak Z hZ ψ g hψ hg
  obtain ⟨Z_star, hZ_mem, hZ_val⟩ := exists_dual_maximizer hΩ hψb hg₀
  obtain ⟨ψ_star, hψ_star_mem, hψ_star_min, hrelax_eq⟩ :=
    (theorem_5_6_relaxation_identity hΩ hψb).2
  have hcs_of_eq : ∀ (Z : Lp R2 ∞ (volume.restrict (Ω : Set R2))) (hZ : Z ∈ DualAdmissible Ω)
      (ψ : W1p volume Ω 1) (g : Lp R2 1 (volume.restrict (Ω : Set R2))),
      ψ ∈ AdmissibleA Ω ψb → HasDistTD2L1 Ω ψ g →
      denseEnergyL1 Ω g = primalInf → dualObj Z = primalInf →
      ∀ᵐ x ∂volume.restrict (Ω : Set R2), ⟪Z x, g x⟫_ℝ = ‖g x‖ := by
    intro Z hZ ψ g hψ hg hJ hD
    have hZ_m := mem_dualAdmissible_iff.mp hZ
    have hgap0 : ∫ x in (Ω : Set R2), (‖g x‖ - ⟪Z x, g x⟫_ℝ) = 0 := by
      have := hgap_eq Z hZ ψ g hψ hg
      rw [hJ, hD, sub_self] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (by positivity)
    exact ((integral_eq_zero_iff_of_nonneg_ae
      (hZ_m.1.mono fun x hx ↦ sub_nonneg.mpr
        ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hx))))
      ((L1.integrable_coeFn g).norm.sub (hZ_int Z g hZ_m.1))).mp hgap0).mono
      fun x hx ↦ (sub_eq_zero.mp hx).symm
  have hJ_eq_of_min : ∀ (ψ : W1p volume Ω 1) (g : Lp R2 1 (volume.restrict (Ω : Set R2))),
      ψ ∈ AdmissibleA Ω ψb → HasDistTD2L1 Ω ψ g →
      (∀ ψ' ∈ AdmissibleA Ω ψb, ∀ g' : Lp R2 1 (volume.restrict (Ω : Set R2)),
        HasDistTD2L1 Ω ψ' g' → denseEnergyL1 Ω g ≤ denseEnergyL1 Ω g') →
      denseEnergyL1 Ω g = primalInf := fun ψ g hψ hg hmin ↦
    le_antisymm
      (le_csInf hA_ne fun _ ⟨ψ', hψ', g', hg', he⟩ ↦ by rw [he]; exact hmin ψ' hψ' g' hg')
      (csInf_le hA_bdd ⟨ψ, hψ, g, hg, rfl⟩)
  refine ⟨⟨Z_star, hZ_mem, fun Z hZ ↦ (hweak_inf Z hZ).trans_eq hZ_val.symm, hZ_val,
    ψ_star, hψ_star_mem, hψ_star_min, hrelax_eq⟩, ?_, ?_⟩
  · intro ψ hψ g hg
    constructor
    · intro hmin
      exact ⟨Z_star, hZ_mem,
        hcs_of_eq Z_star hZ_mem ψ g hψ hg (hJ_eq_of_min ψ g hψ hg hmin) hZ_val⟩
    · rintro ⟨Z, hZ, hcs⟩ ψ' hψ' g' hg'
      have hgap_psi : denseEnergyL1 Ω g = dualObj Z := by
        have := hgap_eq Z hZ ψ g hψ hg
        have hz0 : ∫ x in (Ω : Set R2), (‖g x‖ - ⟪Z x, g x⟫_ℝ) = 0 :=
          (integral_congr_ae (hcs.mono fun x hx ↦ by
            rw [hx, sub_self])).trans (integral_zero R2 ℝ)
        rw [hz0, mul_zero] at this; linarith
      rw [hgap_psi]; exact hweak Z hZ ψ' g' hψ' hg'
  · intro ψ hψ g hg hmin Z hZ hZ_max
    have hZ_eq : dualObj Z = primalInf :=
      le_antisymm (hweak_inf Z hZ) (hZ_val.symm.trans_le (hZ_max Z_star hZ_mem))
    exact hcs_of_eq Z hZ ψ g hψ hg (hJ_eq_of_min ψ g hψ hg hmin) hZ_eq

/-! ### 3. Vector-Measure Pairing, Strict Convergence, and Proposition 5.8 -/

/-- Pairing `∫_Ω Z · dμ := ∫_Ω Z₀ dμ₀ + ∫_Ω Z₁ dμ₁` of a vector field on `Ω` with an
`ℝ²`-valued Radon measure on `Ω`. -/
def vectorMeasurePairingSub (Ω : Opens R2) (Z : Ω → R2) (μ : VectorMeasure Ω R2) : ℝ :=
  (∫ᵛ x : Ω, Z x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
  (∫ᵛ x : Ω, Z x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])

/-- Pairing `∫_Ω Z · dμ` for an ambient vector field `Z : R2 → R2`. -/
def vectorMeasurePairing (Ω : Opens R2) (Z : R2 → R2) (μ : VectorMeasure Ω R2) : ℝ :=
  vectorMeasurePairingSub Ω (fun x ↦ Z x.1) μ

theorem vectorMeasurePairing_def (Ω : Opens R2) (Z : R2 → R2) (μ : VectorMeasure Ω R2) :
    vectorMeasurePairing Ω Z μ =
      (∫ᵛ x : Ω, Z x.1 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
      (∫ᵛ x : Ω, Z x.1 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1]) := by
  rfl

/-- Pairing with `l1ToVectorMeasure Ω g` reduces to the Lebesgue integral `∫_Ω ⟪Z, g⟫`. -/
theorem vectorMeasurePairing_l1ToVectorMeasure {Ω : Opens R2}
    {ψ : W1p volume Ω 1} {g : Lp R2 1 (volume.restrict (Ω : Set R2))}
    (hψg : HasDistTD2L1 Ω ψ g)
    {Z : R2 → R2} (hZ_c : ContinuousOn Z (Ω : Set R2))
    {M : ℝ} (hZ_bd : ∀ x ∈ (Ω : Set R2), ‖Z x‖ ≤ M) :
    vectorMeasurePairing Ω Z (l1ToVectorMeasure Ω g) =
      ∫ x in (Ω : Set R2), ⟪Z x, g x⟫_ℝ := by
  let ν : Measure Ω := volume.comap (Subtype.val : Ω → R2)
  have hmp : MeasurePreserving (Subtype.val : Ω → R2) ν (volume.restrict (Ω : Set R2)) :=
    measurePreserving_subtype_coe Ω.isOpen.measurableSet
  have hg_sub : Integrable (fun x : Ω ↦ g x.1) ν :=
    hmp.integrable_comp_of_integrable (L1.integrable_coeFn g)
  let μ : VectorMeasure Ω R2 := ν.withDensityᵥ (fun x : Ω ↦ g x.1)
  have hcm_eq : ∀ i : Fin 2, coordSignedMeasure μ i = ν.withDensityᵥ (fun x : Ω ↦ g x.1 i) :=
    fun i ↦ by
      have hgi : Integrable (fun x : Ω ↦ g x.1 i) ν :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_sub
      ext s hs
      rw [coordSignedMeasure_apply]
      change (ν.withDensityᵥ (fun x : Ω ↦ g x.1) s) i = _
      rw [withDensityᵥ_apply hg_sub hs,
        show (ν.withDensityᵥ fun x : Ω ↦ g x.1 i) =
          ν.withDensityᵥ (fun x : Ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (g x.1)) from rfl,
        withDensityᵥ_apply ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_sub) hs]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hg_sub.integrableOn).symm
  have hμ_dist : HasDistTD2Measure Ω ψ μ := by
    have hint_pair : ∀ (i : Fin 2) (φ : 𝓓(Ω, ℝ)),
        ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i] =
          ∫ x in (Ω : Set R2), φ x * (g x i) := fun i φ ↦ by
      rw [hcm_eq i]
      have hgi : Integrable (fun x : Ω ↦ g x.1 i) ν :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_sub
      obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
      have hφ_int : (ν.withDensityᵥ (fun x : Ω ↦ g x.1 i)).Integrable (fun x : Ω ↦ φ x) :=
        VectorMeasure.integrable_withDensityᵥ_of_bound
          (φ.continuous.comp continuous_subtype_val).aestronglyMeasurable C
          (ae_of_all _ fun x ↦ hC x.1)
      rw [VectorMeasure.integral_withDensityᵥ _ hgi hφ_int]
      change ∫ x : Ω, φ x.1 * g x.1 i ∂ν = ∫ x in (Ω : Set R2), φ x * g x i
      exact hmp.integral_comp (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet)
        (fun x : R2 ↦ φ x * g x i)
    refine ⟨?_, fun φ ↦ by rw [hψg.1 φ, hint_pair 0 φ],
      fun φ ↦ by rw [hψg.2 φ, hint_pair 1 φ]⟩
    rw [VectorMeasure.hasBoundedVariation_iff]
    change (ν.withDensityᵥ (fun x : Ω ↦ g x.1)).variation Set.univ < ⊤
    rw [Measure.variation_withDensityᵥ hg_sub, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact hg_sub.hasFiniteIntegral
  have hμ_eq : l1ToVectorMeasure Ω g = μ :=
    (hasDistTD2Measure_of_hasDistTD2L1 hψg).unique hμ_dist
  rw [hμ_eq]
  have hcoord : ∀ (i : Fin 2),
      ∫ᵛ x : Ω, Z x.1 i ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i] =
        ∫ x in (Ω : Set R2), Z x i * g x i := fun i ↦ by
    have hgi : Integrable (fun x : Ω ↦ g x.1 i) ν :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_sub
    have hZi_bd : ∀ x : Ω, ‖Z x.1 i‖ ≤ max M 0 := fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_coord_le_norm (Z x.1) i).trans ((hZ_bd x.1 x.2).trans (le_max_left _ _))
    have hZi_c : Continuous (fun x : Ω ↦ Z x.1 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuousOn_iff_continuous_domRestrict.mp hZ_c)
    have hZi_int : (ν.withDensityᵥ (fun x : Ω ↦ g x.1 i)).Integrable (fun x : Ω ↦ Z x.1 i) :=
      VectorMeasure.integrable_withDensityᵥ_of_bound hZi_c.aestronglyMeasurable (max M 0)
        (ae_of_all _ hZi_bd)
    rw [hcm_eq i, VectorMeasure.integral_withDensityᵥ _ hgi hZi_int]
    change ∫ x : Ω, Z x.1 i * g x.1 i ∂ν = ∫ x in (Ω : Set R2), Z x i * g x i
    exact hmp.integral_comp (MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet)
      (fun x : R2 ↦ Z x i * g x i)
  rw [vectorMeasurePairing_def, hcoord 0, hcoord 1]
  have hi : ∀ i : Fin 2, IntegrableOn (fun x : R2 ↦ Z x i * g x i) (Ω : Set R2) volume := fun i ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (L1.integrable_coeFn g)).norm.const_mul
      (max M 0)).mono'
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        (hZ_c.aestronglyMeasurable Ω.isOpen.measurableSet)).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
          (L1.integrable_coeFn g)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          ((abs_coord_le_norm (Z x) i).trans ((hZ_bd x hx).trans (le_max_left _ _)))
          (norm_nonneg _))
  rw [← integral_add (hi 0) (hi 1)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_trunc_sub_le {v h : R2} (hh : ‖h‖ = 1) :
    ‖(max 1 ‖v‖)⁻¹ • v - h‖ ≤ 2 * ‖v - h‖ := by
  by_cases hle : ‖v‖ ≤ 1
  · rw [max_eq_left hle, inv_one, one_smul]; linarith [norm_nonneg (v - h)]
  · have hgt : 1 < ‖v‖ := not_le.mp hle
    have hpos : 0 < ‖v‖ := lt_trans zero_lt_one hgt
    rw [max_eq_right hgt.le]
    have h1 : ‖‖v‖⁻¹ • v - v‖ = ‖v‖ - 1 := by
      have : ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr (inv_lt_one_of_one_lt₀ hgt))]
      field_simp; ring
    have h2 : ‖v‖ - 1 ≤ ‖v - h‖ := by
      have := norm_sub_norm_le v h; rwa [hh] at this
    calc ‖‖v‖⁻¹ • v - h‖ = ‖(‖v‖⁻¹ • v - v) + (v - h)‖ := congrArg norm (by abel)
      _ ≤ ‖‖v‖⁻¹ • v - v‖ + ‖v - h‖ := norm_add_le _ _
      _ ≤ 2 * ‖v - h‖ := by linarith

private lemma variation_open_le_liminf_of_weakStar {Ω : Opens R2}
    {μn : ℕ → VectorMeasure Ω R2} {μ : VectorMeasure Ω R2}
    (hw : WeakStarConverges Ω μn μ)
    (hbd_var : ∃ M : ℝ, ∀ k, ((μn k).variation Set.univ).toReal ≤ M)
    {U : Set Ω} (hU : IsOpen U) :
    (μ.variation U).toReal ≤ liminf (fun k ↦ ((μn k).variation U).toReal) atTop := by
  classical
  obtain ⟨hμn_bv, hμ_bv, hws⟩ := weakStarConverges_iff.mp hw
  have : IsFiniteMeasure μ.variation := ⟨hμ_bv.variation_univ_lt_top⟩
  have : ∀ k, IsFiniteMeasure (μn k).variation := fun k ↦ ⟨(hμn_bv k).variation_univ_lt_top⟩
  obtain ⟨Mvar, hMvar⟩ := hbd_var
  have hcb_U : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ ((μn k).variation U).toReal) :=
    ⟨Mvar, fun a ha ↦ by
      obtain ⟨k, hk⟩ := (Filter.eventually_map.mp ha).exists
      have hle : ((μn k).variation U).toReal ≤ ((μn k).variation Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top ((μn k).variation) Set.univ)
          (measure_mono (subset_univ U))
      exact le_trans hk (hle.trans (hMvar k))⟩
  obtain ⟨h, hh_int, hh_unit, hh_rep⟩ := exists_rnDeriv_unit μ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmeas_U : MeasurableSet U := hU.measurableSet
  have : IsCompletelyPseudoMetrizableSpace Ω := by
    have : IsCompletelyMetrizableSpace (Ω : Set R2) := Ω.isOpen.isCompletelyMetrizableSpace
    exact inferInstance
  obtain ⟨K, hKU, hK_cpt, hK_meas⟩ :=
    hmeas_U.exists_isCompact_sdiff_lt (μ := μ.variation) (measure_ne_top μ.variation U)
      (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 6)).ne'
  have hdiff_lt : (μ.variation (U \ K)).toReal < ε / 6 := by
    rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 6)]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hK_meas
  let U_open : Opens R2 := ⟨Subtype.val '' U, Ω.isOpen.isOpenMap_subtype_val U hU⟩
  let K_U : Set U_open := (Subtype.val : U_open → R2) ⁻¹' (Subtype.val '' K)
  have hKU_cpt : IsCompact K_U := by
    have heq : (Subtype.val : U_open → R2) '' K_U = Subtype.val '' K := by
      ext x; constructor
      · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
      · intro hx; obtain ⟨y, hyK, rfl⟩ := hx; exact ⟨⟨y.1, y, hKU hyK, rfl⟩, ⟨y, hyK, rfl⟩, rfl⟩
    refine (Topology.IsInducing.subtypeVal.isCompact_iff).mpr ?_
    change IsCompact ((Subtype.val : U_open → R2) '' K_U)
    rw [heq]; exact hK_cpt.image continuous_subtype_val
  obtain ⟨χU, hχU_one, hχU_Icc⟩ := exists_cc_one_of_isCompact hKU_cpt
  let χ : Ω → ℝ := fun x ↦ if hx : x.1 ∈ (U_open : Set R2) then χU ⟨x.1, hx⟩ else 0
  have hχ_supp_U : tsupport χ ⊆ U := by
    have hKχ : IsCompact ((fun y : U_open ↦ (⟨y.1, by
        obtain ⟨z, _, hz⟩ := y.2; exact hz ▸ z.2⟩ : Ω)) '' tsupport (χU : U_open → ℝ)) :=
      χU.hasCompactSupport.isCompact.image (Continuous.subtype_mk continuous_subtype_val _)
    refine (closure_minimal ?_ hKχ.isClosed).trans ?_
    · intro x hx
      simp only [Function.mem_support, χ] at hx
      by_cases hxU : x.1 ∈ (U_open : Set R2)
      · rw [dite_eq_left hxU] at hx
        exact ⟨⟨x.1, hxU⟩, subset_tsupport _ hx, by ext; rfl⟩
      · rw [dite_eq_right hxU] at hx; exact (hx rfl).elim
    · rintro _ ⟨⟨y, z, hzU, rfl⟩, _, rfl⟩; convert hzU using 1
  have hχ_cont : Continuous χ := by
    have hcont_on : ContinuousOn χ U := by
      have he : Continuous (fun y : U ↦ (⟨y.1.1, y.1, y.2, rfl⟩ : U_open)) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : U.domRestrict χ = fun y : U ↦ χU ⟨y.1.1, y.1, y.2, rfl⟩ := by
        funext y
        change (if hx : y.1.1 ∈ (U_open : Set R2) then χU ⟨y.1.1, hx⟩ else 0) = _
        have hxU : y.1.1 ∈ (U_open : Set R2) := ⟨y.1, y.2, rfl⟩
        rw [dite_eq_left hxU]
      rw [heq]; exact χU.continuous.comp he
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ U
    · exact hcont_on.continuousAt (hU.mem_nhds hxU)
    · have hnot : x ∉ tsupport χ := fun hm ↦ hxU (hχ_supp_U hm)
      exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hnot).symm
  have hχ_cpt : HasCompactSupport χ := by
    let ι : U_open → Ω := fun y ↦ ⟨y.1, by obtain ⟨z, _, hz⟩ := y.2; exact hz ▸ z.2⟩
    have hι_c : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
    refine HasCompactSupport.of_support_subset_isCompact
      (χU.hasCompactSupport.isCompact.image hι_c) fun x hx ↦ ?_
    simp only [Function.mem_support, χ] at hx
    by_cases hxU : x.1 ∈ (U_open : Set R2)
    · rw [dite_eq_left hxU] at hx
      exact ⟨⟨x.1, hxU⟩, subset_tsupport _ hx, Subtype.ext rfl⟩
    · rw [dite_eq_right hxU] at hx; exact (hx rfl).elim
  have hχ_one_K : ∀ x ∈ K, χ x = 1 := fun x hxK ↦ by
    have hxU' : x.1 ∈ (U_open : Set R2) := ⟨x, hKU hxK, rfl⟩
    simp only [χ, dite_eq_left hxU']; exact hχU_one ⟨x.1, hxU'⟩ ⟨x, hxK, rfl⟩
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  obtain ⟨g₀, _, hg₀_int, hg₀_cont, hg₀_i⟩ :=
    hh_int.exists_hasCompactSupport_integral_sub_le (ε := ε / 6) (by linarith)
  let g : Ω → R2 := fun x ↦ (max 1 ‖χ x • g₀ x‖)⁻¹ • (χ x • g₀ x)
  have hg_cont : Continuous g := by
    have hsm := hχ_cont.smul hg₀_cont
    exact (((continuous_const.max hsm.norm).inv₀ fun x ↦
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul hsm)
  have hg_bd : ∀ x : Ω, ‖g x‖ ≤ 1 := fun x ↦ by
    have hpos : 0 < max 1 ‖χ x • g₀ x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right _ _
  have hg_supp : ∀ x : Ω, x ∉ U → g x = 0 := fun x hxU ↦ by
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (hχ_supp_U hm)
    simp [g, h0]
  have hg_c0 : ∀ i : Fin 2, Tendsto (fun x : Ω ↦ g x i) (cocompact Ω) (𝓝 0) := fun i ↦ by
    have hc : HasCompactSupport (fun x : Ω ↦ g x i) :=
      HasCompactSupport.of_support_subset_isCompact hχ_cpt.isCompact fun x hx ↦ by
        simp only [Function.mem_support] at hx
        by_contra hnot
        exact hx (by simp [g, image_eq_zero_of_notMem_tsupport hnot])
    rw [_root_.tendsto_nhds]
    intro s hs h0
    rw [Filter.mem_cocompact]
    exact ⟨tsupport (fun x : Ω ↦ g x i), hc.isCompact, fun x hx ↦ by
      simpa [image_eq_zero_of_notMem_tsupport hx] using h0⟩
  have hpair_tend : Tendsto (fun k ↦ vectorMeasurePairingSub Ω g (μn k)) atTop
      (𝓝 (vectorMeasurePairingSub Ω g μ)) := by
    have hc : ∀ i : Fin 2, Tendsto (fun k ↦
        ∫ᵛ x : Ω, g x i ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (μn k) i]) atTop
        (𝓝 (∫ᵛ x : Ω, g x i ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])) := fun i ↦
      hws ⟨fun x ↦ g x i, (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hg_cont⟩ (hg_c0 i) i
    exact (hc 0).add (hc 1)
  have hpair_le_U : ∀ k, vectorMeasurePairingSub Ω g (μn k) ≤ ((μn k).variation U).toReal :=
    fun k ↦ by
      obtain ⟨hk, hk_int, hk_unit, hk_rep⟩ := exists_rnDeriv_unit (μn k)
      change (∫ᵛ x : Ω, g x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (μn k) 0]) +
        (∫ᵛ x : Ω, g x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (μn k) 1]) ≤ _
      rw [hk_rep g hg_cont.aestronglyMeasurable ⟨1, hg_bd⟩]
      calc ∫ x : Ω, ⟪g x, hk x⟫_ℝ ∂(μn k).variation
          ≤ ∫ x : Ω, U.indicator (fun _ ↦ (1 : ℝ)) x ∂(μn k).variation := by
            refine integral_mono_ae
              ((integrable_const (1 : ℝ)).mono'
                (hg_cont.aestronglyMeasurable.inner hk_int.aestronglyMeasurable)
                (hk_unit.mono fun x hx ↦ by
                  rw [Real.norm_eq_abs]
                  exact (abs_real_inner_le_norm _ _).trans
                    ((mul_le_mul (hg_bd x) hx.le (norm_nonneg _) zero_le_one).trans_eq
                      (one_mul 1))))
              ((integrable_const (1 : ℝ)).indicator hmeas_U)
              (hk_unit.mono fun x hx ↦ ?_)
            by_cases hxU : x ∈ U
            · rw [indicator_of_mem hxU]
              exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
                ((mul_le_mul (hg_bd x) hx.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
            · rw [indicator_of_notMem hxU]; dsimp only; rw [hg_supp x hxU, inner_zero_left]
        _ = ((μn k).variation U).toReal := by
            rw [integral_indicator hmeas_U, setIntegral_const, smul_eq_mul, mul_one,
              Measure.real_def]
  have hpair_ge_U : (μ.variation U).toReal - ε ≤ vectorMeasurePairingSub Ω g μ := by
    change _ ≤ (∫ᵛ x : Ω, g x 0 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 0]) +
      (∫ᵛ x : Ω, g x 1 ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ 1])
    rw [hh_rep g hg_cont.aestronglyMeasurable ⟨1, hg_bd⟩]
    have hU_eq : (μ.variation U).toReal = ∫ x in U, ⟪h x, h x⟫_ℝ ∂μ.variation := by
      have : ∫ x in U, ⟪h x, h x⟫_ℝ ∂μ.variation = ∫ x in U, (1 : ℝ) ∂μ.variation :=
        integral_congr_ae (ae_restrict_of_ae (hh_unit.mono fun x hx ↦ by
          dsimp only; rw [real_inner_self_eq_norm_sq, hx, one_pow]))
      rw [this, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hsplit : ∫ x : Ω, ⟪g x, h x⟫_ℝ ∂μ.variation = ∫ x in U, ⟪g x, h x⟫_ℝ ∂μ.variation := by
      rw [← integral_indicator hmeas_U]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hxU : x ∈ U
      · simp [indicator_of_mem hxU]
      · simp [indicator_of_notMem hxU, hg_supp x hxU]
    rw [hU_eq, hsplit]
    have hi_h : IntegrableOn (fun x : Ω ↦ ⟪h x, h x⟫_ℝ) U μ.variation :=
      (integrable_const (1 : ℝ)).integrableOn.congr (ae_restrict_of_ae
        (hh_unit.mono fun x hx ↦ by dsimp only; rw [real_inner_self_eq_norm_sq, hx, one_pow]))
    have hi_g : IntegrableOn (fun x : Ω ↦ ⟪g x, h x⟫_ℝ) U μ.variation :=
      ((integrable_const (1 : ℝ)).mono'
        (hg_cont.aestronglyMeasurable.inner hh_int.aestronglyMeasurable)
        (hh_unit.mono fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul (hg_bd x) hx.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))))
        |>.integrableOn
    have hdiff_le : (∫ x in U, ⟪h x, h x⟫_ℝ ∂μ.variation) -
        (∫ x in U, ⟪g x, h x⟫_ℝ ∂μ.variation) ≤ ε := by
      rw [← integral_sub hi_h hi_g]
      have hdom : IntegrableOn (fun x : Ω ↦ 2 * ‖g₀ x - h x‖ +
          (U \ K).indicator (fun _ ↦ (2 : ℝ)) x) U μ.variation :=
        (((hg₀_i.sub hh_int).norm.const_mul 2).add
          ((integrable_const (2 : ℝ)).indicator (hmeas_U.diff hK_cpt.isClosed.measurableSet)))
          |>.integrableOn
      calc ∫ x in U, (⟪h x, h x⟫_ℝ - ⟪g x, h x⟫_ℝ) ∂μ.variation
          ≤ ∫ x in U, (2 * ‖g₀ x - h x‖ + (U \ K).indicator (fun _ ↦ (2 : ℝ)) x) ∂μ.variation := by
            refine integral_mono_ae (hi_h.sub hi_g) hdom ?_
            filter_upwards [ae_restrict_mem hmeas_U, ae_restrict_of_ae hh_unit] with x hxU hhu
            rw [← inner_sub_left]
            by_cases hxK : x ∈ K
            · rw [indicator_of_notMem (show x ∉ U \ K from fun hm ↦ hm.2 hxK), add_zero]
              have hg_eq : g x = (max 1 ‖g₀ x‖)⁻¹ • g₀ x := by simp [g, hχ_one_K x hxK]
              rw [hg_eq]
              have := abs_real_inner_le_norm ((max 1 ‖g₀ x‖)⁻¹ • g₀ x - h x) (h x)
              rw [hhu, mul_one] at this
              have hsub : ⟪h x - (max 1 ‖g₀ x‖)⁻¹ • g₀ x, h x⟫_ℝ =
                  -⟪(max 1 ‖g₀ x‖)⁻¹ • g₀ x - h x, h x⟫_ℝ := by
                rw [← inner_neg_left]; congr 1; abel
              rw [hsub]
              exact ((le_abs_self _).trans (by rw [abs_neg])).trans
                (this.trans (norm_trunc_sub_le hhu))
            · rw [indicator_of_mem (show x ∈ U \ K from ⟨hxU, hxK⟩)]
              have hnorm_le : ‖h x - g x‖ ≤ 2 :=
                (norm_sub_le _ _).trans (by linarith [hhu, hg_bd x])
              have := (le_abs_self _).trans (abs_real_inner_le_norm (h x - g x) (h x))
              rw [hhu, mul_one] at this
              linarith [norm_nonneg (g₀ x - h x)]
        _ = 2 * (∫ x in U, ‖g₀ x - h x‖ ∂μ.variation) + 2 * (μ.variation (U \ K)).toReal := by
            have hd1 : IntegrableOn (fun x : Ω ↦ 2 * ‖g₀ x - h x‖) U μ.variation :=
              ((hg₀_i.sub hh_int).norm.const_mul 2).integrableOn
            have hd2 : IntegrableOn (fun x : Ω ↦ (U \ K).indicator (fun _ ↦ (2 : ℝ)) x)
                U μ.variation :=
              ((integrable_const (2 : ℝ)).indicator
                (hmeas_U.diff hK_cpt.isClosed.measurableSet)).integrableOn
            rw [integral_add hd1 hd2, integral_const_mul,
              integral_indicator (hmeas_U.diff hK_cpt.isClosed.measurableSet),
              Measure.restrict_restrict (hmeas_U.diff hK_cpt.isClosed.measurableSet),
              inter_eq_self_of_subset_left sdiff_subset, setIntegral_const, smul_eq_mul,
              Measure.real_def]
            ring
        _ ≤ 2 * (∫ x : Ω, ‖h x - g₀ x‖ ∂μ.variation) + 2 * (μ.variation (U \ K)).toReal := by
            have hle_int : ∫ x in U, ‖g₀ x - h x‖ ∂μ.variation ≤
                ∫ x : Ω, ‖h x - g₀ x‖ ∂μ.variation := by
              calc ∫ x in U, ‖g₀ x - h x‖ ∂μ.variation
                  = ∫ x in U, ‖h x - g₀ x‖ ∂μ.variation :=
                    integral_congr_ae (ae_of_all _ fun x ↦ norm_sub_rev _ _)
                _ ≤ ∫ x : Ω, ‖h x - g₀ x‖ ∂μ.variation :=
                    setIntegral_le_integral (hh_int.sub hg₀_i).norm
                      (ae_of_all _ fun _ ↦ norm_nonneg _)
            linarith
        _ ≤ 2 * (ε / 6) + 2 * (ε / 6) :=
            add_le_add (mul_le_mul_of_nonneg_left hg₀_int zero_le_two)
              (mul_le_mul_of_nonneg_left hdiff_lt.le zero_le_two)
        _ ≤ ε := by linarith
    linarith
  have hlim_le : vectorMeasurePairingSub Ω g μ ≤
      liminf (fun k ↦ ((μn k).variation U).toReal) atTop := by
    rw [← hpair_tend.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hpair_le_U) hpair_tend.isBoundedUnder_ge hcb_U
  linarith

/-- Strict convergence pairing lift: if `Z` is continuous and bounded on `Ω`, `μn ⇀* μ` weakly*
in `𝓜(Ω; ℝ²)`, and `|μn|(Ω) → |μ|(Ω)`, then `∫_Ω Z · dμn → ∫_Ω Z · dμ`. -/
theorem tendsto_vectorMeasurePairing_of_strict {Ω : Opens R2}
    {μn : ℕ → VectorMeasure Ω R2} {μ : VectorMeasure Ω R2}
    (hw : WeakStarConverges Ω μn μ)
    (htv : Tendsto (fun k ↦ ((μn k).variation Set.univ).toReal) atTop
      (𝓝 ((μ.variation Set.univ).toReal)))
    {Z : R2 → R2} (hZ_c : ContinuousOn Z (Ω : Set R2))
    {M : ℝ} (hZ_bd : ∀ x ∈ (Ω : Set R2), ‖Z x‖ ≤ M) :
    Tendsto (fun k ↦ vectorMeasurePairing Ω Z (μn k)) atTop
      (𝓝 (vectorMeasurePairing Ω Z μ)) := by
  obtain ⟨hμn_bv, hμ_bv, hws⟩ := weakStarConverges_iff.mp hw
  have : IsFiniteMeasure μ.variation := ⟨hμ_bv.variation_univ_lt_top⟩
  have : ∀ k, IsFiniteMeasure (μn k).variation := fun k ↦ ⟨(hμn_bv k).variation_univ_lt_top⟩
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hZ_bd₀ : ∀ x ∈ (Ω : Set R2), ‖Z x‖ ≤ M₀ := fun x hx ↦ (hZ_bd x hx).trans (le_max_left _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (6 * (M₀ + 1))
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have : IsCompletelyPseudoMetrizableSpace Ω := by
    have : IsCompletelyMetrizableSpace (Ω : Set R2) := Ω.isOpen.isCompletelyMetrizableSpace
    exact inferInstance
  obtain ⟨K, _, hK_cpt, hK_lt_e⟩ :=
    MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := μ.variation)
      (measure_ne_top μ.variation Set.univ) (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hK_lt : (μ.variation Kᶜ).toReal < η := by
    rw [show Kᶜ = Set.univ \ K by ext x; simp, ← ENNReal.toReal_ofReal hη_pos.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hK_lt_e
  obtain ⟨χ₀, hχ₀_one, _⟩ := exists_cc_one_of_isCompact hK_cpt
  let U : Set Ω := {x | (1 / 2 : ℝ) < χ₀ x}
  have hU_open : IsOpen U := isOpen_lt continuous_const χ₀.continuous
  have hK_sub_U : K ⊆ U := fun x hx ↦ by
    change (1 / 2 : ℝ) < χ₀ x; rw [hχ₀_one x hx]; norm_num
  have hU_sub_tsupp : U ⊆ tsupport (χ₀ : Ω → ℝ) := fun x hx ↦
    subset_tsupport _ (by change χ₀ x ≠ 0; linarith [show (1 / 2 : ℝ) < χ₀ x from hx])
  obtain ⟨χ, hχ_one_tsupp, hχ_Icc⟩ := exists_cc_one_of_isCompact χ₀.hasCompactSupport.isCompact
  have hχ_one_U : ∀ x ∈ U, χ x = 1 := fun x hx ↦ hχ_one_tsupp x (hU_sub_tsupp hx)
  let Zχ : Ω → R2 := fun x ↦ χ x • Z x.1
  let Z1χ : Ω → R2 := fun x ↦ (1 - χ x) • Z x.1
  have hχ_bd : ∀ x : Ω, ‖Zχ x‖ ≤ M₀ := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_Icc x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ_Icc x).2).trans (hZ_bd₀ x.1 x.2)
  have h1χ_bd : ∀ x : Ω, ‖Z1χ x‖ ≤ M₀ := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hχ_Icc x).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (hχ_Icc x).1)).trans
      (hZ_bd₀ x.1 x.2)
  have hχZ_tend : Tendsto (fun k ↦ vectorMeasurePairingSub Ω Zχ (μn k)) atTop
      (𝓝 (vectorMeasurePairingSub Ω Zχ μ)) := by
    have hc : ∀ i : Fin 2, Tendsto (fun k ↦
        ∫ᵛ x : Ω, Zχ x i ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure (μn k) i]) atTop
        (𝓝 (∫ᵛ x : Ω, Zχ x i ∂[ContinuousLinearMap.mul ℝ ℝ; coordSignedMeasure μ i])) :=
      fun i ↦ by
        have hcont : Continuous (fun x : Ω ↦ Zχ x i) :=
          χ.continuous.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (continuousOn_iff_continuous_domRestrict.mp hZ_c))
        have hcpt : HasCompactSupport (fun x : Ω ↦ Zχ x i) :=
          HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport.isCompact fun x hx ↦
            subset_tsupport _ (mul_ne_zero_iff.mp (Function.mem_support.mp hx)).1
        exact hws ⟨_, hcont⟩ (by
          rw [_root_.tendsto_nhds]
          intro s hs h0
          rw [Filter.mem_cocompact]
          exact ⟨tsupport (fun x : Ω ↦ Zχ x i), hcpt.isCompact, fun x hx ↦ by
            simpa [image_eq_zero_of_notMem_tsupport hx] using h0⟩) i
    exact (hc 0).add (hc 1)
  have hpair_split : ∀ (ν : VectorMeasure Ω R2) [IsFiniteMeasure ν.variation],
      vectorMeasurePairing Ω Z ν - vectorMeasurePairingSub Ω Zχ ν =
      vectorMeasurePairingSub Ω Z1χ ν := fun ν _ ↦ by
    obtain ⟨hν, hhν_int, _, hν_rep⟩ := exists_rnDeriv_unit ν
    have hZc : AEStronglyMeasurable (fun x : Ω ↦ Z x.1) ν.variation :=
      (continuousOn_iff_continuous_domRestrict.mp hZ_c).aestronglyMeasurable
    have hχc : AEStronglyMeasurable Zχ ν.variation := χ.continuous.aestronglyMeasurable.smul hZc
    have h1χc : AEStronglyMeasurable Z1χ ν.variation :=
      (continuous_const.sub χ.continuous).aestronglyMeasurable.smul hZc
    rw [vectorMeasurePairing_def, vectorMeasurePairingSub, vectorMeasurePairingSub,
      hν_rep (fun x ↦ Z x.1) hZc ⟨M₀, fun x ↦ hZ_bd₀ x.1 x.2⟩,
      hν_rep Zχ hχc ⟨M₀, hχ_bd⟩, hν_rep Z1χ h1χc ⟨M₀, h1χ_bd⟩]
    have hi1 : Integrable (fun x : Ω ↦ ⟪Z x.1, hν x⟫_ℝ) ν.variation :=
      (hhν_int.norm.const_mul M₀).mono' (hZc.inner hhν_int.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hZ_bd₀ x.1 x.2) (norm_nonneg _)))
    have hi2 : Integrable (fun x : Ω ↦ ⟪Zχ x, hν x⟫_ℝ) ν.variation :=
      (hhν_int.norm.const_mul M₀).mono' (hχc.inner hhν_int.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hχ_bd x) (norm_nonneg _)))
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      change ⟪Z x.1, hν x⟫_ℝ - ⟪χ x • Z x.1, hν x⟫_ℝ = ⟪(1 - χ x) • Z x.1, hν x⟫_ℝ
      rw [← inner_sub_left, sub_smul, one_smul])
  have htail_bd : ∀ (ν : VectorMeasure Ω R2) [IsFiniteMeasure ν.variation],
      |vectorMeasurePairingSub Ω Z1χ ν| ≤ M₀ * (ν.variation Uᶜ).toReal := fun ν _ ↦ by
    obtain ⟨hν, hhν_int, hν_unit, hν_rep⟩ := exists_rnDeriv_unit ν
    have hZc : AEStronglyMeasurable (fun x : Ω ↦ Z x.1) ν.variation :=
      (continuousOn_iff_continuous_domRestrict.mp hZ_c).aestronglyMeasurable
    have h1χc : AEStronglyMeasurable Z1χ ν.variation :=
      (continuous_const.sub χ.continuous).aestronglyMeasurable.smul hZc
    rw [vectorMeasurePairingSub, hν_rep Z1χ h1χc ⟨M₀, h1χ_bd⟩]
    calc |∫ x : Ω, ⟪Z1χ x, hν x⟫_ℝ ∂ν.variation|
        ≤ ∫ x : Ω, |⟪Z1χ x, hν x⟫_ℝ| ∂ν.variation := abs_integral_le_integral_abs
      _ ≤ ∫ x : Ω, Uᶜ.indicator (fun _ ↦ M₀) x ∂ν.variation := by
          refine integral_mono_ae
            (((integrable_const M₀).mono' (h1χc.inner hhν_int.aestronglyMeasurable)
              (hν_unit.mono fun x hx ↦ by
                rw [Real.norm_eq_abs]
                exact (abs_real_inner_le_norm _ _).trans
                  ((mul_le_of_le_one_right (norm_nonneg _) hx.le).trans (h1χ_bd x)))).abs)
            ((integrable_const M₀).indicator hU_open.measurableSet.compl)
            (hν_unit.mono fun x hx ↦ ?_)
          by_cases hxU : x ∈ U
          · rw [indicator_of_notMem (show x ∉ Uᶜ from not_not.mpr hxU)]
            simp [Z1χ, hχ_one_U x hxU]
          · simp only [indicator_of_mem (show x ∈ Uᶜ from hxU)]
            exact (abs_real_inner_le_norm _ _).trans
              ((mul_le_of_le_one_right (norm_nonneg _) hx.le).trans (h1χ_bd x))
      _ = M₀ * (ν.variation Uᶜ).toReal := by
          rw [integral_indicator hU_open.measurableSet.compl, setIntegral_const,
            smul_eq_mul, Measure.real_def, mul_comm]
  have hbd_var : ∃ B : ℝ, ∀ k, ((μn k).variation Set.univ).toReal ≤ B := by
    obtain ⟨B, hB⟩ := htv.isBoundedUnder_le
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    obtain ⟨N₀, hN₀⟩ := hB
    let B₀ := if hpos : 0 < N₀ then
      (Finset.range N₀).sup' ⟨0, Finset.mem_range.mpr hpos⟩
        fun k ↦ ((μn k).variation Set.univ).toReal
      else 0
    exact ⟨max B B₀, fun k ↦ by
      by_cases hk : N₀ ≤ k
      · exact (hN₀ k hk).trans (le_max_left _ _)
      · have hpos : 0 < N₀ := lt_of_le_of_lt (Nat.zero_le k) (not_le.mp hk)
        exact (show ((μn k).variation Set.univ).toReal ≤ B₀ by
          dsimp only [B₀]; rw [dite_eq_left hpos]
          exact Finset.le_sup' (f := fun i ↦ ((μn i).variation Set.univ).toReal)
            (Finset.mem_range.mpr (not_le.mp hk))).trans (le_max_right _ _)⟩
  have hlsc_U := variation_open_le_liminf_of_weakStar hw hbd_var hU_open
  have hUK_le : (μ.variation K).toReal ≤ (μ.variation U).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hK_sub_U)
  have h_ev_U : ∀ᶠ k in atTop, (μ.variation K).toReal - η / 2 < ((μn k).variation U).toReal :=
    eventually_lt_of_lt_liminf (by linarith)
      ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun k ↦
        show ((μn k).variation U).toReal ≥ 0 from ENNReal.toReal_nonneg)⟩
  have h_ev_tot : ∀ᶠ k in atTop,
      ((μn k).variation Set.univ).toReal < (μ.variation Set.univ).toReal + η / 2 :=
    htv.eventually (Iio_mem_nhds (by linarith))
  have h_ev_χZ : ∀ᶠ k in atTop,
      |vectorMeasurePairingSub Ω Zχ (μn k) - vectorMeasurePairingSub Ω Zχ μ| < ε / 3 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hχZ_tend) (ε / 3) (by positivity)
    exact Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_ev_U.and (h_ev_tot.and h_ev_χZ))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hkU, hktot, hkχ⟩ := hN k hk
  rw [Real.dist_eq]
  have h_decomp : vectorMeasurePairing Ω Z (μn k) - vectorMeasurePairing Ω Z μ =
      (vectorMeasurePairingSub Ω Zχ (μn k) - vectorMeasurePairingSub Ω Zχ μ) +
      vectorMeasurePairingSub Ω Z1χ (μn k) - vectorMeasurePairingSub Ω Z1χ μ := by
    linarith [hpair_split (μn k), hpair_split μ]
  rw [h_decomp]
  have hμU_compl_le : (μ.variation Uᶜ).toReal ≤ (μ.variation Kᶜ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (compl_subset_compl.mpr hK_sub_U))
  have ht_mu : |vectorMeasurePairingSub Ω Z1χ μ| < ε / 6 :=
    calc _ ≤ M₀ * (μ.variation Uᶜ).toReal := htail_bd μ
      _ ≤ M₀ * (μ.variation Kᶜ).toReal := mul_le_mul_of_nonneg_left hμU_compl_le hM₀_nn
      _ ≤ M₀ * η := mul_le_mul_of_nonneg_left hK_lt.le hM₀_nn
      _ < (M₀ + 1) * η := by nlinarith [hη_pos]
      _ = ε / 6 := by dsimp only [η]; field_simp
  have hU_compl_lt : ((μn k).variation Uᶜ).toReal < 2 * η := by
    have hsum_k : ((μn k).variation U).toReal + ((μn k).variation Uᶜ).toReal =
        ((μn k).variation Set.univ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hU_open.measurableSet]
    have hsum_μ : (μ.variation K).toReal + (μ.variation Kᶜ).toReal =
        (μ.variation Set.univ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hK_cpt.isClosed.measurableSet]
    linarith
  have h_n_lt : |vectorMeasurePairingSub Ω Z1χ (μn k)| < ε / 3 :=
    calc _ ≤ M₀ * ((μn k).variation Uᶜ).toReal := htail_bd (μn k)
      _ ≤ M₀ * (2 * η) := mul_le_mul_of_nonneg_left hU_compl_lt.le hM₀_nn
      _ < (M₀ + 1) * (2 * η) := by nlinarith [hη_pos]
      _ = ε / 3 := by dsimp only [η]; field_simp; ring
  calc _ ≤ |vectorMeasurePairingSub Ω Zχ (μn k) - vectorMeasurePairingSub Ω Zχ μ| +
        |vectorMeasurePairingSub Ω Z1χ (μn k)| + |vectorMeasurePairingSub Ω Z1χ μ| := by
        linarith [abs_sub
          (vectorMeasurePairingSub Ω Zχ (μn k) - vectorMeasurePairingSub Ω Zχ μ +
            vectorMeasurePairingSub Ω Z1χ (μn k))
          (vectorMeasurePairingSub Ω Z1χ μ),
          abs_add_le
            (vectorMeasurePairingSub Ω Zχ (μn k) - vectorMeasurePairingSub Ω Zχ μ)
            (vectorMeasurePairingSub Ω Z1χ (μn k))]
    _ < ε / 3 + ε / 3 + ε / 6 := by linarith
    _ < ε := by linarith

/-- **Proposition 5.8 (`prop:dense_smooth_optimality`)**: if `Z ∈ C²(U; ℝ²)` (`U ⊇ closure Ω`)
satisfies `|Z| ≤ 1` on `closure Ω`, `smoothELOp Z = 0` in `Ω`, and `smoothBC Z ν = 0`
`μHE[1]`-a.e. on `∂*Ω`, then `∫_Ω Z · d(TD²h) = 0` for every `h ∈ W^{1,1}_0(Ω) ∩ 𝒳_T(Ω)`.
Consequently, any `ψ_* ∈ ℬ` with `∫_Ω Z · d(TD²ψ_*) = |TD²ψ_*|(Ω)` minimizes `𝒥` on `ℬ`, and
if `ψ_* ∈ 𝒜` it also minimizes `J` on `𝒜`. -/
theorem proposition_5_8_smooth_optimality {Ω : Opens R2} (hΩ : AdmissibleDomain Ω)
    {U : Set R2} (hU : IsOpen U) (hsub : closure (Ω : Set R2) ⊆ U)
    {Z : R2 → R2} (hZ : ContDiffOn ℝ 2 Z U)
    (hZ_bd : ∀ x ∈ closure (Ω : Set R2), ‖Z x‖ ≤ 1)
    (hpde : ∀ x ∈ (Ω : Set R2), smoothELOp Z x = 0)
    (hbc : ∀ᵐ y ∂(μHE[1] : Measure R2).restrict
      (TauCeti.reducedBoundary volume (⊤ : Opens R2) (Ω : Set R2)),
      smoothBC Z y (TauCeti.outerNormal volume (⊤ : Opens R2) (Ω : Set R2) y) = 0) :
    (∀ h ∈ w1p0Submodule volume Ω 1, h ∈ XT Ω →
      vectorMeasurePairing Ω Z (td2Measure Ω h) = 0) ∧
    (∀ (ψb ψ_star : W1p volume Ω 1),
      ψ_star ∈ AdmissibleB Ω ψb →
      vectorMeasurePairing Ω Z (td2Measure Ω ψ_star) =
        ((td2Measure Ω ψ_star).variation Set.univ).toReal →
      (∀ ψ ∈ AdmissibleB Ω ψb, relaxedEnergy Ω ψ_star ≤ relaxedEnergy Ω ψ) ∧
      (∀ g_star : Lp R2 1 (volume.restrict (Ω : Set R2)),
        HasDistTD2L1 Ω ψ_star g_star →
        ∀ ψ ∈ AdmissibleA Ω ψb, ∀ g : Lp R2 1 (volume.restrict (Ω : Set R2)),
          HasDistTD2L1 Ω ψ g → denseEnergyL1 Ω g_star ≤ denseEnergyL1 Ω g)) := by
  have horth : ∀ h ∈ w1p0Submodule volume Ω 1, h ∈ XT Ω →
      vectorMeasurePairing Ω Z (td2Measure Ω h) = 0 := by
    intro h hh hXT
    obtain ⟨hk, hk_prop, _, hk_ws, hk_tv, _⟩ := strict_recovery_of_mem_XT hΩ.isBounded hXT
    have hlim := tendsto_vectorMeasurePairing_of_strict hk_ws hk_tv
      ((hZ.continuousOn.mono hsub).mono subset_closure)
      (fun x hx ↦ hZ_bd x (subset_closure hx))
    have hk_zero : ∀ k, vectorMeasurePairing Ω Z (td2Measure Ω (hk k)) = 0 := fun k ↦ by
      obtain ⟨⟨gk, hgk⟩, _, hdiff⟩ := hk_prop k
      have hhk_mem : hk k ∈ w1p0Submodule volume Ω 1 := by
        have := (w1p0Submodule volume Ω 1).add_mem hdiff hh
        rwa [sub_add_cancel] at this
      rw [td2Measure_eq (hasDistTD2Measure_of_hasDistTD2L1 hgk),
        vectorMeasurePairing_l1ToVectorMeasure hgk
          ((hZ.continuousOn.mono hsub).mono subset_closure)
          (fun x hx ↦ hZ_bd x (subset_closure hx))]
      exact integral_inner_td2_eq_zero_of_smooth_BC hΩ.isLipschitz hU hsub hZ hpde hbc hhk_mem hgk
    exact tendsto_nhds_unique (hlim.congr hk_zero) tendsto_const_nhds
  refine ⟨horth, fun ψb ψ_star hψs hcs ↦ ?_⟩
  have hψs_m := mem_admissibleB_iff.mp hψs
  have hminB : ∀ ψ ∈ AdmissibleB Ω ψb, relaxedEnergy Ω ψ_star ≤ relaxedEnergy Ω ψ := by
    intro ψ hψ
    have hψ_m := mem_admissibleB_iff.mp hψ
    have hdiff_w : ψ - ψ_star ∈ w1p0Submodule volume Ω 1 := by
      have := (w1p0Submodule volume Ω 1).sub_mem hψ_m.2 hψs_m.2
      rwa [sub_sub_sub_cancel_right] at this
    have hm1 := hasDistTD2Measure_td2Measure hψ_m.1
    have hm2 := hasDistTD2Measure_td2Measure hψs_m.1
    have hbv : VectorMeasure.HasBoundedVariation (td2Measure Ω ψ - td2Measure Ω ψ_star) :=
      ⟨lt_of_le_of_lt (VectorMeasure.variation_sub_le Set.univ)
        (ENNReal.add_lt_top.mpr ⟨hm1.1.variation_univ_lt_top, hm2.1.variation_univ_lt_top⟩)⟩
    have : IsFiniteMeasure (td2Measure Ω ψ).variation := ⟨hm1.1.variation_univ_lt_top⟩
    have : IsFiniteMeasure (td2Measure Ω ψ_star).variation := ⟨hm2.1.variation_univ_lt_top⟩
    have : IsFiniteMeasure (td2Measure Ω ψ - td2Measure Ω ψ_star).variation :=
      ⟨hbv.variation_univ_lt_top⟩
    have hcoord_int : ∀ (ν : VectorMeasure Ω R2) [IsFiniteMeasure ν.variation] (i : Fin 2)
        (f : Ω → ℝ), AEStronglyMeasurable f ν.variation → (∃ B, ∀ x, |f x| ≤ B) →
        (coordSignedMeasure ν i).Integrable f := fun ν _ i f hfm ⟨B, hB⟩ ↦ by
      have : IsFiniteMeasure (coordSignedMeasure ν i).variation :=
        ⟨lt_of_le_of_lt (variation_coordSignedMeasure_le ν i Set.univ) (measure_lt_top _ _)⟩
      exact (integrable_const (max B 0)).mono'
        (hfm.mono_measure (variation_coordSignedMeasure_le ν i))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs]; exact (hB x).trans (le_max_left _ _))
    have hdiff_meas : HasDistTD2Measure Ω (ψ - ψ_star) (td2Measure Ω ψ - td2Measure Ω ψ_star) := by
      refine ⟨hbv, fun φ ↦ ?_, fun φ ↦ ?_⟩
      · have hL : ∫ x in (Ω : Set R2), W1p.value (ψ - ψ_star) x * td2Test0 Ω φ x =
            (∫ x in (Ω : Set R2), W1p.value ψ x * td2Test0 Ω φ x) -
            ∫ x in (Ω : Set R2), W1p.value ψ_star x * td2Test0 Ω φ x := by
          rw [← integral_sub (integrableOn_value_mul_cpt ψ (td2Test0_cont_cpt Ω φ))
            (integrableOn_value_mul_cpt ψ_star (td2Test0_cont_cpt Ω φ))]
          exact integral_congr_ae ((W1p.value_sub_ae ψ ψ_star).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.sub_apply, sub_mul])
        have hcm : coordSignedMeasure (td2Measure Ω ψ - td2Measure Ω ψ_star) 0 =
            coordSignedMeasure (td2Measure Ω ψ) 0 - coordSignedMeasure (td2Measure Ω ψ_star) 0 := by
          ext s hs; simp [coordSignedMeasure_apply]
        obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
        have hc : Continuous (fun x : Ω ↦ φ x.1) := φ.continuous.comp continuous_subtype_val
        rw [hL, hm1.2.1 φ, hm2.2.1 φ, hcm]
        exact (VectorMeasure.integral_sub_vectorMeasure
          (hcoord_int _ 0 _ hc.aestronglyMeasurable ⟨B, fun x ↦ hB x.1⟩)
          (hcoord_int _ 0 _ hc.aestronglyMeasurable ⟨B, fun x ↦ hB x.1⟩)).symm
      · have hL : ∫ x in (Ω : Set R2), W1p.value (ψ - ψ_star) x * td2Test1 Ω φ x =
            (∫ x in (Ω : Set R2), W1p.value ψ x * td2Test1 Ω φ x) -
            ∫ x in (Ω : Set R2), W1p.value ψ_star x * td2Test1 Ω φ x := by
          rw [← integral_sub (integrableOn_value_mul_cpt ψ (td2Test1_cont_cpt Ω φ))
            (integrableOn_value_mul_cpt ψ_star (td2Test1_cont_cpt Ω φ))]
          exact integral_congr_ae ((W1p.value_sub_ae ψ ψ_star).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.sub_apply, sub_mul])
        have hcm : coordSignedMeasure (td2Measure Ω ψ - td2Measure Ω ψ_star) 1 =
            coordSignedMeasure (td2Measure Ω ψ) 1 - coordSignedMeasure (td2Measure Ω ψ_star) 1 := by
          ext s hs; simp [coordSignedMeasure_apply]
        obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
        have hc : Continuous (fun x : Ω ↦ φ x.1) := φ.continuous.comp continuous_subtype_val
        rw [hL, hm1.2.2 φ, hm2.2.2 φ, hcm]
        exact (VectorMeasure.integral_sub_vectorMeasure
          (hcoord_int _ 1 _ hc.aestronglyMeasurable ⟨B, fun x ↦ hB x.1⟩)
          (hcoord_int _ 1 _ hc.aestronglyMeasurable ⟨B, fun x ↦ hB x.1⟩)).symm
    have h0 := horth (ψ - ψ_star) hdiff_w (mem_XT_iff.mpr ⟨_, hdiff_meas⟩)
    rw [td2Measure_eq hdiff_meas] at h0
    have hpair_eq : vectorMeasurePairing Ω Z (td2Measure Ω ψ) =
        vectorMeasurePairing Ω Z (td2Measure Ω ψ_star) := by
      have hcoord : ∀ i : Fin 2,
          ∫ᵛ x : Ω, Z x.1 i ∂[ContinuousLinearMap.mul ℝ ℝ;
              coordSignedMeasure (td2Measure Ω ψ - td2Measure Ω ψ_star) i] =
          (∫ᵛ x : Ω, Z x.1 i ∂[ContinuousLinearMap.mul ℝ ℝ;
              coordSignedMeasure (td2Measure Ω ψ) i]) -
          ∫ᵛ x : Ω, Z x.1 i ∂[ContinuousLinearMap.mul ℝ ℝ;
              coordSignedMeasure (td2Measure Ω ψ_star) i] := fun i ↦ by
        have hcm : coordSignedMeasure (td2Measure Ω ψ - td2Measure Ω ψ_star) i =
            coordSignedMeasure (td2Measure Ω ψ) i - coordSignedMeasure (td2Measure Ω ψ_star) i := by
          ext s hs; simp [coordSignedMeasure_apply]
        have hZi_c : Continuous (fun x : Ω ↦ Z x.1 i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
            (continuousOn_iff_continuous_domRestrict.mp
              ((hZ.continuousOn.mono hsub).mono subset_closure))
        have hZi_bd : ∀ x : Ω, |Z x.1 i| ≤ 1 := fun x ↦
          (abs_coord_le_norm (Z x.1) i).trans (hZ_bd x.1 (subset_closure x.2))
        rw [hcm]
        exact VectorMeasure.integral_sub_vectorMeasure
          (hcoord_int _ i _ hZi_c.aestronglyMeasurable ⟨1, hZi_bd⟩)
          (hcoord_int _ i _ hZi_c.aestronglyMeasurable ⟨1, hZi_bd⟩)
      simp only [vectorMeasurePairing_def, hcoord 0, hcoord 1] at h0 ⊢
      linarith
    have hupper : vectorMeasurePairing Ω Z (td2Measure Ω ψ) ≤
        ((td2Measure Ω ψ).variation Set.univ).toReal := by
      obtain ⟨hν, hhν_int, hν_unit, hν_rep⟩ := exists_rnDeriv_unit (td2Measure Ω ψ)
      have hZc : AEStronglyMeasurable (fun x : Ω ↦ Z x.1) (td2Measure Ω ψ).variation :=
        (continuousOn_iff_continuous_domRestrict.mp
          ((hZ.continuousOn.mono hsub).mono subset_closure)).aestronglyMeasurable
      rw [vectorMeasurePairing_def,
        hν_rep (fun x ↦ Z x.1) hZc ⟨1, fun x ↦ hZ_bd x.1 (subset_closure x.2)⟩]
      calc ∫ x : Ω, ⟪Z x.1, hν x⟫_ℝ ∂(td2Measure Ω ψ).variation
          ≤ ∫ _x : Ω, (1 : ℝ) ∂(td2Measure Ω ψ).variation := by
            refine integral_mono_ae
              ((integrable_const (1 : ℝ)).mono' (hZc.inner hhν_int.aestronglyMeasurable)
                (hν_unit.mono fun x hx ↦ by
                  rw [Real.norm_eq_abs]
                  exact (abs_real_inner_le_norm _ _).trans
                    ((mul_le_mul (hZ_bd x.1 (subset_closure x.2)) hx.le
                      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))))
              (integrable_const 1)
              (hν_unit.mono fun x hx ↦
                (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
                  ((mul_le_mul (hZ_bd x.1 (subset_closure x.2)) hx.le
                    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))))
        _ = ((td2Measure Ω ψ).variation Set.univ).toReal := by simp [Measure.real_def]
    simp only [relaxedEnergy_def]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine ⟨hminB, fun g_star hg_star ψ hψ g hg ↦ ?_⟩
  rw [← relaxedEnergy_eq_denseEnergyL1 hg_star, ← relaxedEnergy_eq_denseEnergyL1 hg]
  exact hminB ψ (admissibleA_subset_admissibleB hψ)

end Papers.arxiv_2611_07837
