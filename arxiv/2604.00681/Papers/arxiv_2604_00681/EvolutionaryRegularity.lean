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

public import Papers.arxiv_2604_00681.EvolutionaryDensity

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Slicewise Sobolev Equivalence and Parabolic `Remark 2.5`

Completes the cylindrical regularity infrastructure on `𝕋^d × (0, T)` for Section 4 (`Theorem 1.10`)
of *Weak-Strong Uniqueness for Second-Order Mean-Field Games*:

1. Slicewise equivalence for `MemCylinderSpaceW1p` and `MemCylinderSpaceW2p`
   (`MemCylinderSpaceW1p.ae_slice_memPeriodicW1p`, `memCylinderSpaceW1p_of_ae_slice_memPeriodicW1p`,
   `memCylinderSpaceW2p_of_ae_slice_memPeriodicW2p`).
2. Parabolic `Remark 2.5` distributional elliptic upgrade
   `memCylinderSpaceW2p_of_div_elliptic_weak`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open PaperLib.Analysis.PDE PaperLib.UnitAddTorus
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Slicewise Characterization of `MemCylinderSpaceW1p` and `MemCylinderSpaceW2p` -/

section SlicewiseEquivalence

private lemma exists_margin_of_tsupport_subset_Ioo {T : ℝ} (hT : 0 < T) {θ : ℝ → ℝ}
    (hcomp : HasCompactSupport θ) (hsub : tsupport θ ⊆ Set.Ioo 0 T) :
    ∃ ε > 0, ∀ t : ℝ, t ≤ ε ∨ T - ε ≤ t → θ t = 0 := by
  by_cases hne : (tsupport θ).Nonempty
  · have hcont : Continuous (fun t : ℝ ↦ min t (T - t)) :=
      continuous_id.min (continuous_const.sub continuous_id)
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hcomp.isCompact.exists_isMinOn hne hcont.continuousOn
    have hm : 0 < min t₀ (T - t₀) := lt_min (hsub ht₀_mem).1 (sub_pos.mpr (hsub ht₀_mem).2)
    refine ⟨min t₀ (T - t₀) / 2, half_pos hm, fun t ht ↦ ?_⟩
    by_cases hmem : t ∈ tsupport θ
    · have hle : min t₀ (T - t₀) ≤ min t (T - t) := ht₀_min hmem
      rcases ht with h1 | h2
      · exfalso; linarith [min_le_left t (T - t)]
      · exfalso; linarith [min_le_right t (T - t)]
    · exact image_eq_zero_of_notMem_tsupport hmem
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨T / 2, half_pos hT, fun t _ ↦ image_eq_zero_of_notMem_tsupport (by simp [hne])⟩

private lemma integral_finset_sum_loc {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    obtain ⟨h_int_s, h_eq_s⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨(hfi.add h_int_s).congr (ae_of_all _ fun a ↦ by
      dsimp only [Pi.add_apply]; rw [Finset.sum_insert hi]), ?_⟩
    simp_rw [Finset.sum_insert hi]
    rw [integral_add hfi h_int_s, h_eq_s]

private lemma hasPeriodicWeakGrad_of_ratTrigPoly_slice {d : ℕ} {T : ℝ} {u : Euc d × ℝ → ℝ}
    {g : Euc d × ℝ → Euc d} (hu : Integrable u (cylinderMeasure d T))
    (hg : Integrable g (cylinderMeasure d T))
    (h_all : ∀ (L : List ((Fin d → ℤ) × ℚ × ℚ)) (i : Fin d),
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        ∫ x in unitCube d, u (x, t) * partialDeriv i (ratTrigPoly L) x =
          -∫ x in unitCube d, ratTrigPoly L x * g (x, t) i) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      HasPeriodicWeakGrad (fun x ↦ u (x, t)) (fun x ↦ g (x, t)) := by
  have hcount : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ (L : List ((Fin d → ℤ) × ℚ × ℚ)) (i : Fin d),
        ∫ x in unitCube d, u (x, t) * partialDeriv i (ratTrigPoly L) x =
          -∫ x in unitCube d, ratTrigPoly L x * g (x, t) i := by
    rw [ae_all_iff]; intro L; rw [ae_all_iff]; exact h_all L
  have hu_sl := MemLp.ae_slice_memLp (by simp) (memLp_one_iff_integrable.mpr hu)
  have hg_sl := MemLp.ae_slice_memLp (by simp) (memLp_one_iff_integrable.mpr hg)
  filter_upwards [hcount, hu_sl, hg_sl] with t ht_eq ht_u ht_g
  have hu_int : Integrable (fun x ↦ u (x, t)) (torusMeasure d) := memLp_one_iff_integrable.mp ht_u
  have hg_int : Integrable (fun x ↦ g (x, t)) (torusMeasure d) := memLp_one_iff_integrable.mp ht_g
  refine hasPeriodicWeakGrad_of_contDiff_infty hu_int hg_int fun φ hφ ↦ ?_
  have hdiff_0 : ∀ ε > 0,
      ‖(∫ x in unitCube d, u (x, t) • ∇ φ x) + ∫ x in unitCube d, φ x • g (x, t)‖ ≤ ε := by
    intro ε hε
    let Iu : ℝ := ∫ x in unitCube d, ‖u (x, t)‖
    let Ig : ℝ := ∫ x in unitCube d, ‖g (x, t)‖
    let Cw : ℝ := Iu + Ig + 1
    have hCw : 0 < Cw := by
      have : 0 ≤ Iu := integral_nonneg fun _ ↦ norm_nonneg _
      have : 0 ≤ Ig := integral_nonneg fun _ ↦ norm_nonneg _
      linarith
    obtain ⟨L, hL⟩ := exists_ratTrigPoly_C2_close hφ (ε := ε / (2 * Cw)) (by positivity)
    have hL_cd := ratTrigPoly_isPeriodicContDiff L
    have hL_ibp : (∫ x in unitCube d, u (x, t) • ∇ (ratTrigPoly L) x) =
        -∫ x in unitCube d, ratTrigPoly L x • g (x, t) := by
      have hLHS : ∫ x in unitCube d, u (x, t) • ∇ (ratTrigPoly L) x =
          ∑ i : Fin d, (∫ x in unitCube d, u (x, t) * partialDeriv i (ratTrigPoly L) x) •
            EuclideanSpace.single i (1 : ℝ) := by
        have hfn : (fun x ↦ u (x, t) • ∇ (ratTrigPoly L) x) =
            fun x ↦ ∑ i : Fin d, (u (x, t) * partialDeriv i (ratTrigPoly L) x) •
              EuclideanSpace.single i (1 : ℝ) := by
          funext x; rw [gradient_eq_sum_partialDeriv, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
        rw [hfn, ← torusMeasure_eq, (integral_finset_sum_loc Finset.univ fun i _ ↦ ?_).2]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_smul_const, torusMeasure_eq]
        · exact (integrable_smul_periodicContDiff hu_int (isPeriodicContDiff_partialDeriv (m := 0)
            (hL_cd.of_le (WithTop.coe_le_coe.mpr le_top)) i)).smul_const _
      have hRHS : -∫ x in unitCube d, ratTrigPoly L x • g (x, t) =
          ∑ i : Fin d, (-∫ x in unitCube d, ratTrigPoly L x * g (x, t) i) •
            EuclideanSpace.single i (1 : ℝ) := by
        have hfn : (fun x ↦ ratTrigPoly L x • g (x, t)) =
            fun x ↦ ∑ i : Fin d, (ratTrigPoly L x * g (x, t) i) •
              EuclideanSpace.single i (1 : ℝ) := by
          funext x; ext j
          simp [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.single,
            Pi.single_apply]
        rw [hfn, ← torusMeasure_eq, (integral_finset_sum_loc Finset.univ fun i _ ↦ ?_).2,
          ← Finset.sum_neg_distrib]
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_smul_const, neg_smul, torusMeasure_eq]
        · exact (integrable_periodicContDiff_smul (hL_cd.of_le bot_le)
            (integrable_euc_proj hg_int i)).smul_const _
      rw [hLHS, hRHS]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [ht_eq L i]
    have hi_u1 := integrable_smul_periodicContDiff hu_int
      (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).gradient_of_one
    have hi_u2 := integrable_smul_periodicContDiff hu_int
      (hL_cd.of_le (WithTop.coe_le_coe.mpr le_top)).gradient_of_one
    have hi_g1 := integrable_periodicContDiff_smul (hφ.of_le bot_le) hg_int
    have hi_g2 := integrable_periodicContDiff_smul (hL_cd.of_le bot_le) hg_int
    have hb1 : ‖(∫ x in unitCube d, u (x, t) • ∇ φ x) -
        ∫ x in unitCube d, u (x, t) • ∇ (ratTrigPoly L) x‖ ≤ Iu * (ε / (2 * Cw)) := by
      rw [← torusMeasure_eq, ← integral_sub hi_u1 hi_u2]
      calc ‖∫ x, u (x, t) • ∇ φ x - u (x, t) • ∇ (ratTrigPoly L) x ∂torusMeasure d‖
          ≤ ∫ x, ‖u (x, t)‖ * (ε / (2 * Cw)) ∂torusMeasure d := by
            refine norm_integral_le_of_norm_le (hu_int.norm.mul_const _) (ae_of_all _ fun x ↦ ?_)
            rw [← smul_sub, norm_smul]
            exact mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using (hL x).2.1.le)
              (norm_nonneg _)
        _ = Iu * (ε / (2 * Cw)) := by rw [integral_mul_const, torusMeasure_eq]
    have hb2 : ‖(∫ x in unitCube d, φ x • g (x, t)) -
        ∫ x in unitCube d, ratTrigPoly L x • g (x, t)‖ ≤ Ig * (ε / (2 * Cw)) := by
      rw [← torusMeasure_eq, ← integral_sub hi_g1 hi_g2]
      calc ‖∫ x, φ x • g (x, t) - ratTrigPoly L x • g (x, t) ∂torusMeasure d‖
          ≤ ∫ x, ‖g (x, t)‖ * (ε / (2 * Cw)) ∂torusMeasure d := by
            refine norm_integral_le_of_norm_le (hg_int.norm.mul_const _) (ae_of_all _ fun x ↦ ?_)
            rw [← sub_smul, norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_right (by simpa [abs_sub_comm] using (hL x).1.le)
              (norm_nonneg _)).trans_eq (mul_comm _ _)
        _ = Ig * (ε / (2 * Cw)) := by rw [integral_mul_const, torusMeasure_eq]
    calc ‖(∫ x in unitCube d, u (x, t) • ∇ φ x) + ∫ x in unitCube d, φ x • g (x, t)‖
        = ‖((∫ x in unitCube d, u (x, t) • ∇ φ x) -
              ∫ x in unitCube d, u (x, t) • ∇ (ratTrigPoly L) x) +
            ((∫ x in unitCube d, φ x • g (x, t)) -
              ∫ x in unitCube d, ratTrigPoly L x • g (x, t))‖ := by
          rw [hL_ibp]; congr 1; abel
      _ ≤ Iu * (ε / (2 * Cw)) + Ig * (ε / (2 * Cw)) := (norm_add_le _ _).trans (add_le_add hb1 hb2)
      _ = (Iu + Ig) * (ε / (2 * Cw)) := by ring
      _ ≤ Cw * (ε / (2 * Cw)) :=
          mul_le_mul_of_nonneg_right (by dsimp [Cw]; linarith) (by positivity)
      _ = ε / 2 := by field_simp
      _ ≤ ε := half_le_self hε.le
  exact eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <| le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by simpa [zero_add] using hdiff_0 ε hε) (norm_nonneg _)

/-- **Slicewise characterization (forward)**: every `u ∈ L^p(0, T; W^{1,p}(𝕋^d))` has a.e.
slice `u(·, t) ∈ W^{1,p}(𝕋^d)` with weak gradient matching `cylWeakGrad T u (·, t)`. -/
theorem MemCylinderSpaceW1p.ae_slice_memPeriodicW1p {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    (_hp : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {u : Euc d × ℝ → ℝ} (hu : MemCylinderSpaceW1p T p u) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemPeriodicW1p p (fun x ↦ u (x, t)) ∧
      periodicWeakGrad (fun x ↦ u (x, t)) =ᵐ[torusMeasure d] fun x ↦ cylWeakGrad T u (x, t) := by
  have hw := hu.hasCylinderWeakGrad hT
  have hslice_u := MemLp.ae_slice_memLp hp_top hu.memLp
  have hslice_g := MemLp.ae_slice_memLp hp_top (hu.memLp_grad hT)
  have h_all : ∀ (L : List ((Fin d → ℤ) × ℚ × ℚ)) (i : Fin d),
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        ∫ x in unitCube d, u (x, t) * partialDeriv i (ratTrigPoly L) x =
          -∫ x in unitCube d, ratTrigPoly L x * cylWeakGrad T u (x, t) i := by
    intro L i
    let F : ℝ → ℝ := fun t ↦
      (∫ x in unitCube d, u (x, t) * partialDeriv i (ratTrigPoly L) x) +
        ∫ x in unitCube d, ratTrigPoly L x * cylWeakGrad T u (x, t) i
    have hL_cd := ratTrigPoly_isPeriodicContDiff L
    have hL_pdi : IsPeriodicContDiff 0 (partialDeriv i (ratTrigPoly L)) :=
      isPeriodicContDiff_partialDeriv (m := 0)
        (hL_cd.of_le (WithTop.coe_le_coe.mpr (le_top : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))) i
    have h1_cyl : Integrable (fun p : Euc d × ℝ ↦
        u p * partialDeriv i (ratTrigPoly L) p.1) (cylinderMeasure d T) := by
      simpa only [smul_eq_mul, mul_comm, Function.comp_apply] using
        integrable_smul_cylinderContDiff hw.1
          ⟨hL_pdi.1.comp contDiff_fst, fun x t k ↦ hL_pdi.2 x k⟩
    have hgi : Integrable (fun p : Euc d × ℝ ↦ cylWeakGrad T u p i) (cylinderMeasure d T) :=
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp hw.2.1).congr
        (ae_of_all _ fun p ↦ innerSL_euclideanSingle_one_apply i (cylWeakGrad T u p))
    have h2_cyl : Integrable (fun p : Euc d × ℝ ↦
        ratTrigPoly L p.1 * cylWeakGrad T u p i) (cylinderMeasure d T) := by
      simpa only [smul_eq_mul, Function.comp_apply] using integrable_smul_cylinderContDiff hgi
        ⟨(hL_cd.1.of_le bot_le).comp contDiff_fst, fun x t k ↦ hL_cd.2 x k⟩
    have hF_int : Integrable F (volume.restrict (Set.Ioo 0 T)) := by
      have h1 := Integrable.integral_prod_right
        (h1_cyl : Integrable _ ((torusMeasure d).prod (volume.restrict (Set.Ioo 0 T))))
      have h2 := Integrable.integral_prod_right
        (h2_cyl : Integrable _ ((torusMeasure d).prod (volume.restrict (Set.Ioo 0 T))))
      exact (h1.add h2).congr (ae_of_all _ fun t ↦ by simp only [F, Pi.add_apply, torusMeasure_eq])
    have hF_zero : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T → F t = 0 := by
      refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
        (IntegrableOn.locallyIntegrableOn hF_int) fun θ hθ hcomp htsupp ↦ ?_
      obtain ⟨ε, hε, hsupp⟩ := exists_margin_of_tsupport_subset_Ioo hT hcomp htsupp
      let φ : Euc d × ℝ → ℝ := fun p ↦ ratTrigPoly L p.1 * θ p.2
      have hφ_test : IsCylinderCompactTest T φ :=
        isCylinderCompactTest_prod_mul hL_cd hθ ⟨ε, hε, hsupp⟩
      have hpd_φ : ∀ p : Euc d × ℝ,
          cylPartialDeriv i φ p = θ p.2 * partialDeriv i (ratTrigPoly L) p.1 := fun p ↦ by
        dsimp [cylPartialDeriv, φ]
        rw [partialDeriv_apply, ((hL_cd.1.of_le
          (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero
          p.1 |>.hasFDerivAt.mul_const (θ p.2)).fderiv]
        simp [partialDeriv_apply, smul_eq_mul]
      have hL_int : Integrable (fun p : Euc d × ℝ ↦ u p * cylPartialDeriv i φ p)
          (cylinderMeasure d T) := by
        simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hw.1
          ((hφ_test.1.of_le
            (WithTop.coe_le_coe.mpr (le_top : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i)
      have hR_int : Integrable (fun p : Euc d × ℝ ↦ φ p * cylWeakGrad T u p i)
          (cylinderMeasure d T) := by
        simpa only [smul_eq_mul, mul_comm] using
          integrable_smul_cylinderContDiff hgi (hφ_test.1.of_le bot_le)
      have hsum_zero : ∫ p in cylinderSet d T,
          (u p * cylPartialDeriv i φ p + φ p * cylWeakGrad T u p i) = 0 := by
        rw [setIntegral_cylinderSet_eq_cylinder, integral_add hL_int hR_int,
          ← setIntegral_cylinderSet_eq_cylinder, ← setIntegral_cylinderSet_eq_cylinder,
          hw.integral_mul_cylPartialDeriv hφ_test i]
        ring
      have hprod_sum : Integrable (fun p : Euc d × ℝ ↦
          θ p.2 * (u p * partialDeriv i (ratTrigPoly L) p.1 +
            ratTrigPoly L p.1 * cylWeakGrad T u p i)) (cylinderMeasure d T) :=
        (hL_int.add hR_int).congr (ae_of_all _ fun p ↦ by
          dsimp only [Pi.add_apply]; rw [hpd_φ p]; dsimp [φ]; ring)
      have h_eq : ∫ p in cylinderSet d T,
            (u p * cylPartialDeriv i φ p + φ p * cylWeakGrad T u p i) =
          ∫ t in Set.Ioo 0 T, θ t • F t := by
        have hcongr : ∫ p, (u p * cylPartialDeriv i φ p + φ p * cylWeakGrad T u p i)
              ∂cylinderMeasure d T =
            ∫ p, θ p.2 * (u p * partialDeriv i (ratTrigPoly L) p.1 +
              ratTrigPoly L p.1 * cylWeakGrad T u p i) ∂cylinderMeasure d T :=
          integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [hpd_φ p]; dsimp [φ]; ring)
        rw [setIntegral_cylinderSet_eq_cylinder, hcongr, ← setIntegral_cylinderSet_eq_cylinder,
          integral_cylinderSet_eq hprod_sum]
        refine integral_congr_ae ?_
        have h1_sl := ((integrable_prod_iff' h1_cyl.aestronglyMeasurable).mp h1_cyl).1
        have h2_sl := ((integrable_prod_iff' h2_cyl.aestronglyMeasurable).mp h2_cyl).1
        filter_upwards [h1_sl, h2_sl] with t ht1 ht2
        have hsum_t : ∫ x, θ t * (u (x, t) * partialDeriv i (ratTrigPoly L) x +
            ratTrigPoly L x * cylWeakGrad T u (x, t) i) ∂torusMeasure d =
            ∫ x, θ t * (u (x, t) * partialDeriv i (ratTrigPoly L) x) +
              θ t * (ratTrigPoly L x * cylWeakGrad T u (x, t) i) ∂torusMeasure d :=
          integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        rw [← torusMeasure_eq, hsum_t, integral_add (ht1.const_mul _) (ht2.const_mul _),
          integral_const_mul, integral_const_mul, ← mul_add]
        simp [F, torusMeasure_eq]
      have hcomp_zero : ∀ t ∉ Set.Ioo 0 T, θ t • F t = 0 := fun t ht ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (htsupp hm))]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_zero, ← h_eq, hsum_zero]
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hF_zero] with t ht hmem
    exact eq_neg_of_add_eq_zero_left (ht hmem)
  have hwg := hasPeriodicWeakGrad_of_ratTrigPoly_slice hw.1 hw.2.1 h_all
  filter_upwards [hslice_u, hslice_g, hwg] with t htu htg htw
  exact ⟨memPeriodicW1p_mk htu htg htw, htw.periodicWeakGrad_ae_eq⟩

private lemma memLp_iff_integrable_norm_rpow_loc {α E : Type*} {m0 : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    MemLp f p μ ↔ Integrable (fun z ↦ ‖f z‖ ^ p.toReal) μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hm : AEStronglyMeasurable (fun z ↦ ‖f z‖ ^ p.toReal) μ :=
    (hf.norm.aemeasurable.pow_const p.toReal).aestronglyMeasurable
  have hfin : (∫⁻ z, ‖‖f z‖ ^ p.toReal‖ₑ ∂μ) = ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂μ := lintegral_congr
    fun z ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  have hiff : eLpNorm f p μ < (∞ : ℝ≥0∞) ↔ HasFiniteIntegral (fun z ↦ ‖f z‖ ^ p.toReal) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf, HasFiniteIntegral, hfin,
      ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp_pos)]
  exact ⟨fun h ↦ ⟨hm, hiff.mp (memLp_iff.mp h)⟩,
    fun h ↦ memLp_iff.mpr (hiff.mpr h.hasFiniteIntegral)⟩

private lemma memLp_cylinder_of_slice_bound {d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ (∞ : ℝ≥0∞)) {F : Euc d × ℝ → E}
    (hF_asm : AEStronglyMeasurable F (cylinderMeasure d T))
    (hF_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemLp (fun x ↦ F (x, t)) p (torusMeasure d))
    {B : ℝ → ℝ} (hB_int : Integrable (fun t ↦ B t ^ p.toReal) (volume.restrict (Set.Ioo 0 T)))
    (hF_bd : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (eLpNorm (fun x ↦ F (x, t)) p (torusMeasure d)).toReal ^ p.toReal ≤ B t ^ p.toReal) :
    MemLp F p (cylinderMeasure d T) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpow_asm : AEStronglyMeasurable (fun z : Euc d × ℝ ↦ ‖F z‖ ^ p.toReal)
      (cylinderMeasure d T) := (hF_asm.norm.aemeasurable.pow_const p.toReal).aestronglyMeasurable
  have hslice_int : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x ↦ ‖F (x, t)‖ ^ p.toReal) (torusMeasure d) := by
    have hax := hF_asm.prodMk_right
    filter_upwards [hF_sl, hax] with t htm hta
    exact (memLp_iff_integrable_norm_rpow_loc hp0 hp_top hta).mp htm
  have hnorm_asm : AEStronglyMeasurable
      (fun t : ℝ ↦ ∫ x in unitCube d, ‖‖F (x, t)‖ ^ p.toReal‖)
      (volume.restrict (Set.Ioo 0 T)) := by
    have hsw : AEStronglyMeasurable (fun q : ℝ × Euc d ↦ ‖‖F (q.2, q.1)‖ ^ p.toReal‖)
        ((volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)) :=
      hpow_asm.norm.comp_measurePreserving Measure.measurePreserving_swap
    simpa only [torusMeasure_eq] using hsw.integral_prod_right'
  have hbd_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ‖∫ x in unitCube d, ‖‖F (x, t)‖ ^ p.toReal‖‖ ≤ B t ^ p.toReal := by
    have hax := hF_asm.prodMk_right
    filter_upwards [hslice_int, hax, hF_bd] with t ht_i ht_m ht_b
    have heq_t : ∫ x in unitCube d, ‖‖F (x, t)‖ ^ p.toReal‖ =
        (eLpNorm (fun x ↦ F (x, t)) p (torusMeasure d)).toReal ^ p.toReal := by
      have h_eq := ofReal_integral_eq_lintegral_ofReal ht_i
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
      have h_enorm : (∫⁻ x, ENNReal.ofReal (‖F (x, t)‖ ^ p.toReal) ∂torusMeasure d) =
          ∫⁻ x, ‖F (x, t)‖ₑ ^ p.toReal ∂torusMeasure d := lintegral_congr fun x ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top ht_m, ← ENNReal.toReal_rpow, one_div,
        Real.rpow_inv_rpow ENNReal.toReal_nonneg hp_pos.ne', ← h_enorm, ← h_eq,
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _),
        torusMeasure_eq]
      exact setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    rw [heq_t, Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    exact ht_b
  have houter : Integrable (fun t : ℝ ↦ ∫ x in unitCube d, ‖‖F (x, t)‖ ^ p.toReal‖)
      (volume.restrict (Set.Ioo 0 T)) := hB_int.mono' hnorm_asm hbd_ae
  have hprod : Integrable (fun z : Euc d × ℝ ↦ ‖F z‖ ^ p.toReal) (cylinderMeasure d T) :=
    (integrable_prod_iff' hpow_asm).mpr ⟨hslice_int, by simpa only [torusMeasure_eq] using houter⟩
  exact (memLp_iff_integrable_norm_rpow_loc hp0 hp_top hF_asm).mpr hprod

private lemma tendsto_integral_smul_cylinder_of_tendsto_Lp {d : ℕ} {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} [hpFact : Fact (1 ≤ p)] {ψ : Euc d × ℝ → ℝ} (hψ : IsCylinderContDiff T 0 ψ)
    {F : ℕ → Euc d × ℝ → E} (hF_mem : ∀ n, MemLp (F n) p (cylinderMeasure d T))
    {gLp : Lp E p (cylinderMeasure d T)}
    (htend : Tendsto (fun n ↦ (hF_mem n).toLp (F n)) atTop (𝓝 gLp)) :
    Tendsto (fun n ↦ ∫ q in cylinderSet d T, ψ q • F n q) atTop
      (𝓝 (∫ q in cylinderSet d T, ψ q • gLp q)) := by
  have hp1 : 1 ≤ p := hpFact.out
  obtain ⟨M, hM, hbd⟩ := hψ.bounded_on_Icc
  let C_T : ℝ := (ENNReal.ofReal T ^ (1 - p.toReal⁻¹)).toReal
  have hmono_norm : ∀ n, ∫ q in cylinderSet d T, ‖F n q - gLp q‖ ≤
      C_T * ‖(hF_mem n).toLp (F n) - gLp‖ := fun n ↦ by
    have hdiff_mem := (hF_mem n).sub (Lp.memLp gLp)
    have h1 : MemLp (fun q ↦ F n q - gLp q) 1 (cylinderMeasure d T) := hdiff_mem.mono_exponent hp1
    have hmono := eLpNorm_mono_exponent_cylinderMeasure hT.le hp1 hdiff_mem.aestronglyMeasurable
    have heq_toLp : eLpNorm (fun q ↦ F n q - gLp q) p (cylinderMeasure d T) =
        eLpNorm (↑((hF_mem n).toLp (F n) - gLp) : Euc d × ℝ → E) p (cylinderMeasure d T) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hF_mem n).coeFn_toLp, Lp.coeFn_sub ((hF_mem n).toLp (F n)) gLp]
        with q hq1 hq2
      rw [Pi.sub_apply] at hq2
      rw [hq2, hq1]
    have hl1 : ∫ q in cylinderSet d T, ‖F n q - gLp q‖ =
        (eLpNorm (fun q ↦ F n q - gLp q) 1 (cylinderMeasure d T)).toReal := by
      rw [setIntegral_cylinderSet_eq_cylinder,
        eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable]
      have h1_int := (memLp_one_iff_integrable.mp h1).norm
      have h_eq := ofReal_integral_eq_lintegral_ofReal h1_int (ae_of_all _ fun _ ↦ norm_nonneg _)
      have h_enorm : (∫⁻ q, ENNReal.ofReal ‖F n q - gLp q‖ ∂cylinderMeasure d T) =
          ∫⁻ q, ‖F n q - gLp q‖ₑ ∂cylinderMeasure d T := lintegral_congr fun q ↦ ofReal_norm _
      rw [← h_enorm, ← h_eq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [hl1, Lp.norm_def, ← heq_toLp]
    have hfin1 : eLpNorm (fun q ↦ F n q - gLp q) p (cylinderMeasure d T) < (∞ : ℝ≥0∞) :=
      hdiff_mem.eLpNorm_lt_top
    have hexp_nn : 0 ≤ 1 - p.toReal⁻¹ := by
      by_cases hptop : p = (∞ : ℝ≥0∞)
      · simp [hptop]
      · have h1_le : 1 ≤ p.toReal := by
          simpa [ENNReal.toReal_one] using ENNReal.toReal_mono hptop hp1
        have hinv_le : p.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
        linarith
    have hfin2 : ENNReal.ofReal T ^ (1 - p.toReal⁻¹) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg hexp_nn ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_one, inv_one] at hmono
    have hle_real := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin2 hfin1.ne) hmono
    rwa [ENNReal.toReal_mul] at hle_real
  have hnorm_tend : Tendsto (fun n ↦ M * (C_T * ‖(hF_mem n).toLp (F n) - gLp‖)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n ↦ ‖(hF_mem n).toLp (F n) - gLp‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htend
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul ht0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm_tend
  have hi1 := integrable_smul_cylinderContDiff
    ((hF_mem n).mono_exponent hp1 |>.integrable le_rfl) hψ
  have hi2 := integrable_smul_cylinderContDiff
    ((Lp.memLp gLp).mono_exponent hp1 |>.integrable le_rfl) hψ
  rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder,
    ← integral_sub hi1 hi2]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ q, ‖ψ q • F n q - ψ q • gLp q‖ ∂cylinderMeasure d T
      ≤ ∫ q, M * ‖F n q - gLp q‖ ∂cylinderMeasure d T := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (((hF_mem n).sub (Lp.memLp gLp) |>.mono_exponent hp1 |>.integrable le_rfl).norm.const_mul
            M) ?_
        have hmem_ae : ∀ᵐ q ∂cylinderMeasure d T, q ∈ cylinderSet d T := by
          rw [cylinderMeasure_eq_restrict]
          exact ae_restrict_mem (measurableSet_cylinderSet d T)
        filter_upwards [hmem_ae] with q hq
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbd q.1 q.2 (Set.Ioo_subset_Icc_self hq.2))
          (norm_nonneg _)
    _ = M * ∫ q in cylinderSet d T, ‖F n q - gLp q‖ := by
        rw [integral_const_mul, setIntegral_cylinderSet_eq_cylinder]
    _ ≤ M * (C_T * ‖(hF_mem n).toLp (F n) - gLp‖) := mul_le_mul_of_nonneg_left (hmono_norm n) hM

private lemma exists_joint_memLp_of_slice_approx {d : ℕ} {T : ℝ} (_hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E]
    {p : ℝ≥0∞} [hpFact : Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞))
    (F : ℕ → Euc d × ℝ → E) (hF_asm : ∀ n, AEStronglyMeasurable (F n) (cylinderMeasure d T))
    (FStar : ℝ → Euc d → E) (B : ℝ → ℝ) (hB : MemLp B p (volume.restrict (Set.Ioo 0 T)))
    (hB_nn : ∀ t, 0 ≤ B t)
    (hF_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (FStar t) p (torusMeasure d) ∧
      (∀ n, MemLp (fun x ↦ F n (x, t)) p (torusMeasure d) ∧
        (eLpNorm (fun x ↦ F n (x, t)) p (torusMeasure d)).toReal ≤ B t) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ F n (x, t) - FStar t x) p (torusMeasure d)).toReal)
        atTop (𝓝 0)) :
    ∃ (g : Euc d × ℝ → E) (_hg : MemLp g p (cylinderMeasure d T))
      (gLp : Lp E p (cylinderMeasure d T)) (hF_mem : ∀ n, MemLp (F n) p (cylinderMeasure d T)),
      Tendsto (fun n ↦ (hF_mem n).toLp (F n)) atTop (𝓝 gLp) ∧ g =ᵐ[cylinderMeasure d T] gLp := by
  have hp1 : 1 ≤ p := hpFact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hB_pow : Integrable (fun t ↦ B t ^ p.toReal) (volume.restrict (Set.Ioo 0 T)) :=
    ((memLp_iff_integrable_norm_rpow_loc hp0 hp_top hB.aestronglyMeasurable).mp hB).congr
      (ae_of_all _ fun t ↦ by dsimp only; rw [Real.norm_of_nonneg (hB_nn t)])
  have h2B_pow : Integrable (fun t ↦ (2 * B t) ^ p.toReal) (volume.restrict (Set.Ioo 0 T)) :=
    ((memLp_iff_integrable_norm_rpow_loc hp0 hp_top
      (hB.const_smul (2 : ℝ)).aestronglyMeasurable).mp (hB.const_smul (2 : ℝ))).congr
      (ae_of_all _ fun t ↦ by
        dsimp only
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg two_pos.le (hB_nn t))])
  have hF_mem : ∀ n, MemLp (F n) p (cylinderMeasure d T) := fun n ↦
    memLp_cylinder_of_slice_bound hp0 hp_top (hF_asm n)
      (hF_sl.mono fun _ ht ↦ (ht.2.1 n).1) hB_pow
      (hF_sl.mono fun t ht ↦ Real.rpow_le_rpow ENNReal.toReal_nonneg (ht.2.1 n).2 hp_pos.le)
  let D : ℕ → ℕ → ℝ → ℝ := fun m n t ↦
    (eLpNorm (fun x ↦ (F m - F n) (x, t)) p (torusMeasure d)).toReal ^ p.toReal
  have hslice_sub : ∀ m n t,
      (fun x ↦ (F m - F n) (x, t)) = (fun x ↦ F m (x, t)) - (fun x ↦ F n (x, t)) :=
    fun _ _ _ ↦ rfl
  have hslice_tri : ∀ m n t,
      (fun x ↦ (F m - F n) (x, t)) =
        (fun x ↦ F m (x, t) - FStar t x) - (fun x ↦ F n (x, t) - FStar t x) := fun m n t ↦ by
    funext x; dsimp only [Pi.sub_apply]; abel
  have hD_sl : ∀ m n, Integrable (D m n) (volume.restrict (Set.Ioo 0 T)) ∧
      ∫ t in Set.Ioo 0 T, D m n t =
        (eLpNorm (F m - F n) p (cylinderMeasure d T)).toReal ^ p.toReal :=
    fun m n ↦ MemLp.eLpNorm_slice_memLp hp0 hp_top ((hF_mem m).sub (hF_mem n))
  have hD_bd : ∀ m n, ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), D m n t ≤ (2 * B t) ^ p.toReal := by
    intro m n
    filter_upwards [hF_sl] with t ht
    have htri :
        (eLpNorm (fun x ↦ (F m - F n) (x, t)) p (torusMeasure d)).toReal ≤ 2 * B t := by
      rw [hslice_sub m n t]
      have h1 : eLpNorm ((fun x ↦ F m (x, t)) - (fun x ↦ F n (x, t))) p (torusMeasure d) ≤
          eLpNorm (fun x ↦ F m (x, t)) p (torusMeasure d) +
            eLpNorm (fun x ↦ F n (x, t)) p (torusMeasure d) := eLpNorm_sub_le hp1
      have hfin : eLpNorm (fun x ↦ F m (x, t)) p (torusMeasure d) +
          eLpNorm (fun x ↦ F n (x, t)) p (torusMeasure d) < (∞ : ℝ≥0∞) :=
        ENNReal.add_lt_top.mpr ⟨(ht.2.1 m).1.eLpNorm_lt_top, (ht.2.1 n).1.eLpNorm_lt_top⟩
      calc (eLpNorm ((fun x ↦ F m (x, t)) - (fun x ↦ F n (x, t))) p (torusMeasure d)).toReal
          ≤ (eLpNorm (fun x ↦ F m (x, t)) p (torusMeasure d) +
              eLpNorm (fun x ↦ F n (x, t)) p (torusMeasure d)).toReal :=
            ENNReal.toReal_mono hfin.ne h1
        _ = (eLpNorm (fun x ↦ F m (x, t)) p (torusMeasure d)).toReal +
              (eLpNorm (fun x ↦ F n (x, t)) p (torusMeasure d)).toReal :=
            ENNReal.toReal_add (ht.2.1 m).1.eLpNorm_lt_top.ne (ht.2.1 n).1.eLpNorm_lt_top.ne
        _ ≤ B t + B t := add_le_add (ht.2.1 m).2 (ht.2.1 n).2
        _ = 2 * B t := by ring
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg htri hp_pos.le
  let T_seq : ℕ → ℝ → ℝ := fun k t ↦ ⨆ q : ℕ × ℕ, D (k + q.1) (k + q.2) t
  have hT_asm : ∀ k, AEStronglyMeasurable (T_seq k) (volume.restrict (Set.Ioo 0 T)) := fun k ↦
    (AEMeasurable.iSup fun q : ℕ × ℕ ↦
      (hD_sl (k + q.1) (k + q.2)).1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hD_all : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ (m n : ℕ), D m n t ≤ (2 * B t) ^ p.toReal :=
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun n ↦ hD_bd m n
  have hT_bd_all : ∀ k, ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ‖T_seq k t‖ ≤ (2 * B t) ^ p.toReal := fun k ↦ by
    filter_upwards [hD_all] with t ht
    have hnn : 0 ≤ T_seq k t := Real.iSup_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact Real.iSup_le (fun q ↦ ht (k + q.1) (k + q.2))
      (Real.rpow_nonneg (mul_nonneg two_pos.le (hB_nn t)) _)
  have hT_tend_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Tendsto (fun k ↦ T_seq k t) atTop (𝓝 0) := by
    filter_upwards [hF_sl, hD_all] with t ht _
    rw [Metric.tendsto_atTop]
    intro η hη
    have hη_rt : 0 < (η / 2) ^ (1 / p.toReal) / 2 := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht.2.2 _ hη_rt
    refine ⟨N, fun k hk ↦ ?_⟩
    have hq_le : ∀ q : ℕ × ℕ, D (k + q.1) (k + q.2) t ≤ η / 2 := fun q ↦ by
      have h1 := hN (k + q.1) (by omega)
      have h2 := hN (k + q.2) (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h1 h2
      have hm1 : MemLp (fun x ↦ F (k + q.1) (x, t) - FStar t x) p (torusMeasure d) :=
        ((ht.2.1 (k + q.1)).1).sub ht.1
      have hm2 : MemLp (fun x ↦ F (k + q.2) (x, t) - FStar t x) p (torusMeasure d) :=
        ((ht.2.1 (k + q.2)).1).sub ht.1
      have htri : (eLpNorm (fun x ↦ (F (k + q.1) - F (k + q.2)) (x, t)) p
          (torusMeasure d)).toReal ≤ (η / 2) ^ (1 / p.toReal) := by
        rw [hslice_tri (k + q.1) (k + q.2) t]
        have hle := ENNReal.toReal_mono
          (ENNReal.add_lt_top.mpr ⟨hm1.eLpNorm_lt_top, hm2.eLpNorm_lt_top⟩).ne
          (eLpNorm_sub_le (f := fun x ↦ F (k + q.1) (x, t) - FStar t x)
            (g := fun x ↦ F (k + q.2) (x, t) - FStar t x) hp1)
        rw [ENNReal.toReal_add hm1.eLpNorm_lt_top.ne hm2.eLpNorm_lt_top.ne] at hle
        linarith
      calc D (k + q.1) (k + q.2) t ≤ ((η / 2) ^ (1 / p.toReal)) ^ p.toReal :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg htri hp_pos.le
        _ = η / 2 := by rw [one_div, Real.rpow_inv_rpow (half_pos hη).le hp_pos.ne']
    have hnn : 0 ≤ T_seq k t := Real.iSup_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact (Real.iSup_le hq_le (half_pos hη).le).trans_lt (half_lt_self hη)
  have hT_int_tend : Tendsto (fun k ↦ ∫ t in Set.Ioo 0 T, T_seq k t) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
      (fun t ↦ (2 * B t) ^ p.toReal) hT_asm h2B_pow hT_bd_all hT_tend_ae
    simpa only [integral_zero] using h0
  have hT_int : ∀ k, Integrable (T_seq k) (volume.restrict (Set.Ioo 0 T)) := fun k ↦
    h2B_pow.mono' (hT_asm k) (hT_bd_all k)
  have hcauchy : CauchySeq (fun n ↦ (hF_mem n).toLp (F n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT_int_tend ((ε / 2) ^ p.toReal) (by positivity)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    have hDN : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), D m k t ≤ T_seq N t := by
      filter_upwards [hD_all] with t ht
      have hbdd : BddAbove (Set.range fun q : ℕ × ℕ ↦ D (N + q.1) (N + q.2) t) :=
        ⟨(2 * B t) ^ p.toReal, fun _ ⟨q, hq⟩ ↦ hq ▸ ht (N + q.1) (N + q.2)⟩
      have hmk : D m k t = D (N + (m - N)) (N + (k - N)) t := by
        rw [Nat.add_sub_cancel' hm, Nat.add_sub_cancel' hk]
      rw [hmk]
      exact le_ciSup hbdd (m - N, k - N)
    have hpow_lt : (eLpNorm (F m - F k) p (cylinderMeasure d T)).toReal ^ p.toReal <
        (ε / 2) ^ p.toReal := by
      rw [← (hD_sl m k).2]
      calc ∫ t in Set.Ioo 0 T, D m k t
          ≤ ∫ t in Set.Ioo 0 T, T_seq N t :=
            integral_mono_ae (hD_sl m k).1 (hT_int N) hDN
        _ < (ε / 2) ^ p.toReal := by
            have hnn : 0 ≤ ∫ t in Set.Ioo 0 T, T_seq N t :=
              integral_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
                Real.rpow_nonneg ENNReal.toReal_nonneg _
            have h := hN N le_rfl
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
            exact h
    have heq_lp : ‖(hF_mem m).toLp (F m) - (hF_mem k).toLp (F k)‖ =
        (eLpNorm (F m - F k) p (cylinderMeasure d T)).toReal := by
      rw [Lp.norm_def]
      congr 1
      exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hF_mem m).coeFn_toLp.sub
        (hF_mem k).coeFn_toLp))
    have hnorm_le : ‖(hF_mem m).toLp (F m) - (hF_mem k).toLp (F k)‖ < ε / 2 := by
      rw [heq_lp]
      exact lt_of_not_ge fun hnot ↦
        not_le.mpr hpow_lt (Real.rpow_le_rpow (half_pos hε).le hnot hp_pos.le)
    rw [dist_eq_norm]
    exact hnorm_le.trans (half_lt_self hε)
  obtain ⟨gLp, hgLp⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨gLp, Lp.memLp gLp, gLp, hF_mem, hgLp, ae_of_all _ fun _ ↦ rfl⟩

private lemma inv_nat_succ_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

private def sliceMollSeq {d : ℕ} (u : Euc d × ℝ → ℝ) (n : ℕ) (q : Euc d × ℝ) : ℝ :=
  periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, q.2)) q.1

private def sliceGradMollSeq {d : ℕ} (u : Euc d × ℝ → ℝ) (n : ℕ) (q : Euc d × ℝ) : Euc d :=
  ∇ (periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, q.2))) q.1

private def sliceHessMollSeq {d : ℕ} (u : Euc d × ℝ → ℝ) (n : ℕ) (q : Euc d × ℝ) :
    Fin d → Fin d → ℝ := fun i j ↦
  partialDeriv j (partialDeriv i
    (periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, q.2)))) q.1

private lemma tendsto_toLp_periodicMollify_cylinder {d : ℕ} {T : ℝ} (_hT : 0 < T)
    {p : ℝ≥0∞} [hpFact : Fact (1 ≤ p)] (hp_top : p ≠ (∞ : ℝ≥0∞)) {u : Euc d × ℝ → ℝ}
    (hu : MemLp u p (cylinderMeasure d T)) :
    ∃ hu_mem : ∀ n, MemLp (sliceMollSeq u n) p (cylinderMeasure d T),
      Tendsto (fun n ↦ (hu_mem n).toLp (sliceMollSeq u n)) atTop (𝓝 (hu.toLp u)) := by
  have hp1 : 1 ≤ p := hpFact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hu_int := (hu.mono_exponent hp1).integrable le_rfl
  have hu_sl := MemLp.ae_slice_memLp hp_top hu
  have hB_pow := MemLp.eLpNorm_slice_memLp hp0 hp_top hu
  have hu_asm : ∀ n, AEStronglyMeasurable (sliceMollSeq u n) (cylinderMeasure d T) := fun n ↦
    aestronglyMeasurable_periodicMollify_cylinder (inv_nat_succ_pos n) hu_int
  have hu_mem : ∀ n, MemLp (sliceMollSeq u n) p (cylinderMeasure d T) := fun n ↦
    memLp_cylinder_of_slice_bound hp0 hp_top (hu_asm n)
      (hu_sl.mono fun _ ht ↦ memLp_periodicMollify hp1 (inv_nat_succ_pos n) ht) hB_pow.1
      (hu_sl.mono fun t ht ↦ Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ht.eLpNorm_lt_top.ne
          (eLpNorm_periodicMollify_le hp1 (inv_nat_succ_pos n) ht))
        hp_pos.le)
  refine ⟨hu_mem, ?_⟩
  have hD_sl := fun n ↦ MemLp.eLpNorm_slice_memLp hp0 hp_top ((hu_mem n).sub hu)
  have h2_int : Integrable (fun t ↦
      (2 : ℝ) ^ p.toReal * (eLpNorm (fun x ↦ u (x, t)) p (torusMeasure d)).toReal ^ p.toReal)
      (volume.restrict (Set.Ioo 0 T)) := hB_pow.1.const_mul _
  have hslice_eq : ∀ n t,
      (fun x ↦ (sliceMollSeq u n - u) (x, t)) =
        periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, t)) -
          (fun x ↦ u (x, t)) := fun _ _ ↦ rfl
  have hD_tend : Tendsto (fun n ↦
        (eLpNorm (sliceMollSeq u n - u) p (cylinderMeasure d T)).toReal ^ p.toReal)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ∫ t in Set.Ioo 0 T,
          (eLpNorm (fun x ↦ (sliceMollSeq u n - u) (x, t)) p (torusMeasure d)).toReal ^ p.toReal)
        atTop (𝓝 (∫ _t in Set.Ioo 0 T, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
        (fun t ↦ (2 : ℝ) ^ p.toReal * (eLpNorm (fun x ↦ u (x, t)) p (torusMeasure d)).toReal ^
          p.toReal)
        (fun n ↦ (hD_sl n).1.aestronglyMeasurable) h2_int (fun n ↦ ?_) ?_
      · filter_upwards [hu_sl] with t ht
        rw [hslice_eq n t]
        have hm := memLp_periodicMollify hp1 (inv_nat_succ_pos n) ht
        have htri := ENNReal.toReal_mono
          (ENNReal.add_lt_top.mpr ⟨hm.eLpNorm_lt_top, ht.eLpNorm_lt_top⟩).ne
          (eLpNorm_sub_le
            (f := periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, t)))
            (g := fun x ↦ u (x, t)) hp1)
        rw [ENNReal.toReal_add hm.eLpNorm_lt_top.ne ht.eLpNorm_lt_top.ne] at htri
        have hle_mol := ENNReal.toReal_mono ht.eLpNorm_lt_top.ne
          (eLpNorm_periodicMollify_le hp1 (inv_nat_succ_pos n) ht)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
        calc _ ≤ (2 * (eLpNorm (fun x ↦ u (x, t)) p (torusMeasure d)).toReal) ^ p.toReal :=
              Real.rpow_le_rpow ENNReal.toReal_nonneg (by linarith) hp_pos.le
          _ = _ := Real.mul_rpow two_pos.le ENNReal.toReal_nonneg
      · filter_upwards [hu_sl] with t ht
        have h0' : Tendsto (fun n ↦ (eLpNorm (fun x ↦ (sliceMollSeq u n - u) (x, t)) p
            (torusMeasure d)).toReal) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro η hη
          obtain ⟨δ₀, hδ₀, hδ_bd⟩ := tendsto_periodicMollify_eLpNorm hp1 hp_top ht
            (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη))
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ₀
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [hslice_eq n t]
          have h1 : (1 : ℝ) / ((n : ℝ) + 1) < δ₀ :=
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
          have h_enn := hδ_bd (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) h1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
          exact (ENNReal.toReal_le_of_le_ofReal (half_pos hη).le h_enn).trans_lt (half_lt_self hη)
        simpa only [Function.comp_def, Real.zero_rpow hp_pos.ne'] using
          (Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.comp h0'
    simpa only [integral_zero, fun n ↦ (hD_sl n).2] using h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hD_tend ((ε / 2) ^ p.toReal) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)] at hlt
  have heq_lp : ‖(hu_mem n).toLp (sliceMollSeq u n) - hu.toLp u‖ =
      (eLpNorm (sliceMollSeq u n - u) p (cylinderMeasure d T)).toReal := by
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ((hu_mem n).coeFn_toLp.sub hu.coeFn_toLp))
  rw [dist_eq_norm, heq_lp]
  have hle : (eLpNorm (sliceMollSeq u n - u) p (cylinderMeasure d T)).toReal < ε / 2 :=
    lt_of_not_ge fun hnot ↦
      not_le.mpr hlt (Real.rpow_le_rpow (half_pos hε).le hnot hp_pos.le)
  exact hle.trans (half_lt_self hε)

private lemma tendsto_integral_mul_cylinder_of_tendsto_Lp {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p : ℝ≥0∞} [hpFact : Fact (1 ≤ p)] {ψ : Euc d × ℝ → ℝ} (hψ : IsCylinderContDiff T 0 ψ)
    {F : ℕ → Euc d × ℝ → ℝ} (hF_mem : ∀ n, MemLp (F n) p (cylinderMeasure d T))
    {u : Euc d × ℝ → ℝ} (hu : MemLp u p (cylinderMeasure d T))
    (htend : Tendsto (fun n ↦ (hF_mem n).toLp (F n)) atTop (𝓝 (hu.toLp u))) :
    Tendsto (fun n ↦ ∫ q in cylinderSet d T, F n q * ψ q) atTop
      (𝓝 (∫ q in cylinderSet d T, u q * ψ q)) := by
  have h0 := tendsto_integral_smul_cylinder_of_tendsto_Lp hT hψ hF_mem htend
  have hlim : ∫ q in cylinderSet d T, ψ q • (hu.toLp u) q =
      ∫ q in cylinderSet d T, u q * ψ q := by
    rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with q hq
    rw [smul_eq_mul, hq, mul_comm]
  have hn : ∀ n, ∫ q in cylinderSet d T, ψ q • F n q =
      ∫ q in cylinderSet d T, F n q * ψ q := fun n ↦
    setIntegral_congr_fun (measurableSet_cylinderSet d T) fun _ _ ↦ by
      rw [smul_eq_mul, mul_comm]
  simpa only [hn, hlim] using h0

private lemma tendsto_integral_clm_mul_cylinder_of_tendsto_Lp {d : ℕ} {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} [hpFact : Fact (1 ≤ p)] (L : E →L[ℝ] ℝ)
    {ψ : Euc d × ℝ → ℝ} (hψ : IsCylinderContDiff T 0 ψ)
    {F : ℕ → Euc d × ℝ → E} (hF_mem : ∀ n, MemLp (F n) p (cylinderMeasure d T))
    {g : Euc d × ℝ → E} {gLp : Lp E p (cylinderMeasure d T)}
    (htend : Tendsto (fun n ↦ (hF_mem n).toLp (F n)) atTop (𝓝 gLp))
    (h_ae : g =ᵐ[cylinderMeasure d T] gLp) :
    Tendsto (fun n ↦ ∫ q in cylinderSet d T, ψ q * L (F n q)) atTop
      (𝓝 (∫ q in cylinderSet d T, ψ q * L (g q))) := by
  have hp1 : 1 ≤ p := hpFact.out
  have h0 := (L.continuous.tendsto _).comp
    (tendsto_integral_smul_cylinder_of_tendsto_Lp hT hψ hF_mem htend)
  have hn : ∀ n, L (∫ q in cylinderSet d T, ψ q • F n q) =
      ∫ q in cylinderSet d T, ψ q * L (F n q) := fun n ↦ by
    rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder,
      ← ContinuousLinearMap.integral_comp_comm _
        (integrable_smul_cylinderContDiff ((hF_mem n).mono_exponent hp1 |>.integrable le_rfl) hψ)]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only; rw [map_smul, smul_eq_mul]
  have hlim : L (∫ q in cylinderSet d T, ψ q • gLp q) =
      ∫ q in cylinderSet d T, ψ q * L (g q) := by
    rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder,
      ← ContinuousLinearMap.integral_comp_comm _
        (integrable_smul_cylinderContDiff ((Lp.memLp gLp).mono_exponent hp1 |>.integrable le_rfl)
          hψ)]
    refine integral_congr_ae ?_
    filter_upwards [h_ae] with q hq
    rw [map_smul, smul_eq_mul, ← hq]
  simpa only [Function.comp_def, hn, hlim] using h0

private lemma exists_cylWeakGrad_of_ae_slice {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {u : Euc d × ℝ → ℝ}
    (hu : MemLp u p (cylinderMeasure d T))
    (hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemPeriodicW1p p (fun x ↦ u (x, t)))
    (hB : ∃ B : ℝ → ℝ, MemLp B p (volume.restrict (Set.Ioo 0 T)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (eLpNorm (periodicWeakGrad (fun x ↦ u (x, t))) p (torusMeasure d)).toReal ≤ B t)
    [Fact (1 ≤ p)] :
    ∃ (g : Euc d × ℝ → Euc d) (_hg_mem : MemLp g p (cylinderMeasure d T))
      (gLp : Lp (Euc d) p (cylinderMeasure d T))
      (hu_mem : ∀ n, MemLp (sliceMollSeq u n) p (cylinderMeasure d T))
      (hG_mem : ∀ n, MemLp (sliceGradMollSeq u n) p (cylinderMeasure d T)),
      Tendsto (fun n ↦ (hu_mem n).toLp (sliceMollSeq u n)) atTop (𝓝 (hu.toLp u)) ∧
      Tendsto (fun n ↦ (hG_mem n).toLp (sliceGradMollSeq u n)) atTop (𝓝 gLp) ∧
      g =ᵐ[cylinderMeasure d T] gLp ∧
      HasCylinderWeakGrad T u g := by
  obtain ⟨B, hB_mem, hB_bd⟩ := hB
  have hu_int := (hu.mono_exponent hp1).integrable le_rfl
  obtain ⟨hu_mem, hu_tend⟩ := tendsto_toLp_periodicMollify_cylinder hT hp_top hu
  have hG_asm : ∀ n, AEStronglyMeasurable (sliceGradMollSeq u n) (cylinderMeasure d T) := fun n ↦
    aestronglyMeasurable_grad_periodicMollify_cylinder (inv_nat_succ_pos n) hu_int
  have hG_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (periodicWeakGrad (fun x ↦ u (x, t))) p (torusMeasure d) ∧
      (∀ n, MemLp (fun x ↦ sliceGradMollSeq u n (x, t)) p (torusMeasure d) ∧
        (eLpNorm (fun x ↦ sliceGradMollSeq u n (x, t)) p (torusMeasure d)).toReal ≤ ‖B t‖) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ sliceGradMollSeq u n (x, t) -
        periodicWeakGrad (fun y ↦ u (y, t)) x) p (torusMeasure d)).toReal) atTop (𝓝 0) := by
    filter_upwards [hslice, hB_bd] with t ht_w ht_b
    have hgt := ht_w.memLp_grad
    have hwg := ht_w.hasPeriodicWeakGrad
    have h_eq : ∀ n, (fun x ↦ sliceGradMollSeq u n (x, t)) =
        periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n)
          (periodicWeakGrad (fun x ↦ u (x, t))) := fun n ↦
      gradient_periodicMollify_eq (inv_nat_succ_pos n) hwg
    refine ⟨hgt, fun n ↦ ?_, ?_⟩
    · rw [h_eq n]
      refine ⟨memLp_periodicMollify hp1 (inv_nat_succ_pos n) hgt, ?_⟩
      have h_le := ENNReal.toReal_mono hgt.eLpNorm_lt_top.ne
        (eLpNorm_periodicMollify_le hp1 (inv_nat_succ_pos n) hgt)
      exact (h_le.trans ht_b).trans (le_abs_self _)
    · rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨δ₀, hδ₀, hδ_bd⟩ := tendsto_periodicMollify_eLpNorm hp1 hp_top hgt
        (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ₀
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) < δ₀ :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
      have heq_sub : (fun x ↦ sliceGradMollSeq u n (x, t) -
          periodicWeakGrad (fun y ↦ u (y, t)) x) =
          periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n)
            (periodicWeakGrad (fun x ↦ u (x, t))) -
            periodicWeakGrad (fun x ↦ u (x, t)) := by
        funext x; dsimp only [Pi.sub_apply]; rw [congrFun (h_eq n) x]
      rw [heq_sub, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hη).le
        (hδ_bd (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) h1)).trans_lt (half_lt_self hη)
  obtain ⟨g, hg_mem, gLp, hG_mem, hg_tend, hg_ae⟩ :=
    exists_joint_memLp_of_slice_approx hT hp_top (sliceGradMollSeq u) hG_asm
      (fun t ↦ periodicWeakGrad (fun x ↦ u (x, t))) (fun t ↦ ‖B t‖) hB_mem.norm
      (fun _ ↦ norm_nonneg _) hG_sl
  have hwg : HasCylinderWeakGrad T u g := by
    refine hasCylinderWeakGrad_of_forall_partialDeriv hu_int
      ((hg_mem.mono_exponent hp1).integrable le_rfl) fun φ hφ i ↦ ?_
    have hφ_pdi : IsCylinderContDiff T 0 (cylPartialDeriv i φ) :=
      (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv i
    have hL_tend' := tendsto_integral_mul_cylinder_of_tendsto_Lp hT hφ_pdi hu_mem hu hu_tend
    have hR_proj : Tendsto (fun n ↦ -∫ q in cylinderSet d T, φ q * sliceGradMollSeq u n q i)
        atTop (𝓝 (-∫ q in cylinderSet d T, φ q * g q i)) := by
      have h0 := tendsto_integral_clm_mul_cylinder_of_tendsto_Lp hT
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) (hφ.1.of_le bot_le) hG_mem hg_tend hg_ae
      simpa only [innerSL_euclideanSingle_one_apply] using h0.neg
    have h_eq_n : ∀ n, ∫ q in cylinderSet d T, sliceMollSeq u n q * cylPartialDeriv i φ q =
        -∫ q in cylinderSet d T, φ q * sliceGradMollSeq u n q i := fun n ↦ by
      have h1_int : Integrable (fun q ↦ sliceMollSeq u n q * cylPartialDeriv i φ q)
          (cylinderMeasure d T) := by
        simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff
          ((hu_mem n).mono_exponent hp1 |>.integrable le_rfl) hφ_pdi
      have hgi : Integrable (fun q ↦ sliceGradMollSeq u n q i) (cylinderMeasure d T) :=
        ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp
          ((hG_mem n).mono_exponent hp1 |>.integrable le_rfl)).congr
          (ae_of_all _ fun q ↦ innerSL_euclideanSingle_one_apply i (sliceGradMollSeq u n q))
      have h2_int : Integrable (fun q ↦ φ q * sliceGradMollSeq u n q i) (cylinderMeasure d T) := by
        simpa only [smul_eq_mul, mul_comm] using
          integrable_smul_cylinderContDiff hgi (hφ.1.of_le bot_le)
      rw [integral_cylinderSet_eq h1_int, integral_cylinderSet_eq h2_int, ← integral_neg]
      refine integral_congr_ae ?_
      have hu1 : MemLp u 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr hu_int
      filter_upwards [MemLp.ae_slice_memLp (by simp) hu1] with t ht
      have hcd : IsPeriodicContDiff 1
          (periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, t))) :=
        (isPeriodicContDiff_periodicMollify (inv_nat_succ_pos n)
          (memLp_one_iff_integrable.mp ht)).of_le
            (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
      exact hcd.hasPeriodicWeakGrad.integral_mul_partialDeriv
        ((hφ.1.slice t).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))) i
    exact tendsto_nhds_unique hL_tend' (hR_proj.congr fun n ↦ (h_eq_n n).symm)
  exact ⟨g, hg_mem, gLp, hu_mem, hG_mem, hu_tend, hg_tend, hg_ae, hwg⟩

/-- **Slicewise characterization (converse for `W^{1,p}`)**: if `u ∈ L^p(𝕋^d × (0, T))` has
`u(·, t) ∈ W^{1,p}(𝕋^d)` for a.e. `t` and `‖∇u(·, t)‖_{L^p(𝕋^d)}` is dominated by an `L^p(0, T)`
function, then `u ∈ L^p(0, T; W^{1,p}(𝕋^d))`. -/
theorem memCylinderSpaceW1p_of_ae_slice_memPeriodicW1p {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {u : Euc d × ℝ → ℝ}
    (hu : MemLp u p (cylinderMeasure d T))
    (hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemPeriodicW1p p (fun x ↦ u (x, t)))
    (hB : ∃ B : ℝ → ℝ, MemLp B p (volume.restrict (Set.Ioo 0 T)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (eLpNorm (periodicWeakGrad (fun x ↦ u (x, t))) p (torusMeasure d)).toReal ≤ B t) :
    MemCylinderSpaceW1p T p u := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨g, hg_mem, _, _, _, _, _, _, hwg⟩ :=
    exists_cylWeakGrad_of_ae_slice hT hp1 hp_top hu hslice hB
  exact ⟨hu, g, hg_mem, hwg⟩

private lemma exists_cylWeakHessian_only_of_ae_slice {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {u : Euc d × ℝ → ℝ}
    (hu : MemLp u p (cylinderMeasure d T))
    (hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemPeriodicW2p p (fun x ↦ u (x, t)))
    (hB : ∃ B : ℝ → ℝ, MemLp B p (volume.restrict (Set.Ioo 0 T)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        periodicW2pNorm d p (fun x ↦ u (x, t)) ≤ B t)
    [Fact (1 ≤ p)] :
    ∃ (g : Euc d × ℝ → Euc d) (H : Euc d × ℝ → Fin d → Fin d → ℝ)
      (_hg_mem : MemLp g p (cylinderMeasure d T))
      (_hH_mem : MemLp H p (cylinderMeasure d T))
      (HLp : Lp (Fin d → Fin d → ℝ) p (cylinderMeasure d T))
      (hu_mem : ∀ n, MemLp (sliceMollSeq u n) p (cylinderMeasure d T))
      (hH_seq_mem : ∀ n, MemLp (sliceHessMollSeq u n) p (cylinderMeasure d T)),
      Tendsto (fun n ↦ (hu_mem n).toLp (sliceMollSeq u n)) atTop (𝓝 (hu.toLp u)) ∧
      Tendsto (fun n ↦ (hH_seq_mem n).toLp (sliceHessMollSeq u n)) atTop (𝓝 HLp) ∧
      H =ᵐ[cylinderMeasure d T] HLp ∧
      HasCylinderWeakHessian T u g H := by
  obtain ⟨B, hB_mem, hB_bd⟩ := hB
  have hBg : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (eLpNorm (periodicWeakGrad (fun x ↦ u (x, t))) p (torusMeasure d)).toReal ≤ B t := by
    filter_upwards [hB_bd] with t ht
    rw [periodicW2pNorm_def, periodicW1pNorm_def] at ht
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ u (x, t)) p (torusMeasure d)),
      ENNReal.toReal_nonneg (a := eLpNorm (periodicWeakHessian (fun x ↦ u (x, t))) p
        (torusMeasure d))]
  have hBH : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      (eLpNorm (periodicWeakHessian (fun x ↦ u (x, t))) p (torusMeasure d)).toReal ≤ B t := by
    filter_upwards [hB_bd] with t ht
    rw [periodicW2pNorm_def, periodicW1pNorm_def] at ht
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x ↦ u (x, t)) p (torusMeasure d)),
      ENNReal.toReal_nonneg (a := eLpNorm (periodicWeakGrad (fun x ↦ u (x, t))) p
        (torusMeasure d))]
  obtain ⟨g, hg_mem, gLp, hu_mem, hG_mem, hu_tend, hg_tend, hg_ae, hwg⟩ :=
    exists_cylWeakGrad_of_ae_slice hT hp1 hp_top hu
      (hslice.mono fun _ ht ↦ ht.memPeriodicW1p) ⟨B, hB_mem, hBg⟩
  have hu_int := (hu.mono_exponent hp1).integrable le_rfl
  have hH_asm : ∀ n, AEStronglyMeasurable (sliceHessMollSeq u n) (cylinderMeasure d T) := fun n ↦
    aestronglyMeasurable_hess_periodicMollify_cylinder (inv_nat_succ_pos n) hu_int
  have hH_sl : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (periodicWeakHessian (fun x ↦ u (x, t))) p (torusMeasure d) ∧
      (∀ n, MemLp (fun x ↦ sliceHessMollSeq u n (x, t)) p (torusMeasure d) ∧
        (eLpNorm (fun x ↦ sliceHessMollSeq u n (x, t)) p (torusMeasure d)).toReal ≤ ‖B t‖) ∧
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ sliceHessMollSeq u n (x, t) -
        periodicWeakHessian (fun y ↦ u (y, t)) x) p (torusMeasure d)).toReal) atTop (𝓝 0) := by
    filter_upwards [hslice, hBH] with t ht_w ht_b
    have hHt := ht_w.memLp_hessian
    have hH_int_t := (hHt.mono_exponent hp1).integrable le_rfl
    have h_eq : ∀ n, (fun x ↦ sliceHessMollSeq u n (x, t)) =
        periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n)
          (periodicWeakHessian (fun x ↦ u (x, t))) := fun n ↦ by
      funext x i j
      rw [show sliceHessMollSeq u n (x, t) i j = partialDeriv j (partialDeriv i
          (periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, t)))) x
          from rfl,
        partialDeriv_partialDeriv_periodicMollify_eq (inv_nat_succ_pos n) ht_w x i j]
      exact (continuousLinearMap_comp_periodicMollify (hessEntryCLM i j) (inv_nat_succ_pos n)
        hH_int_t x).symm
    refine ⟨hHt, fun n ↦ ?_, ?_⟩
    · rw [h_eq n]
      refine ⟨memLp_periodicMollify hp1 (inv_nat_succ_pos n) hHt, ?_⟩
      have h_le := ENNReal.toReal_mono hHt.eLpNorm_lt_top.ne
        (eLpNorm_periodicMollify_le hp1 (inv_nat_succ_pos n) hHt)
      exact (h_le.trans ht_b).trans (le_abs_self _)
    · rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨δ₀, hδ₀, hδ_bd⟩ := tendsto_periodicMollify_eLpNorm hp1 hp_top hHt
        (ENNReal.ofReal (η / 2)) (ENNReal.ofReal_pos.mpr (half_pos hη))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ₀
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) < δ₀ :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
      have heq_sub : (fun x ↦ sliceHessMollSeq u n (x, t) -
          periodicWeakHessian (fun y ↦ u (y, t)) x) =
          periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n)
            (periodicWeakHessian (fun x ↦ u (x, t))) -
            periodicWeakHessian (fun x ↦ u (x, t)) := by
        funext x; dsimp only [Pi.sub_apply]; rw [congrFun (h_eq n) x]
      rw [heq_sub, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_le_of_le_ofReal (half_pos hη).le
        (hδ_bd (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) h1)).trans_lt (half_lt_self hη)
  obtain ⟨H, hH_mem, HLp, hH_seq_mem, hH_tend, hH_ae⟩ := exists_joint_memLp_of_slice_approx hT
    hp_top (sliceHessMollSeq u) hH_asm (fun t ↦ periodicWeakHessian (fun x ↦ u (x, t)))
    (fun t ↦ ‖B t‖) hB_mem.norm (fun _ ↦ norm_nonneg _) hH_sl
  have hwh : HasCylinderWeakHessian T u g H := by
    refine ⟨hwg, (hH_mem.mono_exponent hp1).integrable le_rfl, fun φ hφ i j ↦ ?_⟩
    have hφ_pdj : IsCylinderContDiff T 0 (cylPartialDeriv j φ) :=
      (hφ.1.of_le (WithTop.coe_le_coe.mpr (le_top : ((0 + 1 : ℕ) : ℕ∞) ≤ ⊤))).partialDeriv j
    have hL_proj : Tendsto (fun n ↦
          ∫ q in cylinderSet d T, sliceGradMollSeq u n q i * cylPartialDeriv j φ q)
        atTop (𝓝 (∫ q in cylinderSet d T, g q i * cylPartialDeriv j φ q)) := by
      have h0 := tendsto_integral_clm_mul_cylinder_of_tendsto_Lp hT
        (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) hφ_pdj hG_mem hg_tend hg_ae
      simpa only [innerSL_euclideanSingle_one_apply, mul_comm] using h0
    have hR_proj : Tendsto (fun n ↦ -∫ q in cylinderSet d T, φ q * sliceHessMollSeq u n q i j)
        atTop (𝓝 (-∫ q in cylinderSet d T, φ q * H q i j)) := by
      have h0 := tendsto_integral_clm_mul_cylinder_of_tendsto_Lp hT
        (hessEntryCLM i j) (hφ.1.of_le bot_le) hH_seq_mem hH_tend hH_ae
      simpa only [hessEntryCLM_apply] using h0.neg
    have h_eq_n : ∀ n, ∫ q in cylinderSet d T, sliceGradMollSeq u n q i * cylPartialDeriv j φ q =
        -∫ q in cylinderSet d T, φ q * sliceHessMollSeq u n q i j := fun n ↦ by
      have hgi : Integrable (fun q ↦ sliceGradMollSeq u n q i) (cylinderMeasure d T) :=
        ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp
          ((hG_mem n).mono_exponent hp1 |>.integrable le_rfl)).congr
          (ae_of_all _ fun q ↦ innerSL_euclideanSingle_one_apply i (sliceGradMollSeq u n q))
      have h1_int : Integrable (fun q ↦ sliceGradMollSeq u n q i * cylPartialDeriv j φ q)
          (cylinderMeasure d T) := by
        simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hgi hφ_pdj
      have hHij : Integrable (fun q ↦ sliceHessMollSeq u n q i j) (cylinderMeasure d T) :=
        (hessEntryCLM i j).integrable_comp ((hH_seq_mem n).mono_exponent hp1 |>.integrable le_rfl)
      have h2_int : Integrable (fun q ↦ φ q * sliceHessMollSeq u n q i j)
          (cylinderMeasure d T) := by
        simpa only [smul_eq_mul, mul_comm] using
          integrable_smul_cylinderContDiff hHij (hφ.1.of_le bot_le)
      rw [integral_cylinderSet_eq h1_int, integral_cylinderSet_eq h2_int, ← integral_neg]
      refine integral_congr_ae ?_
      have hu1 : MemLp u 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr hu_int
      filter_upwards [MemLp.ae_slice_memLp (by simp) hu1] with t ht
      have hcd2 : IsPeriodicContDiff 2
          (periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, t))) :=
        (isPeriodicContDiff_periodicMollify (inv_nat_succ_pos n)
          (memLp_one_iff_integrable.mp ht)).of_le
            (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      exact hcd2.hasPeriodicWeakHessian.integral_mul_partialDeriv
        ((hφ.1.slice t).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))) i j
    exact tendsto_nhds_unique hL_proj (hR_proj.congr fun n ↦ (h_eq_n n).symm)
  exact ⟨g, H, hg_mem, hH_mem, HLp, hu_mem, hH_seq_mem, hu_tend, hH_tend, hH_ae, hwh⟩

private lemma exists_cylWeakHessian_of_ae_slice {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {u : Euc d × ℝ → ℝ}
    (hu : MemLp u p (cylinderMeasure d T))
    (hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemPeriodicW2p p (fun x ↦ u (x, t)))
    (hB : ∃ B : ℝ → ℝ, MemLp B p (volume.restrict (Set.Ioo 0 T)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        periodicW2pNorm d p (fun x ↦ u (x, t)) ≤ B t) :
    MemCylinderSpaceW2p T p u ∧
      ∀ ψ : Euc d × ℝ → ℝ, IsCylinderContDiff T 2 ψ →
        ∫ q in cylinderSet d T, u q * cylLaplacian ψ q =
          ∫ q in cylinderSet d T, ψ q * cylWeakLaplacian T u q := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨g, H, hg_mem, hH_mem, HLp, hu_mem, hH_seq_mem, hu_tend, hH_tend, hH_ae, hwh⟩ :=
    exists_cylWeakHessian_only_of_ae_slice hT hp1 hp_top hu hslice hB
  have hu_w2p : MemCylinderSpaceW2p T p u :=
    ⟨⟨hu, g, hg_mem, hwh.1⟩, g, H, hg_mem, hH_mem, hwh⟩
  have hu_int := (hu.mono_exponent hp1).integrable le_rfl
  refine ⟨hu_w2p, fun ψ hψ ↦ ?_⟩
  have hψ0 : IsCylinderContDiff T 0 ψ := hψ.of_le bot_le
  have hψ_lap : IsCylinderContDiff T 0 (cylLaplacian ψ) :=
    (by simpa using hψ : IsCylinderContDiff T ((0 + 2 : ℕ) : WithTop ℕ∞) ψ).laplacian
  have hL_tend' := tendsto_integral_mul_cylinder_of_tendsto_Lp hT hψ_lap hu_mem hu hu_tend
  let traceCLM : (Fin d → Fin d → ℝ) →L[ℝ] ℝ := ∑ i : Fin d, hessEntryCLM i i
  have htrace_apply : ∀ M : Fin d → Fin d → ℝ, traceCLM M = ∑ i : Fin d, M i i := fun M ↦ by
    simp [traceCLM, sum_apply, hessEntryCLM_apply]
  have hR_proj : Tendsto (fun n ↦ ∫ q in cylinderSet d T,
        ψ q * ∑ i : Fin d, sliceHessMollSeq u n q i i) atTop
      (𝓝 (∫ q in cylinderSet d T, ψ q * cylWeakLaplacian T u q)) := by
    have h0 := tendsto_integral_clm_mul_cylinder_of_tendsto_Lp hT traceCLM hψ0 hH_seq_mem
      hH_tend hH_ae
    have h0' : Tendsto (fun n ↦ ∫ q in cylinderSet d T,
          ψ q * ∑ i : Fin d, sliceHessMollSeq u n q i i) atTop
        (𝓝 (∫ q in cylinderSet d T, ψ q * ∑ i : Fin d, H q i i)) := by
      simpa only [htrace_apply] using h0
    have hlim_eq : ∫ q in cylinderSet d T, ψ q * ∑ i : Fin d, H q i i =
        ∫ q in cylinderSet d T, ψ q * cylWeakLaplacian T u q := by
      rw [setIntegral_cylinderSet_eq_cylinder, setIntegral_cylinderSet_eq_cylinder]
      refine integral_congr_ae ?_
      filter_upwards [(hu_w2p.hasCylinderWeakHessian hT).ae_eq hT hwh] with q hq
      dsimp only [cylWeakLaplacian]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦
        congrArg (fun M : Fin d → Fin d → ℝ ↦ M i i) hq.symm
    rwa [hlim_eq] at h0'
  have h_eq_n : ∀ n, ∫ q in cylinderSet d T, sliceMollSeq u n q * cylLaplacian ψ q =
      ∫ q in cylinderSet d T, ψ q * ∑ i : Fin d, sliceHessMollSeq u n q i i := fun n ↦ by
    have h1_int : Integrable (fun q ↦ sliceMollSeq u n q * cylLaplacian ψ q)
        (cylinderMeasure d T) := by
      simpa only [smul_eq_mul, mul_comm] using
        integrable_smul_cylinderContDiff ((hu_mem n).mono_exponent hp1 |>.integrable le_rfl) hψ_lap
    have htr : Integrable (fun q ↦ ∑ i : Fin d, sliceHessMollSeq u n q i i)
        (cylinderMeasure d T) :=
      traceCLM.integrable_comp ((hH_seq_mem n).mono_exponent hp1 |>.integrable le_rfl) |>.congr
        (ae_of_all _ fun q ↦ htrace_apply _)
    have h2_int : Integrable (fun q ↦ ψ q * ∑ i : Fin d, sliceHessMollSeq u n q i i)
        (cylinderMeasure d T) := by
      simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff htr hψ0
    rw [integral_cylinderSet_eq h1_int, integral_cylinderSet_eq h2_int]
    refine integral_congr_ae ?_
    have hu1 : MemLp u 1 (cylinderMeasure d T) := memLp_one_iff_integrable.mpr hu_int
    filter_upwards [MemLp.ae_slice_memLp (by simp) hu1] with t ht
    have hcd2 : IsPeriodicContDiff 2
        (periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, t))) :=
      (isPeriodicContDiff_periodicMollify (inv_nat_succ_pos n)
        (memLp_one_iff_integrable.mp ht)).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have h_ibp := hcd2.hasPeriodicWeakHessian.integral_mul_laplacian (hψ.slice t)
    have hL : (fun x ↦ sliceMollSeq u n (x, t) * cylLaplacian ψ (x, t)) =
        fun x ↦ periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, t)) x *
          Δ (fun y ↦ ψ (y, t)) x := rfl
    have hR : (fun x ↦ ψ (x, t) * ∑ i : Fin d, sliceHessMollSeq u n (x, t) i i) =
        fun x ↦ ψ (x, t) * ∑ i : Fin d, partialDeriv i (partialDeriv i
          (periodicMollify (1 / ((n : ℝ) + 1)) (inv_nat_succ_pos n) (fun y ↦ u (y, t)))) x := rfl
    rw [hL, hR]
    exact h_ibp
  exact tendsto_nhds_unique hL_tend' (hR_proj.congr fun n ↦ (h_eq_n n).symm)

/-- **Slicewise characterization (converse for `L^p(0, T; W^{2,p}(𝕋^d))`)**:
if `u ∈ L^p(𝕋^d × (0, T))` has `u(·, t) ∈ W^{2,p}(𝕋^d)` for a.e. `t` and
`‖u(·, t)‖_{W^{2,p}(𝕋^d)}` is dominated by an `L^p(0, T)` function, then
`u ∈ L^p(0, T; W^{2,p}(𝕋^d))`. -/
theorem memCylinderSpaceW2p_of_ae_slice_memPeriodicW2p {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {u : Euc d × ℝ → ℝ}
    (hu : MemLp u p (cylinderMeasure d T))
    (hslice : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), MemPeriodicW2p p (fun x ↦ u (x, t)))
    (hB : ∃ B : ℝ → ℝ, MemLp B p (volume.restrict (Set.Ioo 0 T)) ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        periodicW2pNorm d p (fun x ↦ u (x, t)) ≤ B t) :
    MemCylinderSpaceW2p T p u :=
  (exists_cylWeakHessian_of_ae_slice hT hp1 hp_top hu hslice hB).1

end SlicewiseEquivalence

/-! ### 2. Parabolic `Remark 2.5` Elliptic Upgrade -/

section ParabolicRemark25

private lemma laplacian_mul_of_contDiff {d : ℕ} {a φ : Euc d → ℝ}
    (ha : ContDiff ℝ (2 : WithTop ℕ∞) a) (hφ : ContDiff ℝ (2 : WithTop ℕ∞) φ) (x : Euc d) :
    Δ (fun y ↦ a y * φ y) x = a x * Δ φ x + 2 * ⟪∇ a x, ∇ φ x⟫_ℝ + Δ a x * φ x := by
  have hprod : ContDiff ℝ (2 : WithTop ℕ∞) (fun y ↦ a y * φ y) := ha.mul hφ
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hprod.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hφ.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt ha.contDiffAt, PiLp.inner_apply]
  have hcoord : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun y ↦ a y * φ y)) x =
        a x * partialDeriv i (partialDeriv i φ) x +
          2 * (partialDeriv i φ x * partialDeriv i a x) +
          partialDeriv i (partialDeriv i a) x * φ x := fun i ↦ by
    have ha1 := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hφ1 := hφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hpd1 : partialDeriv i (fun y ↦ a y * φ y) =
        fun y ↦ a y * partialDeriv i φ y + partialDeriv i a y * φ y := by
      funext y
      have hda := (ha1.differentiable one_ne_zero y).hasFDerivAt
      have hdφ := (hφ1.differentiable one_ne_zero y).hasFDerivAt
      have hfun : (fun y ↦ a y * φ y) = a * φ := rfl
      rw [hfun, partialDeriv_apply, (hda.mul hdφ).fderiv, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, partialDeriv_apply, partialDeriv_apply]
      ring
    have hda1 : ContDiff ℝ 1 (partialDeriv i a) :=
      ((ha.fderiv_right (le_refl (2 : WithTop ℕ∞))).clm_apply contDiff_const).of_le le_rfl
    have hdφ1 : ContDiff ℝ 1 (partialDeriv i φ) :=
      ((hφ.fderiv_right (le_refl (2 : WithTop ℕ∞))).clm_apply contDiff_const).of_le le_rfl
    have h1 := ((ha1.differentiable one_ne_zero x).hasFDerivAt.mul
      (hdφ1.differentiable one_ne_zero x).hasFDerivAt).add
      ((hda1.differentiable one_ne_zero x).hasFDerivAt.mul
      (hφ1.differentiable one_ne_zero x).hasFDerivAt)
    have hfun2 : (fun y ↦ a y * partialDeriv i φ y + partialDeriv i a y * φ y) =
        a * partialDeriv i φ + partialDeriv i a * φ := rfl
    rw [hpd1, hfun2, partialDeriv_apply, h1.fderiv, add_apply, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [← partialDeriv_apply]; ring
  simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  simp only [RCLike.inner_apply, conj_trivial, gradient_apply_eq_partialDeriv]

/-- **Parabolic `Remark 2.5` elliptic upgrade (`1 < p < ∞`)**: if `a ∈ C^2_per` is strictly
positive and `u, f ∈ L^p(𝕋^d × (0, T))` satisfy `∫ u Δ(a φ) = ∫ f φ` against every compactly
supported smooth periodic test function `φ`, then `u ∈ L^p(0, T; W^{2,p}(𝕋^d))` and
`a(x) Δ_w u = f` almost everywhere on `𝕋^d × (0, T)`. -/
theorem memCylinderSpaceW2p_of_div_elliptic_weak {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {a : Euc d → ℝ} (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x : Euc d, 0 < a x)
    {u f : Euc d × ℝ → ℝ} (hu : MemLp u p (cylinderMeasure d T))
    (hf : MemLp f p (cylinderMeasure d T))
    (hweak : ∀ φ : Euc d × ℝ → ℝ, IsCylinderCompactTest T φ →
      ∫ q in cylinderSet d T, u q * cylLaplacian (fun z ↦ a z.1 * φ z) q =
        ∫ q in cylinderSet d T, f q * φ q) :
    MemCylinderSpaceW2p T p u ∧
      (fun q : Euc d × ℝ ↦ a q.1 * cylWeakLaplacian T u q) =ᵐ[cylinderMeasure d T] f := by
  have hp : 1 ≤ p := hp1.le
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hu_int := (hu.mono_exponent hp).integrable le_rfl
  have hf_int := (hf.mono_exponent hp).integrable le_rfl
  have h_rat : ∀ L : List ((Fin d → ℤ) × ℚ × ℚ), ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∫ x in unitCube d, u (x, t) * Δ (fun y ↦ a y * ratTrigPoly L y) x =
        ∫ x in unitCube d, f (x, t) * ratTrigPoly L x := by
    intro L
    have hL_cd := ratTrigPoly_isPeriodicContDiff L
    have hL2 : IsPeriodicContDiff 2 (ratTrigPoly L) :=
      hL_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have haL2 : IsPeriodicContDiff 2 (fun y ↦ a y * ratTrigPoly L y) := ha.mul hL2
    have hlap_cd0 : IsPeriodicContDiff 0 (Δ (fun y ↦ a y * ratTrigPoly L y)) :=
      haL2.laplacian_periodic (n := 0)
    have h1_cyl : Integrable (fun q : Euc d × ℝ ↦ u q * Δ (fun y ↦ a y * ratTrigPoly L y) q.1)
        (cylinderMeasure d T) := by
      simpa only [smul_eq_mul, mul_comm, Function.comp_apply] using
        integrable_smul_cylinderContDiff hu_int
          ⟨hlap_cd0.1.comp contDiff_fst, fun x t k ↦ hlap_cd0.2 x k⟩
    have h2_cyl : Integrable (fun q : Euc d × ℝ ↦ f q * ratTrigPoly L q.1)
        (cylinderMeasure d T) := by
      simpa only [smul_eq_mul, mul_comm, Function.comp_apply] using
        integrable_smul_cylinderContDiff hf_int
          ⟨(hL_cd.1.of_le bot_le).comp contDiff_fst, fun x t k ↦ hL_cd.2 x k⟩
    let F : ℝ → ℝ := fun t ↦
      (∫ x in unitCube d, u (x, t) * Δ (fun y ↦ a y * ratTrigPoly L y) x) -
        ∫ x in unitCube d, f (x, t) * ratTrigPoly L x
    have hF_int : Integrable F (volume.restrict (Set.Ioo 0 T)) := by
      have h1 := Integrable.integral_prod_right
        (h1_cyl : Integrable _ ((torusMeasure d).prod (volume.restrict (Set.Ioo 0 T))))
      have h2 := Integrable.integral_prod_right
        (h2_cyl : Integrable _ ((torusMeasure d).prod (volume.restrict (Set.Ioo 0 T))))
      exact (h1.sub h2).congr (ae_of_all _ fun t ↦ by simp only [F, Pi.sub_apply, torusMeasure_eq])
    have hF_zero : ∀ᵐ t ∂volume, t ∈ Set.Ioo 0 T → F t = 0 := by
      refine IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
        (IntegrableOn.locallyIntegrableOn hF_int) fun θ hθ hcomp htsupp ↦ ?_
      obtain ⟨ε, hε, hsupp⟩ := exists_margin_of_tsupport_subset_Ioo hT hcomp htsupp
      let φ : Euc d × ℝ → ℝ := fun q ↦ ratTrigPoly L q.1 * θ q.2
      have hφ_test : IsCylinderCompactTest T φ :=
        isCylinderCompactTest_prod_mul hL_cd hθ ⟨ε, hε, hsupp⟩
      have hlap_eq : ∀ q : Euc d × ℝ,
          cylLaplacian (fun z ↦ a z.1 * φ z) q = θ q.2 * Δ (fun y ↦ a y * ratTrigPoly L y) q.1 :=
        fun q ↦ by
          dsimp [cylLaplacian, φ]
          rw [show (fun y ↦ a y * (ratTrigPoly L y * θ q.2)) =
              fun y ↦ θ q.2 * (a y * ratTrigPoly L y) from funext fun _ ↦ by ring]
          exact laplacian_const_mul_eq (θ q.2) haL2.1 q.1
      have haφ : IsCylinderContDiff T ((0 + 2 : ℕ) : WithTop ℕ∞) (fun z ↦ a z.1 * φ z) :=
        ⟨(ha.1.comp contDiff_fst).mul
          (hφ_test.1.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))),
          fun x t k ↦ by dsimp only; rw [ha.2 x k, hφ_test.1.2 x t k]⟩
      have hL_int : Integrable (fun q ↦ u q * cylLaplacian (fun z ↦ a z.1 * φ z) q)
          (cylinderMeasure d T) := by
        simpa only [smul_eq_mul, mul_comm] using
          integrable_smul_cylinderContDiff hu_int haφ.laplacian
      have hR_int : Integrable (fun q ↦ f q * φ q) (cylinderMeasure d T) := by
        simpa only [smul_eq_mul, mul_comm] using
          integrable_smul_cylinderContDiff hf_int (hφ_test.1.of_le bot_le)
      have hdiff_zero : ∫ q in cylinderSet d T,
          (u q * cylLaplacian (fun z ↦ a z.1 * φ z) q - f q * φ q) = 0 := by
        rw [setIntegral_cylinderSet_eq_cylinder, integral_sub hL_int hR_int,
          ← setIntegral_cylinderSet_eq_cylinder, ← setIntegral_cylinderSet_eq_cylinder,
          hweak φ hφ_test, sub_self]
      have hcomp_zero : ∀ t ∉ Set.Ioo 0 T, θ t • F t = 0 := fun t ht ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (htsupp hm))]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcomp_zero]
      have hprod_sub : Integrable (fun q : Euc d × ℝ ↦
          θ q.2 * (u q * Δ (fun y ↦ a y * ratTrigPoly L y) q.1 -
            f q * ratTrigPoly L q.1)) (cylinderMeasure d T) :=
        (hL_int.sub hR_int).congr (ae_of_all _ fun q ↦ by
          dsimp only [Pi.sub_apply]; rw [hlap_eq q]; dsimp [φ]; ring)
      have h_eq : ∫ q in cylinderSet d T,
            (u q * cylLaplacian (fun z ↦ a z.1 * φ z) q - f q * φ q) =
          ∫ t in Set.Ioo 0 T, θ t • F t := by
        have hcongr : ∫ q, (u q * cylLaplacian (fun z ↦ a z.1 * φ z) q - f q * φ q)
              ∂cylinderMeasure d T =
            ∫ q, θ q.2 * (u q * Δ (fun y ↦ a y * ratTrigPoly L y) q.1 -
              f q * ratTrigPoly L q.1) ∂cylinderMeasure d T :=
          integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; rw [hlap_eq q]; dsimp [φ]; ring)
        rw [setIntegral_cylinderSet_eq_cylinder, hcongr, ← setIntegral_cylinderSet_eq_cylinder,
          integral_cylinderSet_eq hprod_sub]
        refine integral_congr_ae ?_
        have h1_sl := ((integrable_prod_iff' h1_cyl.aestronglyMeasurable).mp h1_cyl).1
        have h2_sl := ((integrable_prod_iff' h2_cyl.aestronglyMeasurable).mp h2_cyl).1
        filter_upwards [h1_sl, h2_sl] with t ht1 ht2
        have hsub_t : ∫ x, θ t * (u (x, t) * Δ (fun y ↦ a y * ratTrigPoly L y) x -
            f (x, t) * ratTrigPoly L x) ∂torusMeasure d =
            ∫ x, θ t * (u (x, t) * Δ (fun y ↦ a y * ratTrigPoly L y) x) -
              θ t * (f (x, t) * ratTrigPoly L x) ∂torusMeasure d :=
          integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        rw [← torusMeasure_eq, hsub_t, integral_sub (ht1.const_mul _) (ht2.const_mul _),
          integral_const_mul, integral_const_mul, ← mul_sub]
        simp [F, torusMeasure_eq]
      rw [← h_eq, hdiff_zero]
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hF_zero] with t ht hmem
    exact sub_eq_zero.mp (ht hmem)
  have h_all : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      ∀ L : List ((Fin d → ℤ) × ℚ × ℚ),
        ∫ x in unitCube d, u (x, t) * Δ (fun y ↦ a y * ratTrigPoly L y) x =
          ∫ x in unitCube d, f (x, t) * ratTrigPoly L x :=
    ae_all_iff.mpr h_rat
  have ha0 : IsPeriodicContDiff 0 a := ha.of_le bot_le
  have ha1 : IsPeriodicContDiff 1 a := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have ha_lap : IsPeriodicContDiff 0 (Δ a) := ha.laplacian_periodic (n := 0)
  obtain ⟨M0, _, hM0⟩ := ha0.bounded
  obtain ⟨M1, _, hM1⟩ := ha1.gradient_of_one.bounded
  obtain ⟨M2, _, hM2⟩ := ha_lap.bounded
  let Ma : ℝ := max 1 (max M0 (max M1 M2))
  have hMa_pos : 0 < Ma := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ha_bd : ∀ x : Euc d, |a x| ≤ Ma ∧ ‖∇ a x‖ ≤ Ma ∧ |Δ a x| ≤ Ma := fun x ↦
    ⟨(Real.norm_eq_abs _ ▸ hM0 x).trans ((le_max_left M0 _).trans (le_max_right 1 _)),
     (hM1 x).trans ((le_max_left M1 M2).trans ((le_max_right M0 _).trans (le_max_right 1 _))),
     (Real.norm_eq_abs _ ▸ hM2 x).trans
       ((le_max_right M1 M2).trans ((le_max_right M0 _).trans (le_max_right 1 _)))⟩
  have hslice_w2p : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemPeriodicW2p p (fun x ↦ u (x, t)) ∧
      (fun x ↦ a x * periodicWeakLaplacian (fun y ↦ u (y, t)) x) =ᵐ[torusMeasure d]
        (fun x ↦ f (x, t)) := by
    filter_upwards [h_all, MemLp.ae_slice_memLp hp_top hu,
      MemLp.ae_slice_memLp hp_top hf] with t ht_rat ht_u ht_f
    refine memPeriodicW2p_of_div_elliptic_weak hp1 hp_top ha ha_pos ht_u ht_f fun φ hφ ↦ ?_
    have hu_t_int : Integrable (fun x ↦ u (x, t)) (torusMeasure d) :=
      memLp_one_iff_integrable.mp (ht_u.mono_exponent hp)
    have hf_t_int : Integrable (fun x ↦ f (x, t)) (torusMeasure d) :=
      memLp_one_iff_integrable.mp (ht_f.mono_exponent hp)
    have hdiff_0 : ∀ ε > 0,
        |(∫ x in unitCube d, u (x, t) * Δ (fun y ↦ a y * φ y) x) -
          ∫ x in unitCube d, f (x, t) * φ x| ≤ ε := by
      intro ε hε
      let Iu : ℝ := ∫ x in unitCube d, |u (x, t)|
      let If : ℝ := ∫ x in unitCube d, |f (x, t)|
      let Cw : ℝ := (4 * Ma) * Iu + If + 1
      have hIu_nn : 0 ≤ Iu := integral_nonneg fun _ ↦ abs_nonneg _
      have hIf_nn : 0 ≤ If := integral_nonneg fun _ ↦ abs_nonneg _
      have hCw : 0 < Cw := by positivity
      let δ := ε / (2 * Cw)
      obtain ⟨L, hL⟩ := exists_ratTrigPoly_C2_close hφ (ε := δ) (by positivity)
      have hL_cd := ratTrigPoly_isPeriodicContDiff L
      have hφ2 : IsPeriodicContDiff 2 φ :=
        hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      have hL2 : IsPeriodicContDiff 2 (ratTrigPoly L) :=
        hL_cd.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
      have haφ2 : IsPeriodicContDiff 2 (fun y ↦ a y * φ y) := ha.mul hφ2
      have haL2 : IsPeriodicContDiff 2 (fun y ↦ a y * ratTrigPoly L y) := ha.mul hL2
      have hi1 := integrable_smul_periodicContDiff hu_t_int (haφ2.laplacian_periodic (n := 0))
      have hi2 := integrable_smul_periodicContDiff hu_t_int (haL2.laplacian_periodic (n := 0))
      have hi3 := integrable_smul_periodicContDiff hf_t_int (hφ.of_le bot_le)
      have hi4 := integrable_smul_periodicContDiff hf_t_int (hL_cd.of_le bot_le)
      have h1 : |(∫ x in unitCube d, u (x, t) * Δ (fun y ↦ a y * φ y) x) -
          ∫ x in unitCube d, u (x, t) * Δ (fun y ↦ a y * ratTrigPoly L y) x| ≤
          Iu * ((4 * Ma) * δ) := by
        rw [← torusMeasure_eq, ← integral_sub (by simpa only [smul_eq_mul, mul_comm] using hi1)
          (by simpa only [smul_eq_mul, mul_comm] using hi2), ← Real.norm_eq_abs]
        calc ‖∫ x, u (x, t) * Δ (fun y ↦ a y * φ y) x -
              u (x, t) * Δ (fun y ↦ a y * ratTrigPoly L y) x ∂torusMeasure d‖
            ≤ ∫ x, |u (x, t)| * ((4 * Ma) * δ) ∂torusMeasure d := by
              refine norm_integral_le_of_norm_le (hu_t_int.norm.mul_const _)
                (ae_of_all _ fun x ↦ ?_)
              have hsub_fn : (fun y ↦ a y * (φ y - ratTrigPoly L y)) =
                  fun y ↦ a y * φ y - a y * ratTrigPoly L y := funext fun y ↦ by ring
              have hlap_d : Δ (fun y ↦ a y * φ y) x - Δ (fun y ↦ a y * ratTrigPoly L y) x =
                  Δ (fun y ↦ a y * (φ y - ratTrigPoly L y)) x := by
                rw [laplacian_sub_eq haφ2.1 haL2.1, hsub_fn]
              have hdiff_grad : ∇ (fun y ↦ φ y - ratTrigPoly L y) x =
                  ∇ φ x - ∇ (ratTrigPoly L) x := by
                have hfd : HasFDerivAt (fun y ↦ φ y - ratTrigPoly L y)
                    (fderiv ℝ φ x - fderiv ℝ (ratTrigPoly L) x) x :=
                  (hφ2.1.differentiable (by norm_num) x).hasFDerivAt.sub
                    (hL2.1.differentiable (by norm_num) x).hasFDerivAt
                dsimp [gradient]; rw [hfd.fderiv, map_sub]
              have hdiff_lap : Δ (fun y ↦ φ y - ratTrigPoly L y) x =
                  Δ φ x - Δ (ratTrigPoly L) x :=
                (laplacian_sub_eq hφ2.1 hL2.1 x).symm
              have hle_pt : |Δ (fun y ↦ a y * (φ y - ratTrigPoly L y)) x| ≤ (4 * Ma) * δ := by
                rw [laplacian_mul_of_contDiff ha.1 (hφ2.1.sub hL2.1) x, hdiff_grad, hdiff_lap]
                have hxa := ha_bd x
                have hxL := hL x
                have hcs : |⟪∇ a x, ∇ φ x - ∇ (ratTrigPoly L) x⟫_ℝ| ≤
                    ‖∇ a x‖ * ‖∇ φ x - ∇ (ratTrigPoly L) x‖ :=
                  abs_real_inner_le_norm _ _
                have h1p : |a x * (Δ φ x - Δ (ratTrigPoly L) x)| ≤ Ma * δ := by
                  rw [abs_mul, abs_sub_comm]
                  exact mul_le_mul hxa.1 hxL.2.2.le (abs_nonneg _) hMa_pos.le
                have h2p : |2 * ⟪∇ a x, ∇ φ x - ∇ (ratTrigPoly L) x⟫_ℝ| ≤ 2 * (Ma * δ) := by
                  rw [abs_mul, abs_of_pos two_pos]
                  refine mul_le_mul_of_nonneg_left (hcs.trans ?_) two_pos.le
                  rw [norm_sub_rev]
                  exact mul_le_mul hxa.2.1 hxL.2.1.le (norm_nonneg _) hMa_pos.le
                have h3p : |Δ a x * (φ x - ratTrigPoly L x)| ≤ Ma * δ := by
                  rw [abs_mul, abs_sub_comm]
                  exact mul_le_mul hxa.2.2 hxL.1.le (abs_nonneg _) hMa_pos.le
                calc |a x * (Δ φ x - Δ (ratTrigPoly L) x) +
                      2 * ⟪∇ a x, ∇ φ x - ∇ (ratTrigPoly L) x⟫_ℝ +
                      Δ a x * (φ x - ratTrigPoly L x)|
                    ≤ |a x * (Δ φ x - Δ (ratTrigPoly L) x) +
                        2 * ⟪∇ a x, ∇ φ x - ∇ (ratTrigPoly L) x⟫_ℝ| +
                        |Δ a x * (φ x - ratTrigPoly L x)| := abs_add_le _ _
                  _ ≤ (|a x * (Δ φ x - Δ (ratTrigPoly L) x)| +
                        |2 * ⟪∇ a x, ∇ φ x - ∇ (ratTrigPoly L) x⟫_ℝ|) +
                        |Δ a x * (φ x - ratTrigPoly L x)| :=
                      add_le_add (abs_add_le _ _) le_rfl
                  _ ≤ (Ma * δ + 2 * (Ma * δ)) + Ma * δ :=
                      add_le_add (add_le_add h1p h2p) h3p
                  _ = (4 * Ma) * δ := by ring
              rw [← mul_sub, hlap_d, Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_left hle_pt (abs_nonneg _)
          _ = Iu * ((4 * Ma) * δ) := by rw [integral_mul_const, torusMeasure_eq]
      have h2 : |(∫ x in unitCube d, f (x, t) * φ x) -
          ∫ x in unitCube d, f (x, t) * ratTrigPoly L x| ≤ If * δ := by
        rw [← torusMeasure_eq, ← integral_sub (by simpa only [smul_eq_mul, mul_comm] using hi3)
          (by simpa only [smul_eq_mul, mul_comm] using hi4), ← Real.norm_eq_abs]
        calc ‖∫ x, f (x, t) * φ x - f (x, t) * ratTrigPoly L x ∂torusMeasure d‖
            ≤ ∫ x, |f (x, t)| * δ ∂torusMeasure d := by
              refine norm_integral_le_of_norm_le (hf_t_int.norm.mul_const _)
                (ae_of_all _ fun x ↦ ?_)
              rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hL x).1.le (abs_nonneg _)
          _ = If * δ := by rw [integral_mul_const, torusMeasure_eq]
      calc |(∫ x in unitCube d, u (x, t) * Δ (fun y ↦ a y * φ y) x) -
            ∫ x in unitCube d, f (x, t) * φ x|
          = |((∫ x in unitCube d, u (x, t) * Δ (fun y ↦ a y * φ y) x) -
                ∫ x in unitCube d, u (x, t) * Δ (fun y ↦ a y * ratTrigPoly L y) x) -
              ((∫ x in unitCube d, f (x, t) * φ x) -
                ∫ x in unitCube d, f (x, t) * ratTrigPoly L x)| := by
            rw [ht_rat L]; ring_nf
        _ ≤ Iu * ((4 * Ma) * δ) + If * δ := (abs_sub _ _).trans (add_le_add h1 h2)
        _ ≤ Cw * δ := by
            have hle : Iu * ((4 * Ma) * δ) + If * δ = ((4 * Ma) * Iu + If) * δ := by ring
            rw [hle]
            exact mul_le_mul_of_nonneg_right (by dsimp [Cw]; linarith) (by positivity)
        _ = ε / 2 := by dsimp [δ]; field_simp
        _ ≤ ε := half_le_self hε.le
    exact sub_eq_zero.mp <| abs_eq_zero.mp <| le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by simpa [zero_add] using hdiff_0 ε hε) (abs_nonneg _)
  obtain ⟨C, hC_nn, hC_bd⟩ := exists_periodicW2pNorm_le_of_elliptic hp1 hp_top ha0 ha_pos
    (b := fun _ ↦ 0) (β := 0) aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by simp)
    (c := fun _ ↦ 0) (γ := 0) aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by simp)
  let B : ℝ → ℝ := fun t ↦ C * ((eLpNorm (fun x ↦ f (x, t)) p (torusMeasure d)).toReal +
    (eLpNorm (fun x ↦ u (x, t)) p (torusMeasure d)).toReal)
  have h_sl_mem : ∀ v : Euc d × ℝ → ℝ, MemLp v p (cylinderMeasure d T) →
      MemLp (fun t ↦ (eLpNorm (fun x ↦ v (x, t)) p (torusMeasure d)).toReal) p
        (volume.restrict (Set.Ioo 0 T)) := fun v hv ↦ by
    have hpow := MemLp.eLpNorm_slice_memLp hp0 hp_top hv
    have hasm : AEStronglyMeasurable
        (fun t ↦ (eLpNorm (fun x ↦ v (x, t)) p (torusMeasure d)).toReal)
        (volume.restrict (Set.Ioo 0 T)) := by
      rw [show (fun t ↦ (eLpNorm (fun x ↦ v (x, t)) p (torusMeasure d)).toReal) =
          fun t ↦ ((eLpNorm (fun x ↦ v (x, t)) p (torusMeasure d)).toReal ^ p.toReal) ^
            p.toReal⁻¹ from funext fun t ↦
          (Real.rpow_rpow_inv ENNReal.toReal_nonneg hp_pos.ne').symm]
      exact (hpow.1.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
    exact (memLp_iff_integrable_norm_rpow_loc hp0 hp_top hasm).mpr
      (hpow.1.congr (ae_of_all _ fun t ↦ by
        dsimp only; rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]))
  have hB_mem : MemLp B p (volume.restrict (Set.Ioo 0 T)) :=
    ((h_sl_mem f hf).add (h_sl_mem u hu)).const_mul C
  have hB_bd : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      periodicW2pNorm d p (fun x ↦ u (x, t)) ≤ B t := by
    filter_upwards [hslice_w2p, MemLp.ae_slice_memLp hp_top hf,
      MemLp.ae_slice_memLp hp_top hu] with t ht ht_f ht_u
    exact hC_bd ht.1 ht_f (by filter_upwards [ht.2] with x hx; simp [hx])
  obtain ⟨hu_w2p, h_ibp_c2⟩ := exists_cylWeakHessian_of_ae_slice hT hp hp_top hu
    (hslice_w2p.mono fun _ ht ↦ ht.1) ⟨B, hB_mem, hB_bd⟩
  refine ⟨hu_w2p, ?_⟩
  have ha_cyl0 : IsCylinderContDiff T 0 (fun q : Euc d × ℝ ↦ a q.1) :=
    ⟨ha0.1.comp contDiff_fst, fun x t k ↦ ha0.2 x k⟩
  have h_al_int : Integrable (fun q : Euc d × ℝ ↦ a q.1 * cylWeakLaplacian T u q)
      (cylinderMeasure d T) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff
      ((hu_w2p.memLp_laplacian hT).mono_exponent hp |>.integrable le_rfl) ha_cyl0
  have hae0 := ae_eq_zero_of_integral_cylinder_contDiff_mul_eq_zero hT (h_al_int.sub hf_int)
    fun φ hφ ↦ ?_
  · filter_upwards [hae0] with q hq; exact sub_eq_zero.mp hq
  have hψ : IsCylinderContDiff T 2 (fun z ↦ a z.1 * φ z) :=
    ⟨(ha.1.comp contDiff_fst).mul
      (hφ.1.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))),
      fun x t k ↦ by dsimp only; rw [ha.2 x k, hφ.1.2 x t k]⟩
  have hi1 : Integrable (fun q : Euc d × ℝ ↦ (a q.1 * cylWeakLaplacian T u q) * φ q)
      (cylinderMeasure d T) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff h_al_int
      (hφ.1.of_le bot_le)
  have hi2 : Integrable (fun q : Euc d × ℝ ↦ f q * φ q) (cylinderMeasure d T) := by
    simpa only [smul_eq_mul, mul_comm] using integrable_smul_cylinderContDiff hf_int
      (hφ.1.of_le bot_le)
  rw [setIntegral_cylinderSet_eq_cylinder,
    show (fun q ↦ ((fun p ↦ a p.1 * cylWeakLaplacian T u p) - f) q * φ q) =
      fun q ↦ (a q.1 * cylWeakLaplacian T u q) * φ q - f q * φ q from
        funext fun _ ↦ by dsimp only [Pi.sub_apply]; ring,
    integral_sub hi1 hi2, ← setIntegral_cylinderSet_eq_cylinder,
    ← setIntegral_cylinderSet_eq_cylinder, setIntegral_congr_fun (measurableSet_cylinderSet d T)
      (fun q _ ↦ by ring : ∀ q ∈ cylinderSet d T,
        (a q.1 * cylWeakLaplacian T u q) * φ q = (a q.1 * φ q) * cylWeakLaplacian T u q),
    ← h_ibp_c2 (fun z ↦ a z.1 * φ z) hψ, hweak φ hφ, sub_self]

end ParabolicRemark25

end Papers.arxiv_2604_00681
