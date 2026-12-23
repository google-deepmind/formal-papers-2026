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

public import Papers.arxiv_2611_07837.BDGaussGreenSmooth
public import Papers.arxiv_2611_07837.StrictRecoveryMoll
public import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Section 5.5 (Part 2): 1D Bi-Lipschitz Strip Bound, Shifted Mollification, & Interior Cutoff

Geometric and analytic lemmas supporting `BDGaussGreen.lean`:

1. **Planar coordinate equivalence**: `euclid2ToProd : R2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)` and
   `exists_isLipschitzDomainWith_euclid2Prod`.
2. **1D bi-Lipschitz strip inequality**: `map_volume_le_two_smul_of_half_expand` and
   `lintegral_oblique_strip_le`.
3. **Inward-shifted mollification**: `shiftMollFn` (`ρ_δ * (ũ(· + t • e_in))`), exact convolution
   formulas for `perpGradFn` and `td2Classical`, and `L¹` convergence as `t → 0⁺`.
4. **Interior cutoff orthogonality**: `interior_cutoff_eq_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2611_07837

/-! ### 1. Planar Isometry `R2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)` and Lipschitz Domain Bridge -/

/-- Linear isometry equivalence `R2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ)` sending `x` to `(x 0, x 1)`. -/
@[expose]
def euclid2ToProd : R2 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun x := WithLp.toLp 2 (x 0, x 1)
  invFun z := mkR2 z.fst z.snd
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv z := by
    apply WithLp.ofLp_injective 2
    ext1 <;> simp
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext1 <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext1 <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]

@[simp] lemma fst_euclid2ToProd (x : R2) : (euclid2ToProd x).fst = x 0 := rfl
@[simp] lemma snd_euclid2ToProd (x : R2) : (euclid2ToProd x).snd = x 1 := rfl
@[simp] lemma euclid2ToProd_symm_zero (z : WithLp 2 (ℝ × ℝ)) : euclid2ToProd.symm z 0 = z.fst := by
  change (mkR2 z.fst z.snd) 0 = z.fst; simp
@[simp] lemma euclid2ToProd_symm_one (z : WithLp 2 (ℝ × ℝ)) : euclid2ToProd.symm z 1 = z.snd := by
  change (mkR2 z.fst z.snd) 1 = z.snd; simp

/-- Transport of `Set.IsLipschitzDomainWith` from `R2` to `WithLp 2 (ℝ × ℝ)`. -/
theorem exists_isLipschitzDomainWith_euclid2Prod {Ω : Set R2} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ L : ℝ≥0, (euclid2ToProd '' Ω).IsLipschitzDomainWith L ∧
      Bornology.IsBounded (euclid2ToProd '' Ω) := by
  have hd : 0 < 2 := by norm_num
  obtain ⟨L, hL, _hb⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let iso1 : EuclideanSpace ℝ (Fin (2 - 1)) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun v ↦ v 0
      invFun := fun s ↦ EuclideanSpace.single 0 s
      left_inv := fun v ↦ by ext i; fin_cases i; simp
      right_inv := fun s ↦ by simp
      map_add' := fun u v ↦ by simp
      map_smul' := fun c v ↦ by simp
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs]; rfl }
  let g : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) :=
    { toFun := fun z ↦ WithLp.toLp 2 (z.fst, iso1 z.snd)
      invFun := fun w ↦ WithLp.toLp 2 (w.fst, iso1.symm w.snd)
      left_inv := fun z ↦ by
        apply WithLp.ofLp_injective 2; ext1 <;> simp
      right_inv := fun w ↦ by
        apply WithLp.ofLp_injective 2; ext1 <;> simp
      map_add' := fun z₁ z₂ ↦ by
        apply WithLp.ofLp_injective 2; ext1 <;> simp [map_add]
      map_smul' := fun c z ↦ by
        apply WithLp.ofLp_injective 2; ext1 <;> simp [map_smul]
      norm_map' := fun z ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        simp [iso1.norm_map] }
  refine ⟨L, ?_, ?_⟩
  · have hA : (euclid2ToProd.toAffineIsometryEquiv '' Ω).IsLipschitzDomainWith L := by
      have hchart : ∀ p ∈ frontier (euclid2ToProd '' Ω),
          (euclid2ToProd '' Ω).IsLipschitzDomainAtWith L p := fun p hp ↦ by
        have hq : (TauCeti.PDE.euclideanSplitEquiv hd) (euclid2ToProd.symm p) ∈
            frontier (TauCeti.PDE.euclideanSplitEquiv hd '' Ω) := by
          have hx : euclid2ToProd.symm p ∈ frontier Ω := by
            have hfr := euclid2ToProd.symm.toHomeomorph.image_frontier (euclid2ToProd '' Ω)
            have hpre : (euclid2ToProd.symm.toHomeomorph : _ → _) '' (euclid2ToProd '' Ω) = Ω := by
              ext x; simp
            rw [hpre] at hfr
            rw [← hfr]
            exact ⟨p, hp, rfl⟩
          have hmem_fr : TauCeti.PDE.euclideanSplitEquiv hd (euclid2ToProd.symm p) ∈
              (TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph '' frontier Ω := ⟨_, hx, rfl⟩
          rwa [(TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph.image_frontier Ω] at hmem_fr
        obtain ⟨e, φ, a, b, heq0, hc⟩ :=
          (Set.isLipschitzDomainAtWith_iff _ _ _).mp
            (((Set.isLipschitzDomainWith_iff _ _).mp hL).2 _ hq)
        let e0 : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ]
            WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (2 - 1))) :=
          (euclid2ToProd.symm.trans (TauCeti.PDE.euclideanSplitEquiv hd)).toAffineIsometryEquiv
        let e' : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) :=
          e0.trans (e.trans g.toAffineIsometryEquiv)
        rw [Set.isLipschitzDomainAtWith_iff (E := ℝ)]
        refine ⟨e', φ ∘ iso1.symm, a, b, ?_, ?_⟩
        · change g (e (TauCeti.PDE.euclideanSplitEquiv hd (euclid2ToProd.symm p))) = 0
          rw [heq0, map_zero]
        · rw [Set.isLipschitzChartWith_iff] at hc ⊢
          refine ⟨hc.1, hc.2.1, by simp [hc.2.2.1],
            by simpa [mul_one] using hc.2.2.2.1.comp iso1.symm.lipschitzWith, fun z hz ↦ ?_⟩
          have hgz : g.symm z ∈ TauCeti.normalCylinder a b := by
            rw [TauCeti.mem_normalCylinder] at hz ⊢
            refine ⟨hz.1, hz.2.1, ?_⟩
            change ‖iso1.symm z.snd‖ < b
            simpa [iso1.symm.norm_map] using hz.2.2
          have hiff := hc.2.2.2.2 (g.symm z) hgz
          have he_eq : e'.symm z =
              euclid2ToProd ((TauCeti.PDE.euclideanSplitEquiv hd).symm (e.symm (g.symm z))) := by
            rfl
          rw [he_eq]
          constructor
          · rintro ⟨x, hx, hxe⟩
            have hx' := euclid2ToProd.injective hxe
            have hmem' : e.symm (g.symm z) ∈ TauCeti.PDE.euclideanSplitEquiv hd '' Ω :=
              ⟨x, hx, by rw [hx', LinearIsometryEquiv.apply_symm_apply]⟩
            exact hiff.mp hmem'
          · intro hlt
            obtain ⟨x, hx, hxe⟩ := hiff.mpr hlt
            refine ⟨x, hx, ?_⟩
            rw [← hxe, LinearIsometryEquiv.symm_apply_apply]
      rw [Set.isLipschitzDomainWith_iff]
      refine ⟨?_, hchart⟩
      have hopenΩ : IsOpen Ω := by
        have hopen1 : IsOpen (TauCeti.PDE.euclideanSplitEquiv hd '' Ω) :=
          ((Set.isLipschitzDomainWith_iff _ _).mp hL).1
        have hpre : (TauCeti.PDE.euclideanSplitEquiv hd).symm.toHomeomorph ''
            (TauCeti.PDE.euclideanSplitEquiv hd '' Ω) = Ω := by ext x; simp
        rw [← hpre]
        exact (TauCeti.PDE.euclideanSplitEquiv hd).symm.toHomeomorph.isOpen_image.mpr hopen1
      exact euclid2ToProd.toHomeomorph.isOpen_image.mpr hopenΩ
    exact hA
  · exact euclid2ToProd.lipschitzWith.isBounded_image (isBoundedLipschitzDomain_iff.mp hΩ).1

/-! ### 2. 1D Bi-Lipschitz Expansion & Oblique Strip Integral Inequality -/

/-- A continuous function `ψ : ℝ → ℝ` expanding by at least `1/2` satisfies
`Measure.map ψ volume ≤ 2 • volume`. -/
lemma map_volume_le_two_smul_of_half_expand {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hexp : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → (1 / 2 : ℝ) * (t₂ - t₁) ≤ ψ t₂ - ψ t₁) :
    Measure.map ψ volume ≤ (2 : ℝ≥0∞) • volume := by
  have hstrict : StrictMono ψ := fun a b hab ↦ by linarith [hexp a b hab.le]
  have hsurj : Function.Surjective ψ := fun y ↦ by
    by_cases hy : ψ 0 ≤ y
    · have hhi : y ≤ ψ (2 * (y - ψ 0)) := by
        have := hexp 0 (2 * (y - ψ 0)) (by linarith)
        linarith
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * (y - ψ 0))
        hcont.continuousOn ⟨hy, hhi⟩
      exact ⟨t, ht⟩
    · push Not at hy
      have hlo : ψ (2 * (y - ψ 0)) ≤ y := by
        have := hexp (2 * (y - ψ 0)) 0 (by linarith)
        linarith
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : 2 * (y - ψ 0) ≤ (0 : ℝ))
        hcont.continuousOn ⟨hlo, hy.le⟩
      exact ⟨t, ht⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective ψ ⟨hstrict.injective, hsurj⟩
  have hlip : LipschitzWith 2 e.symm := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, Real.dist_eq]
    change |e.symm a - e.symm b| ≤ (2 : ℝ) * |a - b|
    wlog hab : e.symm a ≤ e.symm b generalizing a b
    · rw [abs_sub_comm (e.symm a), abs_sub_comm a]
      exact this b a (le_of_not_ge hab)
    have h1 := hexp (e.symm a) (e.symm b) hab
    have hψa : ψ (e.symm a) = a := e.apply_symm_apply a
    have hψb : ψ (e.symm b) = b := e.apply_symm_apply b
    rw [hψa, hψb] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (by linarith)]
    linarith
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply hcont.measurable hs, smul_apply, smul_eq_mul]
  have heq : ψ ⁻¹' s = e.symm '' s := by
    ext t; constructor
    · intro ht; exact ⟨ψ t, ht, e.symm_apply_apply t⟩
    · rintro ⟨y, hy, rfl⟩
      have h : ψ (e.symm y) = y := e.apply_symm_apply y
      simp only [Set.mem_preimage, h]
      exact hy
  rw [heq, ← MeasureTheory.hausdorffMeasure_real]
  simpa using hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) s

/-- **Oblique strip integral inequality**: for `L`-Lipschitz `φ : ℝ → ℝ`,
`ε₀ = 1 / (2 * (L + 1))`, `σ ∈ {-1, 1}`, and measurable `F : WithLp 2 (ℝ × ℝ) → ℝ≥0∞`:
`∫⁻ y in (-b, b), ∫⁻ τ in (0, ρ), F (φ y + τ, y + σ ε₀ τ) ≤ 2 * ∫⁻ z in S, F z`. -/
lemma lintegral_oblique_strip_le {L : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith L φ)
    {σ : ℝ} (hσ : |σ| = 1) {b ρ : ℝ} (_hb : 0 < b) (_hρ : 0 < ρ)
    {F : WithLp 2 (ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let ε₀ : ℝ := 1 / (2 * ((L : ℝ) + 1))
    let S : Set (WithLp 2 (ℝ × ℝ)) :=
      {z | φ z.snd < z.fst ∧ z.fst < φ z.snd + (3 / 2 : ℝ) * ρ ∧
        |z.snd| < b + ε₀ * ρ}
    ∫⁻ y in Ioo (-b) b, ∫⁻ τ in Ioo (0 : ℝ) ρ,
        F (WithLp.toLp 2 (φ y + τ, y + σ * ε₀ * τ)) ≤
      2 * ∫⁻ z in S, F z ∂(Measure.map (WithLp.toLp 2) (volume.prod volume)) := by
  intro ε₀ S
  have hε₀_pos : 0 < ε₀ := by positivity
  have hLε₀ : (L : ℝ) * ε₀ ≤ 1 / 2 := by
    change (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) ≤ 1 / 2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hφ_lip : ∀ s₁ s₂ : ℝ, |φ s₁ - φ s₂| ≤ (L : ℝ) * |s₁ - s₂| := fun s₁ s₂ ↦ by
    simpa [Real.dist_eq] using hφ.dist_le_mul s₁ s₂
  have hmeas_toLp : Measurable (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).measurable
  have hmeas_S : MeasurableSet S := by
    have hfst : Measurable (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst) :=
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)).measurable
    have hsnd : Measurable (fun z : WithLp 2 (ℝ × ℝ) ↦ z.snd) :=
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ)).measurable
    have hφs : Measurable (fun z : WithLp 2 (ℝ × ℝ) ↦ φ z.snd) := hφ.continuous.measurable.comp hsnd
    exact (measurableSet_lt hφs hfst).inter
      ((measurableSet_lt hfst (hφs.add measurable_const)).inter
        (measurableSet_lt (continuous_abs.measurable.comp hsnd) measurable_const))
  have hcont_T : Continuous (fun p : ℝ × ℝ ↦ WithLp.toLp 2 (φ p.1 + p.2, p.1 + σ * ε₀ * p.2)) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      (((hφ.continuous.comp continuous_fst).add continuous_snd).prodMk
        (continuous_fst.add (continuous_const.mul continuous_snd)))
  calc ∫⁻ y in Ioo (-b) b, ∫⁻ τ in Ioo (0 : ℝ) ρ,
          F (WithLp.toLp 2 (φ y + τ, y + σ * ε₀ * τ))
      = ∫⁻ τ in Ioo (0 : ℝ) ρ, ∫⁻ y in Ioo (-b) b,
          F (WithLp.toLp 2 (φ y + τ, y + σ * ε₀ * τ)) := by
            have hm : Measurable (fun p : ℝ × ℝ ↦
                F (WithLp.toLp 2 (φ p.1 + p.2, p.1 + σ * ε₀ * p.2))) :=
              hF.comp hcont_T.measurable
            exact lintegral_lintegral_swap (μ := volume.restrict (Ioo (-b) b))
              (ν := volume.restrict (Ioo (0 : ℝ) ρ)) hm.aemeasurable
    _ ≤ ∫⁻ τ in Ioo (0 : ℝ) ρ, ∫⁻ s in Ioo (-(b + ε₀ * ρ)) (b + ε₀ * ρ),
          F (WithLp.toLp 2 (φ (s - σ * ε₀ * τ) + τ, s)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_
        have hshift := lintegral_indicator (μ := volume) (measurableSet_Ioo (a := -b) (b := b))
          (fun y ↦ F (WithLp.toLp 2 (φ y + τ, y + σ * ε₀ * τ)))
        rw [← hshift, ← lintegral_add_right_eq_self _ (-(σ * ε₀ * τ))]
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun s ↦ ?_
        by_cases hs : s + -(σ * ε₀ * τ) ∈ Ioo (-b) b
        · have hs_in : s ∈ Ioo (-(b + ε₀ * ρ)) (b + ε₀ * ρ) := by
            have hstep : |σ * ε₀ * τ| ≤ ε₀ * ρ := by
              rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos hε₀_pos, abs_of_pos hτ.1]
              exact mul_le_mul_of_nonneg_left hτ.2.le hε₀_pos.le
            have habs := abs_lt.mp (show |s| < b + ε₀ * ρ by
              have hlt' : |s - σ * ε₀ * τ| < b := by simpa only [sub_eq_add_neg] using abs_lt.mpr hs
              linarith [abs_sub_abs_le_abs_sub s (σ * ε₀ * τ)])
            exact ⟨by linarith, by linarith⟩
          simp only [← sub_eq_add_neg] at hs
          simp only [indicator_of_mem hs, indicator_of_mem hs_in, ← sub_eq_add_neg,
            sub_add_cancel]
          rfl
        · simp only [indicator_of_notMem hs, zero_le]
    _ = ∫⁻ s in Ioo (-(b + ε₀ * ρ)) (b + ε₀ * ρ), ∫⁻ τ in Ioo (0 : ℝ) ρ,
          F (WithLp.toLp 2 (φ (s - σ * ε₀ * τ) + τ, s)) := by
        have hm : Measurable (fun p : ℝ × ℝ ↦
            F (WithLp.toLp 2 (φ (p.2 - σ * ε₀ * p.1) + p.1, p.2))) :=
          hF.comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
            (((hφ.continuous.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).add
              continuous_fst).prodMk continuous_snd)).measurable
        exact lintegral_lintegral_swap (μ := volume.restrict (Ioo (0 : ℝ) ρ))
          (ν := volume.restrict (Ioo (-(b + ε₀ * ρ)) (b + ε₀ * ρ))) hm.aemeasurable
    _ ≤ ∫⁻ s in Ioo (-(b + ε₀ * ρ)) (b + ε₀ * ρ),
          2 * ∫⁻ x in Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ), F (WithLp.toLp 2 (x, s)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s _ ↦ ?_
        let ψ : ℝ → ℝ := fun τ ↦ φ (s - σ * ε₀ * τ) + τ
        have hψ_cont : Continuous ψ :=
          (hφ.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).add
            continuous_id
        have hψ_exp : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → (1 / 2 : ℝ) * (t₂ - t₁) ≤ ψ t₂ - ψ t₁ :=
          fun t₁ t₂ ht ↦ by
            have hd := hφ_lip (s - σ * ε₀ * t₂) (s - σ * ε₀ * t₁)
            have harg : |(s - σ * ε₀ * t₂) - (s - σ * ε₀ * t₁)| = ε₀ * (t₂ - t₁) := by
              rw [show (s - σ * ε₀ * t₂) - (s - σ * ε₀ * t₁) = -(σ * ε₀ * (t₂ - t₁)) by ring,
                abs_neg, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hε₀_pos,
                abs_of_nonneg (sub_nonneg.mpr ht)]
            rw [harg] at hd
            have hle := (le_abs_self (φ (s - σ * ε₀ * t₁) - φ (s - σ * ε₀ * t₂))).trans
              (by rw [abs_sub_comm])
            have hmul : (L : ℝ) * (ε₀ * (t₂ - t₁)) ≤ (1 / 2 : ℝ) * (t₂ - t₁) := by
              nlinarith [hLε₀, sub_nonneg.mpr ht]
            change (1 / 2 : ℝ) * (t₂ - t₁) ≤ (φ (s - σ * ε₀ * t₂) + t₂) -
              (φ (s - σ * ε₀ * t₁) + t₁)
            linarith
        have hmap_le := map_volume_le_two_smul_of_half_expand hψ_cont hψ_exp
        have hrange : ∀ τ ∈ Ioo (0 : ℝ) ρ, ψ τ ∈ Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ) :=
          fun τ hτ ↦ by
            have hlo := hψ_exp 0 τ hτ.1.le
            have hψ0 : ψ 0 = φ s := by simp [ψ]
            rw [hψ0] at hlo
            have hd := hφ_lip (s - σ * ε₀ * τ) s
            have harg : |(s - σ * ε₀ * τ) - s| = ε₀ * τ := by
              rw [show (s - σ * ε₀ * τ) - s = -(σ * ε₀ * τ) by ring, abs_neg,
                abs_mul, abs_mul, hσ, one_mul, abs_of_pos hε₀_pos, abs_of_pos hτ.1]
            rw [harg] at hd
            have hup := (le_abs_self (φ (s - σ * ε₀ * τ) - φ s)).trans hd
            have hmul : (L : ℝ) * (ε₀ * τ) ≤ (1 / 2 : ℝ) * τ := by nlinarith [hLε₀, hτ.1]
            have hτ1 : 0 < τ := hτ.1
            have hτ2 : τ < ρ := hτ.2
            exact ⟨by simp only [ψ] at hlo; linarith, by linarith⟩
        have hg_m : Measurable (fun x : ℝ ↦
            (Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ)).indicator (fun x ↦ F (WithLp.toLp 2 (x, s))) x) :=
          (hF.comp (hmeas_toLp.comp (measurable_id.prodMk measurable_const))).indicator
            measurableSet_Ioo
        calc ∫⁻ τ in Ioo (0 : ℝ) ρ, F (WithLp.toLp 2 (ψ τ, s))
            ≤ ∫⁻ τ, (Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ)).indicator
                (fun x ↦ F (WithLp.toLp 2 (x, s))) (ψ τ) := by
              rw [← lintegral_indicator measurableSet_Ioo]
              refine lintegral_mono fun τ ↦ ?_
              by_cases hτ : τ ∈ Ioo (0 : ℝ) ρ
              · simp [indicator_of_mem hτ, indicator_of_mem (hrange τ hτ)]
              · simp [indicator_of_notMem hτ]
          _ = ∫⁻ x, (Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ)).indicator
                (fun x ↦ F (WithLp.toLp 2 (x, s))) x ∂(Measure.map ψ volume) :=
              (lintegral_map hg_m hψ_cont.measurable).symm
          _ ≤ ∫⁻ x, (Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ)).indicator
                (fun x ↦ F (WithLp.toLp 2 (x, s))) x ∂((2 : ℝ≥0∞) • volume) :=
              lintegral_mono' hmap_le le_rfl
          _ = 2 * ∫⁻ x in Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ), F (WithLp.toLp 2 (x, s)) := by
              rw [lintegral_smul_measure, lintegral_indicator measurableSet_Ioo, smul_eq_mul]
    _ = 2 * ∫⁻ z in S, F z ∂(Measure.map (WithLp.toLp 2) (volume.prod volume)) := by
        rw [lintegral_const_mul _]
        · congr 1
          rw [setLIntegral_map hmeas_S hF hmeas_toLp]
          rw [← lintegral_indicator (hmeas_toLp hmeas_S), lintegral_prod_symm]
          · rw [← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun s ↦ ?_
            by_cases hs : s ∈ Ioo (-(b + ε₀ * ρ)) (b + ε₀ * ρ)
            · rw [indicator_of_mem hs, ← lintegral_indicator measurableSet_Ioo]
              refine lintegral_congr fun x ↦ ?_
              have habs : |s| < b + ε₀ * ρ := abs_lt.mpr hs
              by_cases hx : x ∈ Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ)
              · have hmem : (x, s) ∈ WithLp.toLp 2 ⁻¹' S := ⟨hx.1, hx.2, habs⟩
                simp [indicator_of_mem hx, indicator_of_mem hmem]
              · have hnot : (x, s) ∉ WithLp.toLp 2 ⁻¹' S := fun hm ↦ hx ⟨hm.1, hm.2.1⟩
                simp [indicator_of_notMem hx, indicator_of_notMem hnot]
            · rw [indicator_of_notMem hs]
              have h0 : ∀ x : ℝ, (WithLp.toLp 2 ⁻¹' S).indicator
                  (fun p : ℝ × ℝ ↦ F (WithLp.toLp 2 p)) (x, s) = 0 := fun x ↦
                indicator_of_notMem (fun hm ↦ by
                  have hm' : φ s < x ∧ x < φ s + (3 / 2 : ℝ) * ρ ∧ |s| < b + ε₀ * ρ := hm
                  exact hs (abs_lt.mp hm'.2.2)) _
              simp [h0]
          · exact ((hF.comp hmeas_toLp).indicator (hmeas_toLp hmeas_S)).aemeasurable
        · have h1 : Measurable (fun p : ℝ × ℝ ↦
              (Ioo (φ p.2) (φ p.2 + (3 / 2 : ℝ) * ρ)).indicator
                (fun x ↦ F (WithLp.toLp 2 (x, p.2))) p.1) := by
            have hset : MeasurableSet {p : ℝ × ℝ | φ p.2 < p.1 ∧ p.1 < φ p.2 + (3 / 2 : ℝ) * ρ} :=
              (measurableSet_lt (hφ.continuous.measurable.comp measurable_snd)
                measurable_fst).inter
                (measurableSet_lt measurable_fst
                  ((hφ.continuous.measurable.comp measurable_snd).add measurable_const))
            have hfun : (fun p : ℝ × ℝ ↦
                (Ioo (φ p.2) (φ p.2 + (3 / 2 : ℝ) * ρ)).indicator
                  (fun x ↦ F (WithLp.toLp 2 (x, p.2))) p.1) =
                {p : ℝ × ℝ | φ p.2 < p.1 ∧ p.1 < φ p.2 + (3 / 2 : ℝ) * ρ}.indicator
                  (fun p : ℝ × ℝ ↦ F (WithLp.toLp 2 p)) := by
              funext p
              by_cases hp : φ p.2 < p.1 ∧ p.1 < φ p.2 + (3 / 2 : ℝ) * ρ
              · have hp1 : p.1 ∈ Ioo (φ p.2) (φ p.2 + (3 / 2 : ℝ) * ρ) := hp
                have hp2 : p ∈ {q : ℝ × ℝ | φ q.2 < q.1 ∧ q.1 < φ q.2 + (3 / 2 : ℝ) * ρ} := hp
                simp [indicator_of_mem hp1, indicator_of_mem hp2]
              · have hp1 : p.1 ∉ Ioo (φ p.2) (φ p.2 + (3 / 2 : ℝ) * ρ) := hp
                have hp2 : p ∉ {q : ℝ × ℝ | φ q.2 < q.1 ∧ q.1 < φ q.2 + (3 / 2 : ℝ) * ρ} := hp
                simp [indicator_of_notMem hp1, indicator_of_notMem hp2]
            rw [hfun]
            exact (hF.comp hmeas_toLp).indicator hset
          have h2 : Measurable (fun s : ℝ ↦ ∫⁻ x : ℝ,
              (Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ)).indicator
                (fun x ↦ F (WithLp.toLp 2 (x, s))) x) := h1.lintegral_prod_left'
          have hfun2 : (fun s : ℝ ↦ ∫⁻ x in Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ),
              F (WithLp.toLp 2 (x, s))) = fun s : ℝ ↦ ∫⁻ x : ℝ,
              (Ioo (φ s) (φ s + (3 / 2 : ℝ) * ρ)).indicator
                (fun x ↦ F (WithLp.toLp 2 (x, s))) x := by
            funext s; exact (lintegral_indicator measurableSet_Ioo _).symm
          rw [hfun2]
          exact h2

/-! ### 3. Inward-Shifted Mollification & `L¹` Convergence -/

/-- Shifted smooth compactly supported mollification `ρ_δ * (ũ(· + h))` of `u ∈ W^{1,1}_0(Ω)`
extended by zero to `ℝ²`. -/
def shiftMollFn {Ω : Opens R2} (u : W1p volume Ω 1) (hu : u ∈ w1p0Submodule volume Ω 1)
    (h : R2) (δ : ℝ) (hδ : 0 < δ) : R2 → ℝ :=
  let u0 : W1p0 volume Ω 1 := ⟨u, hu⟩
  let uext : W1p volume ⊤ 1 := (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u0).val
  let f : R2 → ℝ := fun y ↦ W1p.value uext (y + h)
  (stdBump δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

lemma shiftMollFn_def {Ω : Opens R2} (u : W1p volume Ω 1) (hu : u ∈ w1p0Submodule volume Ω 1)
    (h : R2) (δ : ℝ) (hδ : 0 < δ) (x : R2) :
    shiftMollFn u hu h δ hδ x =
      ∫ q : R2, (stdBump δ hδ).normed volume q *
        W1p.value (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) ⟨u, hu⟩).val (x - q + h) := by
  simp only [shiftMollFn, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

lemma contDiff_shiftMollFn {Ω : Opens R2} (u : W1p volume Ω 1) (hu : u ∈ w1p0Submodule volume Ω 1)
    (h : R2) (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ (⊤ : ℕ∞) (shiftMollFn u hu h δ hδ) := by
  let u0 : W1p0 volume Ω 1 := ⟨u, hu⟩
  let uext : W1p volume ⊤ 1 := (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) u0).val
  have h1 : Integrable (W1p.value uext) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using L1.integrable_coeFn (W1p.value uext)
  have h2 : LocallyIntegrable (fun y ↦ W1p.value uext (y + h)) volume :=
    (h1.comp_add_right h).locallyIntegrable
  exact (stdBump δ hδ).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (stdBump δ hδ).contDiff_normed h2

/-- Shift-and-mollify `L¹` convergence: for any `f : Lp E 1 volume`,
`∫ ‖(ρ_{δ(t)} * (f(· + t • v))) x - f x‖ → 0` as `t → 0⁺` when `δ(t) → 0⁺`. -/
lemma tendsto_l1_normedBump_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Lp E 1 (volume : Measure R2)) (v : R2)
    {δ : ℝ → ℝ} (hδ_pos : ∀ t > 0, 0 < δ t) (hδ_tend : Tendsto δ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ∫ x : R2, ‖((stdBump (δ t) (hδ_pos t ht)).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y ↦ f (y + t • v))) x - f x‖
      else 0) (𝓝[>] 0) (𝓝 0) := by
  have hbump_tend : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        ∫ x : R2, ‖((stdBump (δ t) (hδ_pos t ht)).normed volume
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x - f x‖
      else 0) (𝓝[>] 0) (𝓝 0) := by
    have h1 := TauCeti.tendsto_normedBumpLp (E := R2) (F := E) (p := 1) ENNReal.one_ne_top
      (l := 𝓝[>] (0 : ℝ))
      (phi := fun t : ℝ ↦ if ht : 0 < t then stdBump (δ t) (hδ_pos t ht) else stdBump 1 one_pos)
      (hphi := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have h2 := Metric.tendsto_nhds.mp hδ_tend ε hε
        filter_upwards [self_mem_nhdsWithin, h2] with t ht htd
        have ht' : 0 < t := ht
        rw [dite_eq_left ht', rOut_stdBump]
        exact htd) f
    have h2 : Tendsto (fun t : ℝ ↦
        ‖normedBumpLp ENNReal.one_ne_top
          (if ht : 0 < t then stdBump (δ t) (hδ_pos t ht) else stdBump 1 one_pos) volume f - f‖)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp h1
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [dite_eq_left ht', dite_eq_left ht']
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    have hconv := normedBumpLp_ae_eq_convolution (E := R2) (F := E) (p := 1) ENNReal.one_ne_top
      (stdBump (δ t) (hδ_pos t ht')) (Lp.memLp f)
    have htoLp : (Lp.memLp f).toLp (f : R2 → E) = f := by
      apply Lp.ext; exact (Lp.memLp f).coeFn_toLp
    rw [htoLp] at hconv
    filter_upwards [Lp.coeFn_sub
      (normedBumpLp ENNReal.one_ne_top (stdBump (δ t) (hδ_pos t ht')) volume f) f, hconv]
      with x hsub hc
    rw [hsub, Pi.sub_apply, hc]
  have hshift_tend : Tendsto (fun t : ℝ ↦ ∫ x : R2, ‖f (x + t • v) - f x‖) (𝓝[>] 0) (𝓝 0) := by
    have htv : Tendsto (fun t : ℝ ↦ t • v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := ((Lp.memLp f).tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top).comp htv
    have hto := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simp only [ENNReal.toReal_zero, Function.comp_def] at hto
    refine hto.congr fun t ↦ ?_
    have hint : Integrable (fun x : R2 ↦ f (x + t • v) - f x) volume :=
      ((L1.integrable_coeFn f).comp_add_right (t • v)).sub (L1.integrable_coeFn f)
    rw [eLpNorm_one_eq_lintegral_eNorm,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hint.aestronglyMeasurable
  refine squeeze_zero_norm' ?_ (by simpa using hshift_tend.add hbump_tend)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [dite_eq_left ht', dite_eq_left ht',
    Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  set φ := stdBump (δ t) (hδ_pos t ht')
  have hf_int : Integrable (f : R2 → E) volume := L1.integrable_coeFn f
  have hfs_int : Integrable (fun y : R2 ↦ f (y + t • v)) volume := hf_int.comp_add_right (t • v)
  have hρ_nn : ∀ q : R2, 0 ≤ φ.normed volume q := fun q ↦ φ.nonneg_normed q
  have hρ_int : Integrable (φ.normed volume) volume := φ.integrable_normed
  have hρ_one : ∫ q : R2, φ.normed volume q = 1 := φ.integral_normed
  have hdiff_conv : ∀ x : R2,
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y ↦ f (y + t • v))) x -
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x =
      ∫ q : R2, φ.normed volume q • (f (x - q + t • v) - f (x - q)) := fun x ↦ by
    have h1 : Integrable (fun q : R2 ↦ φ.normed volume q • f (x - q + t • v)) volume := by
      obtain ⟨M, hM⟩ := φ.hasCompactSupport_normed.exists_bound_of_continuous
        (φ.contDiff_normed (μ := volume) (n := (0 : ℕ∞))).continuous
      exact ((hfs_int.comp_sub_left x).norm.const_mul (max M 0)).mono'
        ((φ.contDiff_normed (μ := volume) (n := (0 : ℕ∞))).continuous.aestronglyMeasurable.smul
          (hfs_int.comp_sub_left x).aestronglyMeasurable)
        (ae_of_all _ fun q ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hρ_nn q)]
          have hMq : ‖φ.normed volume q‖ ≤ M := hM q
          exact mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hMq.trans (le_max_left _ _)))
            (norm_nonneg _))
    have h2 : Integrable (fun q : R2 ↦ φ.normed volume q • f (x - q)) volume := by
      obtain ⟨M, hM⟩ := φ.hasCompactSupport_normed.exists_bound_of_continuous
        (φ.contDiff_normed (μ := volume) (n := (0 : ℕ∞))).continuous
      exact ((hf_int.comp_sub_left x).norm.const_mul (max M 0)).mono'
        ((φ.contDiff_normed (μ := volume) (n := (0 : ℕ∞))).continuous.aestronglyMeasurable.smul
          (hf_int.comp_sub_left x).aestronglyMeasurable)
        (ae_of_all _ fun q ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hρ_nn q)]
          have hMq : ‖φ.normed volume q‖ ≤ M := hM q
          exact mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hMq.trans (le_max_left _ _)))
            (norm_nonneg _))
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
    rw [← integral_sub h1 h2]
    exact integral_congr_ae (ae_of_all _ fun q ↦ (smul_sub _ _ _).symm)
  have hL1_shift :
      ∫ x : R2, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ f (y + t • v))) x -
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x‖ ≤
      ∫ x : R2, ‖f (x + t • v) - f x‖ := by
    have h1 : ∀ x : R2,
        ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun y ↦ f (y + t • v))) x -
          (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x‖ ≤
        ∫ q : R2, φ.normed volume q * ‖f (x - q + t • v) - f (x - q)‖ := fun x ↦ by
      rw [hdiff_conv x]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      exact integral_congr_ae (ae_of_all _ fun q ↦ by
        dsimp only; rw [norm_smul, Real.norm_of_nonneg (hρ_nn q)])
    have hprod_int : Integrable (fun p : R2 × R2 ↦
        φ.normed volume p.2 * ‖f (p.1 - p.2 + t • v) - f (p.1 - p.2)‖)
        (volume.prod volume) := by
      have hsub_int : Integrable (fun z : R2 ↦ ‖f (z + t • v) - f z‖) volume :=
        (hfs_int.sub hf_int).norm
      have hsub_m : Measurable (fun p : R2 × R2 ↦ p.1 - p.2) :=
        (continuous_fst.sub continuous_snd).measurable
      have hm_sub : QuasiMeasurePreserving (fun p : R2 × R2 ↦ p.1 - p.2)
          (volume.prod volume) volume :=
        ⟨hsub_m.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ by
          rw [Measure.map_apply hsub_m hs, Measure.prod_apply_symm (hsub_m hs)]
          refine (lintegral_eq_zero_iff' (by
            have hmeas : Measurable (fun q : R2 ↦ volume ((fun x : R2 ↦ (x, q)) ⁻¹'
                ((fun p : R2 × R2 ↦ p.1 - p.2) ⁻¹' s))) :=
              measurable_measure_prodMk_right (hsub_m hs)
            exact hmeas.aemeasurable)).mpr (ae_of_all _ fun q ↦ ?_)
          have : (fun x : R2 ↦ (x, q)) ⁻¹' ((fun p : R2 × R2 ↦ p.1 - p.2) ⁻¹' s) =
              (fun x : R2 ↦ x + (-q)) ⁻¹' s := by ext x; simp [sub_eq_add_neg]
          dsimp only [Pi.zero_apply]
          rw [this, measure_preimage_add_right, h0]⟩
      have hm : AEStronglyMeasurable (fun p : R2 × R2 ↦
          φ.normed volume p.2 * ‖f (p.1 - p.2 + t • v) - f (p.1 - p.2)‖)
          (volume.prod volume) :=
        ((φ.contDiff_normed (μ := volume) (n := (0 : ℕ∞))).continuous.aestronglyMeasurable
          |>.comp_snd).mul (hsub_int.aestronglyMeasurable.comp_quasiMeasurePreserving hm_sub)
      rw [integrable_prod_iff' hm]
      refine ⟨ae_of_all _ fun q ↦ (hsub_int.comp_sub_right q).const_mul (φ.normed volume q), ?_⟩
      have heq : (fun q : R2 ↦ ∫ x : R2,
          ‖φ.normed volume q * ‖f (x - q + t • v) - f (x - q)‖‖) =
          fun q : R2 ↦ φ.normed volume q * ∫ z : R2, ‖f (z + t • v) - f z‖ := by
        funext q
        have hpos : ∀ x : R2, ‖φ.normed volume q * ‖f (x - q + t • v) - f (x - q)‖‖ =
            φ.normed volume q * ‖f (x - q + t • v) - f (x - q)‖ := fun x ↦
          Real.norm_of_nonneg (mul_nonneg (hρ_nn q) (norm_nonneg _))
        simp_rw [hpos]
        rw [integral_const_mul,
          integral_sub_right_eq_self (fun z : R2 ↦ ‖f (z + t • v) - f z‖) q]
      rw [heq]
      exact hρ_int.mul_const _
    calc ∫ x : R2, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (fun y ↦ f (y + t • v))) x -
          (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x‖
        ≤ ∫ x : R2, ∫ q : R2, φ.normed volume q * ‖f (x - q + t • v) - f (x - q)‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            hprod_int.integral_prod_left (ae_of_all _ h1)
      _ = ∫ q : R2, ∫ x : R2, φ.normed volume q * ‖f (x - q + t • v) - f (x - q)‖ :=
          integral_integral_swap hprod_int
      _ = ∫ q : R2, φ.normed volume q * ∫ z : R2, ‖f (z + t • v) - f z‖ := by
          refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
          dsimp only
          rw [integral_const_mul,
            integral_sub_right_eq_self (fun z : R2 ↦ ‖f (z + t • v) - f z‖) q]
      _ = (∫ q : R2, φ.normed volume q) * ∫ z : R2, ‖f (z + t • v) - f z‖ :=
          integral_mul_const _ _
      _ = ∫ z : R2, ‖f (z + t • v) - f z‖ := by rw [hρ_one, one_mul]
  have htri : ∫ x : R2, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y ↦ f (y + t • v))) x - f x‖ ≤
      (∫ x : R2, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ f (y + t • v))) x -
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x‖) +
      (∫ x : R2, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (f : R2 → E)) x - f x‖) := by
    have hA : Integrable (fun x : R2 ↦
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ f (y + t • v))) x -
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x) volume :=
      (hρ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfs_int).sub
        (hρ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_int)
    have hB : Integrable (fun x : R2 ↦
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x - f x) volume :=
      (hρ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_int).sub hf_int
    rw [← integral_add hA.norm hB.norm]
    exact integral_mono (hA.add hB |>.norm |>.congr (ae_of_all _ fun x ↦ by simp))
      (hA.norm.add hB.norm) fun x ↦ by
        simpa [sub_add_sub_cancel] using norm_add_le
          ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun y ↦ f (y + t • v))) x -
            (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x)
          ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : R2 → E)) x - f x)
  exact htri.trans (add_le_add hL1_shift le_rfl)

end Papers.arxiv_2611_07837
