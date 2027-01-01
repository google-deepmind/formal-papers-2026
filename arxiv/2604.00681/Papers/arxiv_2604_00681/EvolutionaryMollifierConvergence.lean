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

public import Papers.arxiv_2604_00681.EvolutionaryMollifiers
import Papers.arxiv_2604_00681.EvolutionaryRegularity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Convergence and Weak Gradient of Temporal Evolutionary Mollifiers

This module establishes the product-measure `L^p` Fubini/dominated-convergence helpers,
`L^p` bounds, `ρ → 0+` convergence, and weak-gradient commutation for the purely temporal
parabolic double mollifications (`cylEtaRho`, `cylVRho`, `cylGradVRho`, `cylDtEtaRho`,
`cylDtVRho`) used in Section 4 of Ferreira--Gomes--Majrashi.

## Main Results

- `eLpNorm_zeroExtIoo`, `eLpNorm_zeroExtIoo_prod`, `integrable_zeroExtIoo_prod`,
  `memLp_zeroExtIoo_prod`, `integrable_mul_of_inv_add_le_one`: product-measure `L^p` helpers.
- `memLp_cylEtaRho`, `memLp_cylVRho`, `memLp_cylGradVRho`, `memLp_cylDtEtaRho`,
  `memLp_cylDtVRho`: cylinder `L^p` bounds and integrability.
- `tendsto_cylEtaRho_eLpNorm`, `tendsto_cylVRho_eLpNorm`, `tendsto_cylGradVRho_eLpNorm`:
  `ρ → 0+` convergence of temporal double mollifications in `L^p(Ω)`.
- `hasCylinderWeakGrad_cylVRho`, `cylWeakGrad_cylVRho_ae_eq`: spatial weak gradient commutes
  with temporal backward double mollification `cylVRho`.
-/

public section

namespace Papers.arxiv_2604_00681

open MeasureTheory Filter PaperLib.Analysis.PDE Topology
open scoped Topology

/-! ### 1. Product-Measure `eLpNorm` Fubini and Dominated Convergence Helpers -/

section ProductELpNorm

lemma ae_ae_swap_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α × β → Prop} (h : ∀ᵐ z ∂(μ.prod ν), p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) :=
  Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable
    (by simpa [Measure.prod_swap] using h))

lemma ae_prod_of_ae_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ z ∂(μ.prod ν), p z.1 := by
  have h0 : μ {x | ¬ p x} = 0 := ae_iff.mp h
  rw [ae_iff]
  have hsub : {z : α × β | ¬ p z.1} = {x | ¬ p x} ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp
  rw [hsub, Measure.prod_prod, h0, zero_mul]

lemma ae_prod_of_ae_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : β → Prop}
    (h : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ z ∂(μ.prod ν), p z.2 := by
  have h0 : ν {y | ¬ p y} = 0 := ae_iff.mp h
  rw [ae_iff]
  have hsub : {z : α × β | ¬ p z.2} = Set.univ ×ˢ {y | ¬ p y} := by
    ext ⟨x, y⟩; simp
  rw [hsub, Measure.prod_prod, h0, mul_zero]

lemma cylinderMeasure_eq_prod_Ioo (d : ℕ) (T : ℝ) :
    cylinderMeasure d T =
      ((torusMeasure d).prod volume).restrict (Set.univ ×ˢ Set.Ioo 0 T) := by
  change (torusMeasure d).prod (volume.restrict (Set.Ioo 0 T)) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

private lemma cylinderMeasure_le_prod (d : ℕ) (T : ℝ) :
    cylinderMeasure d T ≤ (torusMeasure d).prod volume := by
  rw [cylinderMeasure_eq_prod_Ioo]
  exact Measure.restrict_le_self

lemma ae_cylinderMeasure_of_ae_prod_volume {d : ℕ} {T : ℝ}
    {p : Euc d × ℝ → Prop} (h : ∀ᵐ z ∂((torusMeasure d).prod volume), p z) :
    ∀ᵐ z ∂(cylinderMeasure d T), p z := by
  rw [cylinderMeasure_eq_prod_Ioo]
  exact ae_restrict_of_ae h

private lemma zeroExtIoo_eq_univProd_indicator {d : ℕ} {T : ℝ} {F : Type*} [Zero F]
    (f : Euc d × ℝ → F) :
    (fun p : Euc d × ℝ ↦ zeroExtIoo T (fun s ↦ f (p.1, s)) p.2) =
      (Set.univ ×ˢ Set.Ioo 0 T).indicator f := by
  funext ⟨x, t⟩
  rw [zeroExtIoo_eq_ind]
  by_cases ht : t ∈ Set.Ioo 0 T <;> simp [ht]

theorem eLpNorm_zeroExtIoo {T : ℝ} {F : Type*} [NormedAddCommGroup F]
    (p : ENNReal) (f : ℝ → F) :
    eLpNorm (zeroExtIoo T f) p volume = eLpNorm f p (volume.restrict (Set.Ioo 0 T)) := by
  rw [zeroExtIoo_eq_ind]
  exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet

theorem eLpNorm_zeroExtIoo_prod {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] (p : ENNReal) (f : Euc d × ℝ → F) :
    eLpNorm (fun q : Euc d × ℝ ↦ zeroExtIoo T (fun s ↦ f (q.1, s)) q.2) p
        ((torusMeasure d).prod volume) =
      eLpNorm f p (cylinderMeasure d T) := by
  rw [zeroExtIoo_eq_univProd_indicator, cylinderMeasure_eq_prod_Ioo]
  exact eLpNorm_indicator_eq_eLpNorm_restrict
    (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet

theorem integrable_zeroExtIoo_prod {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] {f : Euc d × ℝ → F}
    (hf : Integrable f (cylinderMeasure d T)) :
    Integrable (fun q : Euc d × ℝ ↦ zeroExtIoo T (fun s ↦ f (q.1, s)) q.2)
      ((torusMeasure d).prod volume) := by
  rw [zeroExtIoo_eq_univProd_indicator,
    integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioo)]
  rwa [IntegrableOn, ← cylinderMeasure_eq_prod_Ioo]

theorem memLp_zeroExtIoo_prod {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] {p : ENNReal} {f : Euc d × ℝ → F}
    (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun q : Euc d × ℝ ↦ zeroExtIoo T (fun s ↦ f (q.1, s)) q.2) p
      ((torusMeasure d).prod volume) := by
  change eLpNorm (fun q : Euc d × ℝ ↦ zeroExtIoo T (fun s ↦ f (q.1, s)) q.2) p
      ((torusMeasure d).prod volume) < ⊤
  rw [eLpNorm_zeroExtIoo_prod]
  exact hf.eLpNorm_lt_top

private lemma eLpNorm_rpow_eq_lintegral_right {α β F : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {f : α × β → F} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    (eLpNorm f p (μ.prod ν)) ^ p.toReal =
      ∫⁻ x, (eLpNorm (fun y ↦ f (x, y)) p ν) ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let g := hf.mk f
  have hfg : f =ᵐ[μ.prod ν] g := hf.ae_eq_mk
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have h1 : (eLpNorm f p (μ.prod ν)) ^ p.toReal = ∫⁻ z, ‖g z‖ₑ ^ p.toReal ∂(μ.prod ν) := by
    rw [eLpNorm_congr_ae hfg, eLpNorm_eq_eLpNorm' hp0 hp_top hg_sm.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
  have hmeas : Measurable (fun z : α × β ↦ ‖g z‖ₑ ^ p.toReal) :=
    hg_sm.eNorm.pow_const p.toReal
  rw [h1, lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hfg] with x hx
  have hgx : StronglyMeasurable (fun y ↦ g (x, y)) :=
    hg_sm.comp_measurable measurable_prodMk_left
  rw [eLpNorm_congr_ae hx, eLpNorm_eq_eLpNorm' hp0 hp_top hgx.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']

lemma eLpNorm_rpow_eq_lintegral_left {α β F : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {f : α × β → F} (hf : AEStronglyMeasurable f (μ.prod ν)) :
    (eLpNorm f p (μ.prod ν)) ^ p.toReal =
      ∫⁻ y, (eLpNorm (fun x ↦ f (x, y)) p μ) ^ p.toReal ∂ν := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let g := hf.mk f
  have hfg : f =ᵐ[μ.prod ν] g := hf.ae_eq_mk
  have hg_sm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have h1 : (eLpNorm f p (μ.prod ν)) ^ p.toReal = ∫⁻ z, ‖g z‖ₑ ^ p.toReal ∂(μ.prod ν) := by
    rw [eLpNorm_congr_ae hfg, eLpNorm_eq_eLpNorm' hp0 hp_top hg_sm.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
  have hmeas : Measurable (fun z : α × β ↦ ‖g z‖ₑ ^ p.toReal) :=
    hg_sm.eNorm.pow_const p.toReal
  rw [h1, lintegral_prod_symm _ hmeas.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ae_swap_of_ae_prod hfg] with y hy
  have hgy : StronglyMeasurable (fun x ↦ g (x, y)) :=
    hg_sm.comp_measurable measurable_prodMk_right
  rw [eLpNorm_congr_ae hy, eLpNorm_eq_eLpNorm' hp0 hp_top hgy.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']

private lemma ae_slice_memLp_right {α β F : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {f : α × β → F} (hf_asm : AEStronglyMeasurable f (μ.prod ν)) (hf : MemLp f p (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y ↦ f (x, y)) p ν ∧ AEStronglyMeasurable (fun y ↦ f (x, y)) ν := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let g := hf_asm.mk f
  have hfg : f =ᵐ[μ.prod ν] g := hf_asm.ae_eq_mk
  have hg_sm : StronglyMeasurable g := hf_asm.stronglyMeasurable_mk
  let F : α → ENNReal := fun x ↦ ∫⁻ y, ‖g (x, y)‖ₑ ^ p.toReal ∂ν
  have hF_meas : Measurable F :=
    Measurable.lintegral_prod_right (hg_sm.eNorm.pow_const p.toReal)
  have hF_int : ∫⁻ x, F x ∂μ ≠ ⊤ := by
    have hlt := ENNReal.rpow_lt_top_of_nonneg hp_pos.le hf.eLpNorm_lt_top.ne
    have heq : (eLpNorm f p (μ.prod ν)) ^ p.toReal = ∫⁻ x, F x ∂μ := by
      rw [eLpNorm_rpow_eq_lintegral_right hp0 hp_top hf_asm]
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.ae_ae_of_ae_prod hfg] with x hx
      have hgx : StronglyMeasurable (fun y ↦ g (x, y)) :=
        hg_sm.comp_measurable measurable_prodMk_left
      rw [eLpNorm_congr_ae hx, eLpNorm_eq_eLpNorm' hp0 hp_top hgx.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
    rw [← heq]
    exact hlt.ne
  filter_upwards [Measure.ae_ae_of_ae_prod hfg, ae_lt_top hF_meas hF_int] with x hx hFx
  have hgx : StronglyMeasurable (fun y ↦ g (x, y)) :=
    hg_sm.comp_measurable measurable_prodMk_left
  have hx_asm : AEStronglyMeasurable (fun y ↦ f (x, y)) ν :=
    hgx.aestronglyMeasurable.congr (hx.mono fun _ h ↦ h.symm)
  have hnorm_pow : (eLpNorm (fun y ↦ f (x, y)) p ν) ^ p.toReal < ⊤ := by
    rw [eLpNorm_congr_ae hx, eLpNorm_eq_eLpNorm' hp0 hp_top hgx.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
    exact hFx
  refine ⟨?_, hx_asm⟩
  change eLpNorm (fun y ↦ f (x, y)) p ν < ⊤
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hnorm_pow
  exact lt_irrefl ⊤ hnorm_pow

lemma ae_slice_memLp_left {α β F : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {f : α × β → F} (hf_asm : AEStronglyMeasurable f (μ.prod ν)) (hf : MemLp f p (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x ↦ f (x, y)) p μ ∧ AEStronglyMeasurable (fun x ↦ f (x, y)) μ := by
  have hswap : Measure.map Prod.swap (ν.prod μ) = μ.prod ν := Measure.prod_swap
  have hf_sw_asm : AEStronglyMeasurable (fun q : β × α ↦ f q.swap) (ν.prod μ) :=
    (hswap.symm ▸ hf_asm).comp_measurable measurable_swap
  have hf_sw : MemLp (fun q : β × α ↦ f q.swap) p (ν.prod μ) :=
    hf.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  exact ae_slice_memLp_right hp0 hp_top hf_sw_asm hf_sw

private lemma eLpNorm_le_of_ae_slice_right {α β F G : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {C : ENNReal} {f : α × β → F} {g : α × β → G}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hbd : ∀ᵐ x ∂μ, eLpNorm (fun y ↦ f (x, y)) p ν ≤ C * eLpNorm (fun y ↦ g (x, y)) p ν) :
    eLpNorm f p (μ.prod ν) ≤ C * eLpNorm g p (μ.prod ν) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let gg := hg.mk g
  have hgg : g =ᵐ[μ.prod ν] gg := hg.ae_eq_mk
  have hgg_sm : StronglyMeasurable gg := hg.stronglyMeasurable_mk
  have hmeas_g : AEMeasurable (fun x ↦ (eLpNorm (fun y ↦ g (x, y)) p ν) ^ p.toReal) μ := by
    have hm : Measurable (fun x ↦ ∫⁻ y, ‖gg (x, y)‖ₑ ^ p.toReal ∂ν) :=
      Measurable.lintegral_prod_right (hgg_sm.eNorm.pow_const p.toReal)
    refine hm.aemeasurable.congr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hgg] with x hx
    have hgx : StronglyMeasurable (fun y ↦ gg (x, y)) :=
      hgg_sm.comp_measurable measurable_prodMk_left
    rw [eLpNorm_congr_ae hx,
      eLpNorm_eq_eLpNorm' hp0 hp_top hgx.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
  have hpow : (eLpNorm f p (μ.prod ν)) ^ p.toReal ≤ (C * eLpNorm g p (μ.prod ν)) ^ p.toReal := by
    rw [eLpNorm_rpow_eq_lintegral_right hp0 hp_top hf,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      eLpNorm_rpow_eq_lintegral_right hp0 hp_top hg, ← lintegral_const_mul'' _ hmeas_g]
    refine lintegral_mono_ae ?_
    filter_upwards [hbd] with x hx
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    exact ENNReal.rpow_le_rpow hx hp_pos.le
  calc eLpNorm f p (μ.prod ν)
      = ((eLpNorm f p (μ.prod ν)) ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ ((C * eLpNorm g p (μ.prod ν)) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hpow (by positivity)
    _ = C * eLpNorm g p (μ.prod ν) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

lemma eLpNorm_le_of_ae_slice_left {α β F G : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    {C : ENNReal} {f : α × β → F} {g : α × β → G}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hbd : ∀ᵐ y ∂ν, eLpNorm (fun x ↦ f (x, y)) p μ ≤ C * eLpNorm (fun x ↦ g (x, y)) p μ) :
    eLpNorm f p (μ.prod ν) ≤ C * eLpNorm g p (μ.prod ν) := by
  have hswap : Measure.map Prod.swap (ν.prod μ) = μ.prod ν := Measure.prod_swap
  have hf' : AEStronglyMeasurable f (Measure.map Prod.swap (ν.prod μ)) := hswap.symm ▸ hf
  have hg' : AEStronglyMeasurable g (Measure.map Prod.swap (ν.prod μ)) := hswap.symm ▸ hg
  have h1 : eLpNorm (f ∘ Prod.swap) p (ν.prod μ) ≤ C * eLpNorm (g ∘ Prod.swap) p (ν.prod μ) :=
    eLpNorm_le_of_ae_slice_right hp0 hp_top (hf'.comp_measurable measurable_swap)
      (hg'.comp_measurable measurable_swap) hbd
  have hmapf : eLpNorm f p (μ.prod ν) = eLpNorm (f ∘ Prod.swap) p (ν.prod μ) := by
    rw [← hswap, eLpNorm_map_measure hf' measurable_swap.aemeasurable]
  have hmapg : eLpNorm g p (μ.prod ν) = eLpNorm (g ∘ Prod.swap) p (ν.prod μ) := by
    rw [← hswap, eLpNorm_map_measure hg' measurable_swap.aemeasurable]
  simpa only [← hmapf, ← hmapg] using h1

private lemma exists_small_eLpNorm_of_ae_slice_right {α β F : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (D : ∀ r : ℝ, 0 < r → α × β → F)
    (hD_meas : ∀ r (hr : 0 < r), AEStronglyMeasurable (D r hr) (μ.prod ν))
    (bound : α → ENNReal) (hbound_int : ∫⁻ x, bound x ∂μ ≠ ⊤)
    (hD_bd : ∀ r (hr : 0 < r), ∀ᵐ x ∂μ,
      (eLpNorm (fun y ↦ D r hr (x, y)) p ν) ^ p.toReal ≤ bound x)
    (hD_lim : ∀ᵐ x ∂μ, ∀ η : ENNReal, 0 < η →
      ∃ r₀ > 0, ∀ r (hr : 0 < r), r < r₀ → eLpNorm (fun y ↦ D r hr (x, y)) p ν ≤ η) :
    ∀ ε : ENNReal, 0 < ε →
      ∃ r₀ > 0, ∀ r (hr : 0 < r), r < r₀ → eLpNorm (D r hr) p (μ.prod ν) ≤ ε := by
  intro ε hε
  by_cases hε_top : ε = ⊤
  · exact ⟨1, one_pos, fun _ _ _ ↦ hε_top ▸ le_top⟩
  by_contra hcon
  push Not at hcon
  have hseq : ∀ n : ℕ, ∃ r : ℝ, ∃ hr : 0 < r, r < 1 / ((n : ℝ) + 1) ∧
      ε < eLpNorm (D r hr) p (μ.prod ν) := fun n ↦ hcon (1 / ((n : ℝ) + 1)) (by positivity)
  choose rs hrs hrs_lt hrs_big using hseq
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let Gs : ℕ → α × β → F := fun n ↦ (hD_meas (rs n) (hrs n)).mk (D (rs n) (hrs n))
  have hGs_eq : ∀ n, D (rs n) (hrs n) =ᵐ[μ.prod ν] Gs n := fun n ↦
    (hD_meas (rs n) (hrs n)).ae_eq_mk
  have hGs_sm : ∀ n, StronglyMeasurable (Gs n) := fun n ↦
    (hD_meas (rs n) (hrs n)).stronglyMeasurable_mk
  let Fseq : ℕ → α → ENNReal := fun n x ↦ ∫⁻ y, ‖Gs n (x, y)‖ₑ ^ p.toReal ∂ν
  have hF_meas : ∀ n, Measurable (Fseq n) := fun n ↦
    Measurable.lintegral_prod_right ((hGs_sm n).eNorm.pow_const p.toReal)
  have hF_eq : ∀ n, ∀ᵐ x ∂μ,
      Fseq n x = (eLpNorm (fun y ↦ D (rs n) (hrs n) (x, y)) p ν) ^ p.toReal := fun n ↦ by
    filter_upwards [Measure.ae_ae_of_ae_prod (hGs_eq n)] with x hx
    have hgx : StronglyMeasurable (fun y ↦ Gs n (x, y)) :=
      (hGs_sm n).comp_measurable measurable_prodMk_left
    rw [eLpNorm_congr_ae hx, eLpNorm_eq_eLpNorm' hp0 hp_top hgx.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
  have hF_bd : ∀ n, Fseq n ≤ᵐ[μ] bound := fun n ↦ by
    filter_upwards [hF_eq n, hD_bd (rs n) (hrs n)] with x hx hbd
    exact hx ▸ hbd
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ Fseq n x) atTop (nhds 0) := by
    have hae : ∀ᵐ x ∂μ, (∀ n, Fseq n x =
        (eLpNorm (fun y ↦ D (rs n) (hrs n) (x, y)) p ν) ^ p.toReal) ∧
        (∀ η : ENNReal, 0 < η → ∃ r₀ > 0, ∀ r (hr : 0 < r), r < r₀ →
          eLpNorm (fun y ↦ D r hr (x, y)) p ν ≤ η) :=
      (ae_all_iff.mpr hF_eq).and hD_lim
    filter_upwards [hae] with x ⟨hx_eq, hx_lim⟩
    have hnorm : Tendsto (fun n ↦ eLpNorm (fun y ↦ D (rs n) (hrs n) (x, y)) p ν)
        atTop (nhds 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      obtain ⟨r₀, hr₀, hle⟩ := hx_lim η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr₀
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ hle (rs n) (hrs n) ?_⟩
      have hn' : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hn'
      exact (hrs_lt n).trans (hdiv.trans_lt hN)
    have hrpow : Tendsto (fun n ↦ (eLpNorm (fun y ↦ D (rs n) (hrs n) (x, y)) p ν) ^ p.toReal)
        atTop (nhds ((0 : ENNReal) ^ p.toReal)) :=
      (ENNReal.continuous_rpow_const.tendsto 0).comp hnorm
    rw [ENNReal.zero_rpow_of_pos hp_pos] at hrpow
    exact hrpow.congr fun n ↦ (hx_eq n).symm
  have htend := tendsto_lintegral_of_dominated_convergence bound hF_meas hF_bd hbound_int hF_lim
  simp only [lintegral_zero] at htend
  have hε_pos : (0 : ENNReal) < ε ^ p.toReal := ENNReal.rpow_pos hε hε_top
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp htend (ε ^ p.toReal) hε_pos)
  have hle : ∫⁻ x, Fseq N x ∂μ ≤ ε ^ p.toReal := hN N le_rfl
  have hint_eq : ∫⁻ x, Fseq N x ∂μ = (eLpNorm (D (rs N) (hrs N)) p (μ.prod ν)) ^ p.toReal := by
    rw [eLpNorm_rpow_eq_lintegral_right hp0 hp_top (hD_meas (rs N) (hrs N))]
    exact lintegral_congr_ae (hF_eq N)
  rw [hint_eq] at hle
  have hlt : ε ^ p.toReal < (eLpNorm (D (rs N) (hrs N)) p (μ.prod ν)) ^ p.toReal :=
    ENNReal.rpow_lt_rpow (hrs_big N) hp_pos
  exact hlt.not_ge hle

lemma exists_small_eLpNorm_of_ae_slice_left {α β F : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (D : ∀ r : ℝ, 0 < r → α × β → F)
    (hD_meas : ∀ r (hr : 0 < r), AEStronglyMeasurable (D r hr) (μ.prod ν))
    (bound : β → ENNReal) (hbound_int : ∫⁻ y, bound y ∂ν ≠ ⊤)
    (hD_bd : ∀ r (hr : 0 < r), ∀ᵐ y ∂ν,
      (eLpNorm (fun x ↦ D r hr (x, y)) p μ) ^ p.toReal ≤ bound y)
    (hD_lim : ∀ᵐ y ∂ν, ∀ η : ENNReal, 0 < η →
      ∃ r₀ > 0, ∀ r (hr : 0 < r), r < r₀ → eLpNorm (fun x ↦ D r hr (x, y)) p μ ≤ η) :
    ∀ ε : ENNReal, 0 < ε →
      ∃ r₀ > 0, ∀ r (hr : 0 < r), r < r₀ → eLpNorm (D r hr) p (μ.prod ν) ≤ ε := by
  have hswap : Measure.map Prod.swap (ν.prod μ) = μ.prod ν := Measure.prod_swap
  have hres := exists_small_eLpNorm_of_ae_slice_right (μ := ν) (ν := μ) hp0 hp_top
    (fun r hr p ↦ D r hr p.swap)
    (fun r hr ↦ (hswap.symm ▸ hD_meas r hr).comp_measurable measurable_swap)
    bound hbound_int hD_bd hD_lim
  intro ε hε
  obtain ⟨r₀, hr₀, hle⟩ := hres ε hε
  refine ⟨r₀, hr₀, fun r hr hlt ↦ ?_⟩
  have hD' : AEStronglyMeasurable (D r hr) (Measure.map Prod.swap (ν.prod μ)) :=
    hswap.symm ▸ hD_meas r hr
  have hmap : eLpNorm (D r hr) p (μ.prod ν) = eLpNorm (fun q ↦ D r hr q.swap) p (ν.prod μ) := by
    rw [← hswap, eLpNorm_map_measure hD' measurable_swap.aemeasurable]
    rfl
  rw [hmap]
  exact hle r hr hlt

lemma integrable_mul_of_inv_add_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    {r γ : ENNReal} (hr : 1 ≤ r) (hr_top : r ≠ ⊤) (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤)
    (hinv : r.toReal⁻¹ + γ.toReal⁻¹ ≤ 1)
    {f g : α → ℝ} (hf : MemLp f r μ) (hg : MemLp g γ μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hr)) hr_top
  have hγ0 : 0 < γ.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hγ)) hγ_top
  have hr_inv_pos : 0 < r.toReal⁻¹ := inv_pos.mpr hr0
  have hγ_lt1 : γ.toReal⁻¹ < 1 := by linarith
  have hγ_gt1 : 1 < γ.toReal := (inv_lt_one_iff₀.mp hγ_lt1).resolve_left (not_le.mpr hγ0)
  let q : ℝ := γ.toReal / (γ.toReal - 1)
  have hq0 : 0 < q := div_pos hγ0 (sub_pos.mpr hγ_gt1)
  have hsum : q⁻¹ + γ.toReal⁻¹ = 1 := by
    dsimp [q]; field_simp [hγ0.ne', (sub_pos.mpr hγ_gt1).ne']; ring
  have hq_inv : q⁻¹ = 1 - γ.toReal⁻¹ := by linarith
  have hle_inv : r.toReal⁻¹ ≤ q⁻¹ := by linarith
  have hq_le_r : q ≤ r.toReal := (inv_le_inv₀ hr0 hq0).mp hle_inv
  have hq_le_enn : ENNReal.ofReal q ≤ r :=
    (ENNReal.ofReal_le_iff_le_toReal hr_top).mpr hq_le_r
  have hf_q : MemLp f (ENNReal.ofReal q) μ := hf.mono_exponent hq_le_enn
  have hq_inv_lt1 : q⁻¹ < 1 := by linarith [inv_pos.mpr hγ0]
  have hq_gt1 : 1 < q := (inv_lt_one_iff₀.mp hq_inv_lt1).resolve_left (not_le.mpr hq0)
  have hconj : Real.HolderConjugate q γ.toReal := Real.holderConjugate_iff.mpr ⟨hq_gt1, hsum⟩
  have : (ENNReal.ofReal q).HolderConjugate γ :=
    ENNReal.ofReal_toReal hγ_top ▸ hconj.ennrealOfReal
  exact hf_q.integrable_mul hg

end ProductELpNorm

/-! ### 2. Cylinder Measurability, `MemLp`, and `ρ → 0+` Time-Mollification Convergence -/

section TemporalCylinderMollifiers

private lemma timeConv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℝ → ℝ} (hK_supp : HasCompactSupport K) (hK_cont : Continuous K)
    {f g : ℝ → F} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    convolution K (f - g) (ContinuousLinearMap.lsmul ℝ ℝ) volume =
      convolution K f (ContinuousLinearMap.lsmul ℝ ℝ) volume -
        convolution K g (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  have hKf := hK_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hK_cont hf
  have hKg := hK_supp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hK_cont hg.neg
  have hsub_eq : f - g = f + -g := sub_eq_add_neg f g
  have hneg_eq : (-g) = (-1 : ℝ) • g := by ext s; simp
  rw [hsub_eq, hKf.distrib_add hKg, sub_eq_add_neg, hneg_eq, convolution_smul]
  ext t; simp

lemma fwdTimeMoll_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) {f g : ℝ → F}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    fwdTimeMoll ρ (f - g) = fwdTimeMoll ρ f - fwdTimeMoll ρ g := by
  rw [fwdTimeMoll_eq_convolution, fwdTimeMoll_eq_convolution, fwdTimeMoll_eq_convolution]
  exact timeConv_sub (hasCompactSupport_fwdTimeKernel hρ)
    (contDiff_fwdTimeKernel ρ).continuous hf hg

lemma bwdTimeMoll_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} (hρ : 0 < ρ) {f g : ℝ → F}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    bwdTimeMoll ρ (f - g) = bwdTimeMoll ρ f - bwdTimeMoll ρ g := by
  rw [bwdTimeMoll_eq_convolution, bwdTimeMoll_eq_convolution, bwdTimeMoll_eq_convolution]
  exact timeConv_sub (hasCompactSupport_bwdTimeKernel hρ)
    (contDiff_bwdTimeKernel ρ).continuous hf hg

private lemma aestronglyMeasurable_timeConv_prod {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℝ → ℝ} (hK_cont : Continuous K)
    {h : Euc d × ℝ → F} (hh : Integrable h ((torusMeasure d).prod volume)) :
    AEStronglyMeasurable
        (fun p : Euc d × ℝ ↦
          convolution K (fun s ↦ h (p.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume p.2)
        ((torusMeasure d).prod volume) ∧
      AEStronglyMeasurable
        (fun p : Euc d × ℝ ↦
          convolution K (fun s ↦ h (p.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume p.2)
        (cylinderMeasure d T) := by
  let G := hh.aestronglyMeasurable.mk h
  have hG_eq : h =ᵐ[(torusMeasure d).prod volume] G := hh.aestronglyMeasurable.ae_eq_mk
  have hG_sm : StronglyMeasurable G := hh.aestronglyMeasurable.stronglyMeasurable_mk
  let convG : Euc d × ℝ → F := fun p ↦ ∫ u : ℝ, K u • G (p.1, p.2 - u)
  have hmap : Measurable (fun z : (Euc d × ℝ) × ℝ ↦ (z.1.1, z.1.2 - z.2)) :=
    measurable_fst.fst.prodMk (continuous_fst.snd.sub continuous_snd).measurable
  have hintegrand_sm : StronglyMeasurable
      (fun z : (Euc d × ℝ) × ℝ ↦ K z.2 • G (z.1.1, z.1.2 - z.2)) :=
    (hK_cont.comp continuous_snd).stronglyMeasurable.smul (hG_sm.comp_measurable hmap)
  have hconvG_sm : StronglyMeasurable convG := hintegrand_sm.integral_prod_right'
  have hae_x : ∀ᵐ x ∂(torusMeasure d),
      ∀ t : ℝ, convolution K (fun s ↦ h (x, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume t =
        convG (x, t) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hG_eq] with x hx t
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, convG]
    refine integral_congr_ae ?_
    have hshift : ∀ᵐ u ∂volume, h (x, t - u) = G (x, t - u) :=
      (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hx
    filter_upwards [hshift] with u hu
    rw [hu]
  have hae1 : (fun p : Euc d × ℝ ↦
      convolution K (fun s ↦ h (p.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume p.2) =ᵐ[
        (torusMeasure d).prod volume] convG := by
    filter_upwards [ae_prod_of_ae_fst hae_x] with ⟨x, t⟩ hx
    exact hx t
  have hae2 : (fun p : Euc d × ℝ ↦
      convolution K (fun s ↦ h (p.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume p.2) =ᵐ[
        cylinderMeasure d T] convG :=
    ae_cylinderMeasure_of_ae_prod_volume hae1
  exact ⟨hconvG_sm.aestronglyMeasurable.congr hae1.symm,
    hconvG_sm.aestronglyMeasurable.congr hae2.symm⟩

private lemma aesm_and_eLpNorm_timeConv_prod {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℝ → ℝ} (hK_cont : Continuous K)
    {p : ENNReal} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) {C : ENNReal}
    (hK_lp : ∀ {g : ℝ → F}, MemLp g p volume → AEStronglyMeasurable g volume →
      eLpNorm (convolution K g (ContinuousLinearMap.lsmul ℝ ℝ) volume) p volume ≤
        C * eLpNorm g p volume)
    {h : Euc d × ℝ → F} (hh_int : Integrable h ((torusMeasure d).prod volume))
    (hh_asm : AEStronglyMeasurable h ((torusMeasure d).prod volume))
    (hh_lp : MemLp h p ((torusMeasure d).prod volume)) :
    AEStronglyMeasurable
        (fun q : Euc d × ℝ ↦
          convolution K (fun s ↦ h (q.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2)
        ((torusMeasure d).prod volume) ∧
      AEStronglyMeasurable
        (fun q : Euc d × ℝ ↦
          convolution K (fun s ↦ h (q.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2)
        (cylinderMeasure d T) ∧
      eLpNorm
          (fun q : Euc d × ℝ ↦
            convolution K (fun s ↦ h (q.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2)
          p ((torusMeasure d).prod volume) ≤
        C * eLpNorm h p ((torusMeasure d).prod volume) := by
  obtain ⟨hsm1, hsm2⟩ := aestronglyMeasurable_timeConv_prod (T := T) hK_cont hh_int
  refine ⟨hsm1, hsm2, ?_⟩
  refine eLpNorm_le_of_ae_slice_right hp0 hp_top hsm1 hh_asm ?_
  filter_upwards [ae_slice_memLp_right hp0 hp_top hh_asm hh_lp] with x ⟨hx_lp, hx_asm⟩
  exact hK_lp hx_lp hx_asm

lemma double_timeConv_props {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℝ → ℝ} (hK_cont : Continuous K)
    (hK_one : ∀ {g : ℝ → F}, AEStronglyMeasurable g volume →
      eLpNorm (convolution K g (ContinuousLinearMap.lsmul ℝ ℝ) volume) 1 volume ≤
        eLpNorm g 1 volume)
    {p : ENNReal} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hK_lp : ∀ {g : ℝ → F}, AEStronglyMeasurable g volume →
      eLpNorm (convolution K g (ContinuousLinearMap.lsmul ℝ ℝ) volume) p volume ≤
        eLpNorm g p volume)
    {f : Euc d × ℝ → F} (_hf_asm : AEStronglyMeasurable f (cylinderMeasure d T))
    (hf : MemLp f p (cylinderMeasure d T)) :
    let H₀ : Euc d × ℝ → F := fun q ↦ zeroExtIoo T (fun t ↦ f (q.1, t)) q.2
    let H₁ : Euc d × ℝ → F := fun q ↦
      convolution K (fun s ↦ H₀ (q.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2
    let H₂ : Euc d × ℝ → F := fun q ↦
      convolution K (fun s ↦ H₁ (q.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2
    Integrable H₁ ((torusMeasure d).prod volume) ∧
      AEStronglyMeasurable H₁ ((torusMeasure d).prod volume) ∧
      MemLp H₁ p ((torusMeasure d).prod volume) ∧
      AEStronglyMeasurable H₂ ((torusMeasure d).prod volume) ∧
      AEStronglyMeasurable H₂ (cylinderMeasure d T) ∧
      eLpNorm H₂ p (cylinderMeasure d T) ≤ eLpNorm f p (cylinderMeasure d T) ∧
      MemLp H₂ p (cylinderMeasure d T) := by
  intro H₀ H₁ H₂
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hf_int : Integrable f (cylinderMeasure d T) := hf.integrable hp
  have hH₀_int : Integrable H₀ ((torusMeasure d).prod volume) := integrable_zeroExtIoo_prod hf_int
  have hH₀_asm : AEStronglyMeasurable H₀ ((torusMeasure d).prod volume) :=
    hH₀_int.aestronglyMeasurable
  have hH₀_lp : MemLp H₀ p ((torusMeasure d).prod volume) := memLp_zeroExtIoo_prod hf
  have h1_int := aesm_and_eLpNorm_timeConv_prod (T := T) hK_cont one_ne_zero ENNReal.one_ne_top
    (C := 1) (fun _ hga ↦ by simpa using hK_one hga)
    hH₀_int hH₀_asm (memLp_one_iff_integrable.mpr hH₀_int)
  have hH₁_int : Integrable H₁ ((torusMeasure d).prod volume) :=
    memLp_one_iff_integrable.mp (h1_int.2.2.trans_lt
      (by simpa using (memLp_one_iff_integrable.mpr hH₀_int).eLpNorm_lt_top))
  have h1_lp := aesm_and_eLpNorm_timeConv_prod (T := T) hK_cont hp0 hp_top
    (C := 1) (fun _ hga ↦ by simpa using hK_lp hga) hH₀_int hH₀_asm hH₀_lp
  have hH₁_lp : MemLp H₁ p ((torusMeasure d).prod volume) :=
    h1_lp.2.2.trans_lt (by simpa using hH₀_lp.eLpNorm_lt_top)
  have h2_lp := aesm_and_eLpNorm_timeConv_prod (T := T) hK_cont hp0 hp_top
    (C := 1) (fun _ hga ↦ by simpa using hK_lp hga) hH₁_int h1_lp.1 hH₁_lp
  have hle : eLpNorm H₂ p (cylinderMeasure d T) ≤ eLpNorm f p (cylinderMeasure d T) := by
    calc eLpNorm H₂ p (cylinderMeasure d T)
        ≤ eLpNorm H₂ p ((torusMeasure d).prod volume) :=
          eLpNorm_mono_measure _ (cylinderMeasure_le_prod d T)
      _ ≤ 1 * eLpNorm H₁ p ((torusMeasure d).prod volume) := h2_lp.2.2
      _ = eLpNorm H₁ p ((torusMeasure d).prod volume) := one_mul _
      _ ≤ 1 * eLpNorm H₀ p ((torusMeasure d).prod volume) := h1_lp.2.2
      _ = eLpNorm f p (cylinderMeasure d T) := by rw [one_mul, eLpNorm_zeroExtIoo_prod]
  exact ⟨hH₁_int, h1_lp.1, hH₁_lp, h2_lp.1, h2_lp.2.1, hle, hle.trans_lt hf.eLpNorm_lt_top⟩

lemma integrable_single_fwdTimeMoll_prod {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    Integrable (fun q : Euc d × ℝ ↦ fwdTimeMoll ρ (zeroExtIoo T fun s ↦ f (q.1, s)) q.2)
      ((torusMeasure d).prod volume) := by
  simp_rw [fwdTimeMoll_eq_convolution]
  exact (double_timeConv_props (T := T) (K := fwdTimeKernel ρ) (contDiff_fwdTimeKernel ρ).continuous
    (fun hg ↦ by simpa [fwdTimeMoll_eq_convolution] using eLpNorm_fwdTimeMoll_le le_rfl hρ hg)
    le_rfl ENNReal.one_ne_top
    (fun hg ↦ by simpa [fwdTimeMoll_eq_convolution] using eLpNorm_fwdTimeMoll_le le_rfl hρ hg)
    hf.aestronglyMeasurable (memLp_one_iff_integrable.mpr hf)).1

lemma integrable_single_bwdTimeMoll_prod {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    Integrable (fun q : Euc d × ℝ ↦ bwdTimeMoll ρ (zeroExtIoo T fun s ↦ f (q.1, s)) q.2)
      ((torusMeasure d).prod volume) := by
  simp_rw [bwdTimeMoll_eq_convolution]
  exact (double_timeConv_props (T := T) (K := bwdTimeKernel ρ) (contDiff_bwdTimeKernel ρ).continuous
    (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le le_rfl hρ hg)
    le_rfl ENNReal.one_ne_top
    (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le le_rfl hρ hg)
    hf.aestronglyMeasurable (memLp_one_iff_integrable.mpr hf)).1

theorem memLp_cylEtaRho {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ) {p : ENNReal} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {z : Euc d × ℝ → ℝ}
    (hz_asm : AEStronglyMeasurable z (cylinderMeasure d T)) (hz : MemLp z p (cylinderMeasure d T)) :
    MemLp (cylEtaRho T ρ z) p (cylinderMeasure d T) ∧
      AEStronglyMeasurable (cylEtaRho T ρ z) (cylinderMeasure d T) ∧
      eLpNorm (cylEtaRho T ρ z) p (cylinderMeasure d T) ≤ eLpNorm z p (cylinderMeasure d T) := by
  have hres := double_timeConv_props (T := T) (K := fwdTimeKernel ρ)
    (contDiff_fwdTimeKernel ρ).continuous
    (fun hg ↦ by simpa [fwdTimeMoll_eq_convolution] using eLpNorm_fwdTimeMoll_le le_rfl hρ hg)
    hp hp_top
    (fun hg ↦ by simpa [fwdTimeMoll_eq_convolution] using eLpNorm_fwdTimeMoll_le hp hρ hg)
    hz_asm hz
  have heq : cylEtaRho T ρ z = fun q : Euc d × ℝ ↦
      convolution (fwdTimeKernel ρ) (fun s ↦
        convolution (fwdTimeKernel ρ) (fun t ↦ zeroExtIoo T (fun r ↦ z (q.1, r)) t)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume s)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2 := by
    funext q; simp [cylEtaRho, fwdTimeMoll_eq_convolution]
  rw [heq]
  exact ⟨hres.2.2.2.2.2.2, hres.2.2.2.2.1, hres.2.2.2.2.2.1⟩

theorem memLp_cylVRho {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ) {p : ENNReal} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {w : Euc d × ℝ → ℝ}
    (hw_asm : AEStronglyMeasurable w (cylinderMeasure d T)) (hw : MemLp w p (cylinderMeasure d T)) :
    MemLp (cylVRho T ρ w) p (cylinderMeasure d T) ∧
      AEStronglyMeasurable (cylVRho T ρ w) (cylinderMeasure d T) ∧
      eLpNorm (cylVRho T ρ w) p (cylinderMeasure d T) ≤ eLpNorm w p (cylinderMeasure d T) := by
  have hres := double_timeConv_props (T := T) (K := bwdTimeKernel ρ)
    (contDiff_bwdTimeKernel ρ).continuous
    (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le le_rfl hρ hg)
    hp hp_top
    (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le hp hρ hg)
    hw_asm hw
  have heq : cylVRho T ρ w = fun q : Euc d × ℝ ↦
      convolution (bwdTimeKernel ρ) (fun s ↦
        convolution (bwdTimeKernel ρ) (fun t ↦ zeroExtIoo T (fun r ↦ w (q.1, r)) t)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume s)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2 := by
    funext q; simp [cylVRho, bwdTimeMoll_eq_convolution]
  rw [heq]
  exact ⟨hres.2.2.2.2.2.2, hres.2.2.2.2.1, hres.2.2.2.2.2.1⟩

lemma cylWeakGrad_spec {d : ℕ} {T : ℝ} (hT : 0 < T) {γ : ENNReal}
    {w : Euc d × ℝ → ℝ} (hw : MemCylinderSpaceW1p T γ w) :
    HasCylinderWeakGrad T w (cylWeakGrad T w) ∧ MemLp (cylWeakGrad T w) γ (cylinderMeasure d T) :=
  ⟨hw.hasCylinderWeakGrad hT, hw.memLp_grad hT⟩

theorem memLp_cylGradVRho {d : ℕ} {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ)
    {γ : ENNReal} (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤) {w : Euc d × ℝ → ℝ}
    (hw : MemCylinderSpaceW1p T γ w) :
    MemLp (cylGradVRho T ρ w) γ (cylinderMeasure d T) ∧
      AEStronglyMeasurable (cylGradVRho T ρ w) (cylinderMeasure d T) ∧
      eLpNorm (cylGradVRho T ρ w) γ (cylinderMeasure d T) ≤
        eLpNorm (cylWeakGrad T w) γ (cylinderMeasure d T) := by
  have hg_cyl := hw.hasCylinderWeakGrad hT
  have hg_lp := hw.memLp_grad hT
  have hres := double_timeConv_props (T := T) (K := bwdTimeKernel ρ)
    (contDiff_bwdTimeKernel ρ).continuous
    (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le le_rfl hρ hg)
    hγ hγ_top
    (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le hγ hρ hg)
    hg_cyl.2.1.aestronglyMeasurable hg_lp
  have heq : cylGradVRho T ρ w = fun q : Euc d × ℝ ↦
      convolution (bwdTimeKernel ρ) (fun s ↦
        convolution (bwdTimeKernel ρ)
          (fun t ↦ zeroExtIoo T (fun r ↦ cylWeakGrad T w (q.1, r)) t)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume s)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2 := by
    funext q; simp [cylGradVRho, bwdTimeMoll_eq_convolution]
  rw [heq]
  exact ⟨hres.2.2.2.2.2.2, hres.2.2.2.2.1, hres.2.2.2.2.2.1⟩

private lemma double_deriv_timeConv_props {d : ℕ} {T ρ : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : ℝ → ℝ} (hK_cont : Continuous K)
    (hK_one : ∀ {g : ℝ → F}, AEStronglyMeasurable g volume →
      eLpNorm (convolution K g (ContinuousLinearMap.lsmul ℝ ℝ) volume) 1 volume ≤
        eLpNorm g 1 volume)
    (hdK_cont : Continuous (deriv K))
    (h_deriv_eq : ∀ {g : ℝ → F}, LocallyIntegrable g volume →
      deriv (convolution K g (ContinuousLinearMap.lsmul ℝ ℝ) volume) =
        convolution (deriv K) g (ContinuousLinearMap.lsmul ℝ ℝ) volume)
    {p : ENNReal} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hK_lp : ∀ {g : ℝ → F}, AEStronglyMeasurable g volume →
      eLpNorm (convolution K g (ContinuousLinearMap.lsmul ℝ ℝ) volume) p volume ≤
        eLpNorm g p volume)
    (hdK_lp : ∀ {g : ℝ → F}, MemLp g p volume → AEStronglyMeasurable g volume →
      eLpNorm (deriv (convolution K g (ContinuousLinearMap.lsmul ℝ ℝ) volume)) p volume ≤
        ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm g p volume)
    {f : Euc d × ℝ → F} (_hf_asm : AEStronglyMeasurable f (cylinderMeasure d T))
    (hf : MemLp f p (cylinderMeasure d T)) :
    let H₀ : Euc d × ℝ → F := fun q ↦ zeroExtIoo T (fun t ↦ f (q.1, t)) q.2
    let H₁ : Euc d × ℝ → F := fun q ↦
      convolution K (fun s ↦ H₀ (q.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2
    let D₂ : Euc d × ℝ → F := fun q ↦
      deriv (convolution K (fun s ↦ H₁ (q.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume) q.2
    MemLp D₂ p (cylinderMeasure d T) ∧
      AEStronglyMeasurable D₂ (cylinderMeasure d T) ∧
      eLpNorm D₂ p (cylinderMeasure d T) ≤
        ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm f p (cylinderMeasure d T) := by
  intro H₀ H₁ D₂
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hf_int : Integrable f (cylinderMeasure d T) := hf.integrable hp
  have hH₀_int : Integrable H₀ ((torusMeasure d).prod volume) := integrable_zeroExtIoo_prod hf_int
  have hH₀_asm : AEStronglyMeasurable H₀ ((torusMeasure d).prod volume) :=
    hH₀_int.aestronglyMeasurable
  have hH₀_lp : MemLp H₀ p ((torusMeasure d).prod volume) := memLp_zeroExtIoo_prod hf
  have h1_int := aesm_and_eLpNorm_timeConv_prod (T := T) hK_cont one_ne_zero ENNReal.one_ne_top
    (C := 1) (fun _ hga ↦ by simpa using hK_one hga)
    hH₀_int hH₀_asm (memLp_one_iff_integrable.mpr hH₀_int)
  have hH₁_int : Integrable H₁ ((torusMeasure d).prod volume) :=
    memLp_one_iff_integrable.mp (h1_int.2.2.trans_lt
      (by simpa using (memLp_one_iff_integrable.mpr hH₀_int).eLpNorm_lt_top))
  have h1_lp := aesm_and_eLpNorm_timeConv_prod (T := T) hK_cont hp0 hp_top
    (C := 1) (fun _ hga ↦ by simpa using hK_lp hga) hH₀_int hH₀_asm hH₀_lp
  have hH₁_lp : MemLp H₁ p ((torusMeasure d).prod volume) :=
    h1_lp.2.2.trans_lt (by simpa using hH₀_lp.eLpNorm_lt_top)
  let D₂_conv : Euc d × ℝ → F := fun q ↦
    convolution (deriv K) (fun s ↦ H₁ (q.1, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume q.2
  have hd_eq : ∀ᵐ x ∂(torusMeasure d), ∀ t : ℝ, D₂ (x, t) = D₂_conv (x, t) := by
    filter_upwards [hH₁_int.prod_right_ae] with x hx t
    change deriv (convolution K (fun s ↦ H₁ (x, s)) (ContinuousLinearMap.lsmul ℝ ℝ) volume) t = _
    rw [h_deriv_eq hx.locallyIntegrable]
  have hd_prod : D₂ =ᵐ[(torusMeasure d).prod volume] D₂_conv := by
    filter_upwards [ae_prod_of_ae_fst hd_eq] with ⟨x, t⟩ hx
    exact hx t
  have hd_cyl : D₂ =ᵐ[cylinderMeasure d T] D₂_conv := ae_cylinderMeasure_of_ae_prod_volume hd_prod
  have hc_lp := aesm_and_eLpNorm_timeConv_prod (T := T) hdK_cont hp0 hp_top
    (C := ENNReal.ofReal (timeDerivConst / ρ))
    (fun hg hga ↦ by rw [← h_deriv_eq (hg.locallyIntegrable hp)]; exact hdK_lp hg hga)
    hH₁_int h1_lp.1 hH₁_lp
  have hD₂_sm : AEStronglyMeasurable D₂ (cylinderMeasure d T) := hc_lp.2.1.congr hd_cyl.symm
  have hle : eLpNorm D₂ p (cylinderMeasure d T) ≤
      ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm f p (cylinderMeasure d T) := by
    calc eLpNorm D₂ p (cylinderMeasure d T)
        = eLpNorm D₂_conv p (cylinderMeasure d T) := eLpNorm_congr_ae hd_cyl
      _ ≤ eLpNorm D₂_conv p ((torusMeasure d).prod volume) :=
          eLpNorm_mono_measure _ (cylinderMeasure_le_prod d T)
      _ ≤ ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm H₁ p ((torusMeasure d).prod volume) :=
          hc_lp.2.2
      _ ≤ ENNReal.ofReal (timeDerivConst / ρ) *
            (1 * eLpNorm H₀ p ((torusMeasure d).prod volume)) :=
          mul_le_mul_of_nonneg_left h1_lp.2.2 bot_le
      _ = ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm f p (cylinderMeasure d T) := by
          rw [one_mul, eLpNorm_zeroExtIoo_prod]
  have hlt : eLpNorm D₂ p (cylinderMeasure d T) < ⊤ :=
    hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  exact ⟨hlt, hD₂_sm, hle⟩

theorem memLp_cylDtEtaRho {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ) {p : ENNReal} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {z : Euc d × ℝ → ℝ}
    (hz_asm : AEStronglyMeasurable z (cylinderMeasure d T)) (hz : MemLp z p (cylinderMeasure d T)) :
    MemLp (cylDtEtaRho T ρ z) p (cylinderMeasure d T) ∧
      AEStronglyMeasurable (cylDtEtaRho T ρ z) (cylinderMeasure d T) ∧
      eLpNorm (cylDtEtaRho T ρ z) p (cylinderMeasure d T) ≤
        ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm z p (cylinderMeasure d T) := by
  have hres := double_deriv_timeConv_props (T := T) (ρ := ρ) (K := fwdTimeKernel ρ)
    (contDiff_fwdTimeKernel ρ).continuous
    (fun hg ↦ by simpa [fwdTimeMoll_eq_convolution] using eLpNorm_fwdTimeMoll_le le_rfl hρ hg)
    ((contDiff_fwdTimeKernel ρ).continuous_deriv (by simp))
    (fun hg ↦ by rw [← fwdTimeMoll_eq_convolution]; exact deriv_fwdTimeMoll hρ hg)
    hp hp_top
    (fun hg ↦ by simpa [fwdTimeMoll_eq_convolution] using eLpNorm_fwdTimeMoll_le hp hρ hg)
    (fun hg _ ↦ by
      rw [← fwdTimeMoll_eq_convolution]; exact eLpNorm_deriv_fwdTimeMoll_le hp hρ hg)
    hz_asm hz
  have heq : cylDtEtaRho T ρ z = fun q : Euc d × ℝ ↦
      deriv (convolution (fwdTimeKernel ρ) (fun s ↦
        convolution (fwdTimeKernel ρ) (fun t ↦ zeroExtIoo T (fun r ↦ z (q.1, r)) t)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume s)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) q.2 := by
    funext q; simp [cylDtEtaRho, fwdTimeMoll_eq_convolution]
  rw [heq]
  exact hres

theorem memLp_cylDtVRho {d : ℕ} {T ρ : ℝ} (hρ : 0 < ρ) {p : ENNReal} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {w : Euc d × ℝ → ℝ}
    (hw_asm : AEStronglyMeasurable w (cylinderMeasure d T)) (hw : MemLp w p (cylinderMeasure d T)) :
    MemLp (cylDtVRho T ρ w) p (cylinderMeasure d T) ∧
      AEStronglyMeasurable (cylDtVRho T ρ w) (cylinderMeasure d T) ∧
      eLpNorm (cylDtVRho T ρ w) p (cylinderMeasure d T) ≤
        ENNReal.ofReal (timeDerivConst / ρ) * eLpNorm w p (cylinderMeasure d T) := by
  have hres := double_deriv_timeConv_props (T := T) (ρ := ρ) (K := bwdTimeKernel ρ)
    (contDiff_bwdTimeKernel ρ).continuous
    (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le le_rfl hρ hg)
    ((contDiff_bwdTimeKernel ρ).continuous_deriv (by simp))
    (fun hg ↦ by rw [← bwdTimeMoll_eq_convolution]; exact deriv_bwdTimeMoll hρ hg)
    hp hp_top
    (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le hp hρ hg)
    (fun hg _ ↦ by
      rw [← bwdTimeMoll_eq_convolution]; exact eLpNorm_deriv_bwdTimeMoll_le hp hρ hg)
    hw_asm hw
  have heq : cylDtVRho T ρ w = fun q : Euc d × ℝ ↦
      deriv (convolution (bwdTimeKernel ρ) (fun s ↦
        convolution (bwdTimeKernel ρ) (fun t ↦ zeroExtIoo T (fun r ↦ w (q.1, r)) t)
          (ContinuousLinearMap.lsmul ℝ ℝ) volume s)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume) q.2 := by
    funext q; simp [cylDtVRho, bwdTimeMoll_eq_convolution]
  rw [heq]
  exact hres

private lemma tendsto_double_timeConv_eLpNorm {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F]
    (M : ℝ → (ℝ → F) → ℝ → F)
    (hM_sub : ∀ (ρ : ℝ), 0 < ρ → ∀ (f g : ℝ → F),
      LocallyIntegrable f volume → LocallyIntegrable g volume → M ρ (f - g) = M ρ f - M ρ g)
    (hM_cont : ∀ (ρ : ℝ), 0 < ρ → ∀ (g : ℝ → F), LocallyIntegrable g volume → Continuous (M ρ g))
    {p : ENNReal} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (hM_le : ∀ (ρ : ℝ), 0 < ρ → ∀ (g : ℝ → F), AEStronglyMeasurable g volume →
      eLpNorm (M ρ g) p volume ≤ eLpNorm g p volume)
    (hM_tend : ∀ (g : ℝ → F), MemLp g p volume → ∀ η : ENNReal, 0 < η →
      ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ → eLpNorm (M ρ g - g) p volume ≤ η)
    (hM_asm : ∀ (ρ : ℝ), 0 < ρ → ∀ (f : Euc d × ℝ → F),
      AEStronglyMeasurable f (cylinderMeasure d T) → MemLp f p (cylinderMeasure d T) →
      AEStronglyMeasurable (fun q : Euc d × ℝ ↦
        M ρ (M ρ (zeroExtIoo T (fun s ↦ f (q.1, s)))) q.2) ((torusMeasure d).prod volume))
    {f : Euc d × ℝ → F} (hf_asm : AEStronglyMeasurable f (cylinderMeasure d T))
    (hf : MemLp f p (cylinderMeasure d T)) :
    ∀ ε : ENNReal, 0 < ε → ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ →
      eLpNorm (fun q : Euc d × ℝ ↦
        M ρ (M ρ (zeroExtIoo T (fun s ↦ f (q.1, s)))) q.2 - f q) p (cylinderMeasure d T) ≤ ε := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let H₀ : Euc d × ℝ → F := fun q ↦ zeroExtIoo T (fun s ↦ f (q.1, s)) q.2
  have hH₀_int : Integrable H₀ ((torusMeasure d).prod volume) :=
    integrable_zeroExtIoo_prod (hf.integrable hp)
  have hH₀_asm : AEStronglyMeasurable H₀ ((torusMeasure d).prod volume) :=
    hH₀_int.aestronglyMeasurable
  have hH₀_lp : MemLp H₀ p ((torusMeasure d).prod volume) := memLp_zeroExtIoo_prod hf
  let D : ∀ ρ : ℝ, 0 < ρ → Euc d × ℝ → F := fun ρ _ q ↦
    M ρ (M ρ (fun s ↦ H₀ (q.1, s))) q.2 - H₀ q
  have hD_meas : ∀ ρ (hρ : 0 < ρ), AEStronglyMeasurable (D ρ hρ) ((torusMeasure d).prod volume) :=
    fun ρ hρ ↦ (hM_asm ρ hρ f hf_asm hf).sub hH₀_asm
  let bd : Euc d → ENNReal := fun x ↦
    ((2 : ENNReal) * eLpNorm (fun s ↦ H₀ (x, s)) p volume) ^ p.toReal
  have hbd_int : ∫⁻ x, bd x ∂(torusMeasure d) ≠ ⊤ := by
    have heq : ∫⁻ x, bd x ∂(torusMeasure d) =
        ((2 : ENNReal) * eLpNorm H₀ p ((torusMeasure d).prod volume)) ^ p.toReal := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        eLpNorm_rpow_eq_lintegral_right hp0 hp_top hH₀_asm]
      have hmeas : AEMeasurable
          (fun x ↦ (eLpNorm (fun s ↦ H₀ (x, s)) p volume) ^ p.toReal) (torusMeasure d) := by
        let g := hH₀_asm.mk H₀
        have hg_sm := hH₀_asm.stronglyMeasurable_mk
        have hm : Measurable (fun x : Euc d ↦ ∫⁻ s : ℝ, ‖g (x, s)‖ₑ ^ p.toReal ∂volume) :=
          Measurable.lintegral_prod_right (hg_sm.eNorm.pow_const p.toReal)
        refine hm.aemeasurable.congr ?_
        filter_upwards [Measure.ae_ae_of_ae_prod hH₀_asm.ae_eq_mk] with x hx
        have hgx : StronglyMeasurable (fun s ↦ g (x, s)) :=
          hg_sm.comp_measurable measurable_prodMk_left
        rw [eLpNorm_congr_ae hx,
          eLpNorm_eq_eLpNorm' hp0 hp_top hgx.aestronglyMeasurable,
          eLpNorm'_eq_lintegral_eNorm, one_div, ENNReal.rpow_inv_rpow hp_pos.ne']
      rw [← lintegral_const_mul'' _ hmeas]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp [bd, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [heq]
    exact (ENNReal.rpow_lt_top_of_nonneg hp_pos.le
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hH₀_lp.eLpNorm_lt_top).ne).ne
  have hslice : ∀ᵐ x ∂(torusMeasure d), MemLp (fun s ↦ H₀ (x, s)) p volume ∧
      AEStronglyMeasurable (fun s ↦ H₀ (x, s)) volume ∧ Integrable (fun s ↦ H₀ (x, s)) volume := by
    filter_upwards [ae_slice_memLp_right hp0 hp_top hH₀_asm hH₀_lp,
      hH₀_int.prod_right_ae] with x ⟨hx_lp, hx_asm⟩ hx_int
    exact ⟨hx_lp, hx_asm, hx_int⟩
  have hD_bd : ∀ ρ (hρ : 0 < ρ), ∀ᵐ x ∂(torusMeasure d),
      (eLpNorm (fun s ↦ D ρ hρ (x, s)) p volume) ^ p.toReal ≤ bd x := by
    intro ρ hρ
    filter_upwards [hslice] with x ⟨_, hx_asm, hx_int⟩
    have hm1_cont : Continuous (M ρ (fun s ↦ H₀ (x, s))) := hM_cont ρ hρ _ hx_int.locallyIntegrable
    have htri : eLpNorm (fun s ↦ D ρ hρ (x, s)) p volume ≤
        (2 : ENNReal) * eLpNorm (fun s ↦ H₀ (x, s)) p volume := by
      have hsub : (fun s ↦ D ρ hρ (x, s)) =
          M ρ (M ρ fun s ↦ H₀ (x, s)) + -(fun s ↦ H₀ (x, s)) := by
        funext s; simp [D, sub_eq_add_neg]
      rw [hsub]
      calc eLpNorm (M ρ (M ρ fun s ↦ H₀ (x, s)) + -(fun s ↦ H₀ (x, s))) p volume
          ≤ eLpNorm (M ρ (M ρ fun s ↦ H₀ (x, s))) p volume +
              eLpNorm (-(fun s ↦ H₀ (x, s))) p volume := eLpNorm_add_le hp
        _ ≤ eLpNorm (M ρ fun s ↦ H₀ (x, s)) p volume + eLpNorm (fun s ↦ H₀ (x, s)) p volume := by
            rw [eLpNorm_neg]
            exact add_le_add (hM_le ρ hρ _ hm1_cont.aestronglyMeasurable) le_rfl
        _ ≤ eLpNorm (fun s ↦ H₀ (x, s)) p volume + eLpNorm (fun s ↦ H₀ (x, s)) p volume :=
            add_le_add (hM_le ρ hρ _ hx_asm) le_rfl
        _ = (2 : ENNReal) * eLpNorm (fun s ↦ H₀ (x, s)) p volume := by rw [two_mul]
    exact ENNReal.rpow_le_rpow htri hp_pos.le
  have hD_lim : ∀ᵐ x ∂(torusMeasure d), ∀ η : ENNReal, 0 < η →
      ∃ r₀ > 0, ∀ r (hr : 0 < r), r < r₀ → eLpNorm (fun s ↦ D r hr (x, s)) p volume ≤ η := by
    filter_upwards [hslice] with x ⟨hx_lp, hx_asm, hx_int⟩ η hη
    have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
    obtain ⟨r₀, hr₀, hle⟩ := hM_tend _ hx_lp (η / 2) hη2
    refine ⟨r₀, hr₀, fun r hr hlt ↦ ?_⟩
    have hm1_cont : Continuous (M r (fun s ↦ H₀ (x, s))) := hM_cont r hr _ hx_int.locallyIntegrable
    have hsplit : (fun s ↦ D r hr (x, s)) =
        M r (M r (fun s ↦ H₀ (x, s)) - fun s ↦ H₀ (x, s)) +
          (M r (fun s ↦ H₀ (x, s)) - fun s ↦ H₀ (x, s)) := by
      rw [hM_sub r hr _ _ hm1_cont.locallyIntegrable hx_int.locallyIntegrable]
      funext s; simp [D, sub_add_sub_cancel]
    rw [hsplit]
    calc eLpNorm (M r (M r (fun s ↦ H₀ (x, s)) - fun s ↦ H₀ (x, s)) +
          (M r (fun s ↦ H₀ (x, s)) - fun s ↦ H₀ (x, s))) p volume
        ≤ eLpNorm (M r (M r (fun s ↦ H₀ (x, s)) - fun s ↦ H₀ (x, s))) p volume +
            eLpNorm (M r (fun s ↦ H₀ (x, s)) - fun s ↦ H₀ (x, s)) p volume := eLpNorm_add_le hp
      _ ≤ eLpNorm (M r (fun s ↦ H₀ (x, s)) - fun s ↦ H₀ (x, s)) p volume +
            eLpNorm (M r (fun s ↦ H₀ (x, s)) - fun s ↦ H₀ (x, s)) p volume :=
          add_le_add (hM_le r hr _ (hm1_cont.aestronglyMeasurable.sub hx_asm)) le_rfl
      _ ≤ η / 2 + η / 2 := add_le_add (hle r hr hlt) (hle r hr hlt)
      _ = η := ENNReal.add_halves η
  intro ε hε
  obtain ⟨ρ₀, hρ₀, hsmall⟩ := exists_small_eLpNorm_of_ae_slice_right hp0 hp_top D hD_meas
    bd hbd_int hD_bd hD_lim ε hε
  refine ⟨ρ₀, hρ₀, fun ρ hρ hlt ↦ ?_⟩
  have hcongr : (fun q : Euc d × ℝ ↦ M ρ (M ρ (zeroExtIoo T (fun s ↦ f (q.1, s)))) q.2 - f q) =ᵐ[
      cylinderMeasure d T] D ρ hρ := by
    rw [cylinderMeasure_eq_prod_Ioo]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with ⟨x, t⟩ ⟨_, ht⟩
    simp [D, H₀, zeroExtIoo_eq_ind, ht]
  calc eLpNorm (fun q : Euc d × ℝ ↦
        M ρ (M ρ (zeroExtIoo T (fun s ↦ f (q.1, s)))) q.2 - f q) p (cylinderMeasure d T)
      = eLpNorm (D ρ hρ) p (cylinderMeasure d T) := eLpNorm_congr_ae hcongr
    _ ≤ eLpNorm (D ρ hρ) p ((torusMeasure d).prod volume) :=
        eLpNorm_mono_measure _ (cylinderMeasure_le_prod d T)
    _ ≤ ε := hsmall ρ hρ hlt

theorem tendsto_cylEtaRho_eLpNorm {d : ℕ} {T : ℝ} {r : ENNReal} (hr : 1 ≤ r) (hr_top : r ≠ ⊤)
    {z : Euc d × ℝ → ℝ} (hz_asm : AEStronglyMeasurable z (cylinderMeasure d T))
    (hz : MemLp z r (cylinderMeasure d T)) (ε : ENNReal) (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ →
      eLpNorm (cylEtaRho T ρ z - z) r (cylinderMeasure d T) ≤ ε :=
  tendsto_double_timeConv_eLpNorm fwdTimeMoll
    (fun _ hρ _ _ hf hg ↦ fwdTimeMoll_sub hρ hf hg)
    (fun _ hρ _ hg ↦ (contDiff_fwdTimeMoll hρ hg).continuous)
    hr hr_top
    (fun _ hρ _ hg ↦ eLpNorm_fwdTimeMoll_le hr hρ hg)
    (fun _ hg η hη ↦ tendsto_fwdTimeMoll_eLpNorm hr hr_top hg η hη)
    (fun ρ hρ f hfa hf ↦ by
      simp_rw [fwdTimeMoll_eq_convolution]
      exact (double_timeConv_props (T := T) (K := fwdTimeKernel ρ)
        (contDiff_fwdTimeKernel ρ).continuous
        (fun hg ↦ by simpa [fwdTimeMoll_eq_convolution] using eLpNorm_fwdTimeMoll_le le_rfl hρ hg)
        hr hr_top
        (fun hg ↦ by simpa [fwdTimeMoll_eq_convolution] using eLpNorm_fwdTimeMoll_le hr hρ hg)
        hfa hf).2.2.2.1)
    hz_asm hz ε hε

theorem tendsto_cylVRho_eLpNorm {d : ℕ} {T : ℝ} {γ : ENNReal} (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤)
    {w : Euc d × ℝ → ℝ} (hw_asm : AEStronglyMeasurable w (cylinderMeasure d T))
    (hw : MemLp w γ (cylinderMeasure d T)) (ε : ENNReal) (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ →
      eLpNorm (cylVRho T ρ w - w) γ (cylinderMeasure d T) ≤ ε :=
  tendsto_double_timeConv_eLpNorm bwdTimeMoll
    (fun _ hρ _ _ hf hg ↦ bwdTimeMoll_sub hρ hf hg)
    (fun _ hρ _ hg ↦ (contDiff_bwdTimeMoll hρ hg).continuous)
    hγ hγ_top
    (fun _ hρ _ hg ↦ eLpNorm_bwdTimeMoll_le hγ hρ hg)
    (fun _ hg η hη ↦ tendsto_bwdTimeMoll_eLpNorm hγ hγ_top hg η hη)
    (fun ρ hρ f hfa hf ↦ by
      simp_rw [bwdTimeMoll_eq_convolution]
      exact (double_timeConv_props (T := T) (K := bwdTimeKernel ρ)
        (contDiff_bwdTimeKernel ρ).continuous
        (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le le_rfl hρ hg)
        hγ hγ_top
        (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le hγ hρ hg)
        hfa hf).2.2.2.1)
    hw_asm hw ε hε

theorem tendsto_cylGradVRho_eLpNorm {d : ℕ} {T : ℝ} (hT : 0 < T)
    {γ : ENNReal} (hγ : 1 ≤ γ) (hγ_top : γ ≠ ⊤) {w : Euc d × ℝ → ℝ}
    (hw : MemCylinderSpaceW1p T γ w) (ε : ENNReal) (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ < ρ₀ →
      eLpNorm (cylGradVRho T ρ w - cylWeakGrad T w) γ (cylinderMeasure d T) ≤ ε :=
  tendsto_double_timeConv_eLpNorm bwdTimeMoll
    (fun _ hρ _ _ hf hg ↦ bwdTimeMoll_sub hρ hf hg)
    (fun _ hρ _ hg ↦ (contDiff_bwdTimeMoll hρ hg).continuous)
    hγ hγ_top
    (fun _ hρ _ hg ↦ eLpNorm_bwdTimeMoll_le hγ hρ hg)
    (fun _ hg η hη ↦ tendsto_bwdTimeMoll_eLpNorm hγ hγ_top hg η hη)
    (fun ρ hρ f hfa hf ↦ by
      simp_rw [bwdTimeMoll_eq_convolution]
      exact (double_timeConv_props (T := T) (K := bwdTimeKernel ρ)
        (contDiff_bwdTimeKernel ρ).continuous
        (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le le_rfl hρ hg)
        hγ hγ_top
        (fun hg ↦ by simpa [bwdTimeMoll_eq_convolution] using eLpNorm_bwdTimeMoll_le hγ hρ hg)
        hfa hf).2.2.2.1)
    (hw.hasCylinderWeakGrad hT).2.1.aestronglyMeasurable (hw.memLp_grad hT) ε hε

end TemporalCylinderMollifiers

end Papers.arxiv_2604_00681
