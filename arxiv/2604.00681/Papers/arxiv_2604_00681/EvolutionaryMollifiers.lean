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
public import Papers.arxiv_2604_00681.TimeMollifiers
public import Papers.arxiv_2604_00681.EvolutionaryRegularity

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Evolutionary Space-Time Mollifiers and Cancellation Lemmas

This module lifts the spatial coefficient-adapted mollifiers (`AdaptedMollifiers.lean`) and the
one-sided forward/backward temporal mollifiers (`TimeMollifiers.lean`) to the space-time cylinder
`𝕋^d × (0, T)` (`main_final.tex`, `\label{emol}`, `\eqref{eq:justrho}`, Step 3 of
`\label{Th:uniq-time}`).

## Main declarations

* `cylZeroExtWrap`, `tensorKernel`, `cylTensorMoll`: periodic spatial lift with temporal zero
  extension on `(0, T)` and joint space-time convolution.
* `cylEtaRho`, `cylVRho`, `cylGradVRho`, `cylDtEtaRho`, `cylDtVRho`: double one-sided temporal
  mollifications in time.
* `cylEtaRhoDelta`, `cylVRhoDelta`: doubly mollified perturbations `(η̄^{ρ,δ}, v̄^{ρ,δ})` in
  space and time (`IsCylinderContDiff T 2` / `⊤`), vanishing for `t ≤ 0` and `t ≥ T`, together
  with iterated temporal-spatial representations and `cylLaplacian_cylVRhoDelta_eq_bwd`.

See `EvolutionaryMollifierConvergence.lean` for fixed-`ρ` and `ρ → 0+` convergence, exact
cancellations, and `IsCylinderCompactTest T` approximation.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open PaperLib.Analysis.PDE
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Zero-Extended Periodic Lift and Tensor Convolution -/

section TensorSpaceTimeMollifiers

private lemma volume_prod_isAddLeftInvariant {d : ℕ} :
    (volume : Measure (Euc d × ℝ)).IsAddLeftInvariant :=
  ⟨fun c ↦ by
    have heq : (fun x : Euc d × ℝ ↦ c + x) = Prod.map (c.1 + ·) (c.2 + ·) := rfl
    rw [Measure.volume_eq_prod (Euc d) ℝ, heq,
      ← Measure.map_prod_map (volume : Measure (Euc d)) (volume : Measure ℝ)
        (measurable_const_add c.1) (measurable_const_add c.2),
      map_add_left_eq_self, map_add_left_eq_self]⟩

private lemma volume_prod_isNegInvariant {d : ℕ} :
    (volume : Measure (Euc d × ℝ)).IsNegInvariant :=
  ⟨by
    have heq : (Neg.neg : Euc d × ℝ → Euc d × ℝ) = Prod.map Neg.neg Neg.neg := rfl
    dsimp only [Measure.neg]
    rw [Measure.volume_eq_prod (Euc d) ℝ, heq,
      ← Measure.map_prod_map (volume : Measure (Euc d)) (volume : Measure ℝ)
        measurable_neg measurable_neg,
      Measure.map_neg_eq_self, Measure.map_neg_eq_self]⟩

/-- Periodic spatial lift composed with temporal zero extension on `Ioo 0 T`. -/
def cylZeroExtWrap {d : ℕ} (T : ℝ) {F : Type*} [Zero F] (f : Euc d × ℝ → F) :
    Euc d × ℝ → F :=
  fun p ↦ zeroExtIoo T (fun t ↦ f (wrapUnit p.1, t)) p.2

/-- Product tensor kernel `(x, t) ↦ K x * L t` on `Euc d × ℝ`. -/
def tensorKernel {d : ℕ} (K : Euc d → ℝ) (L : ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ K p.1 * L p.2

/-- Single space-time convolution `(K ⊗ L) ⋆ (cylZeroExtWrap T f)` on `Euc d × ℝ`. -/
def cylTensorMoll {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Euc d → ℝ) (L : ℝ → ℝ) (T : ℝ) (f : Euc d × ℝ → F) : Euc d × ℝ → F :=
  tensorKernel K L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] cylZeroExtWrap T f

theorem cylZeroExtWrap_add_intVec {d : ℕ} (T : ℝ) {F : Type*} [Zero F]
    (f : Euc d × ℝ → F) (x : Euc d) (t : ℝ) (k : Fin d → ℤ) :
    cylZeroExtWrap T f (x + intVec k, t) = cylZeroExtWrap T f (x, t) := by
  simp only [cylZeroExtWrap]; simp_rw [wrapUnit_isUnitPeriodic x k]

theorem cylZeroExtWrap_eq_zero_of_notMem {d : ℕ} {T : ℝ} {F : Type*} [Zero F]
    (f : Euc d × ℝ → F) {x : Euc d} {t : ℝ} (ht : t ∉ Set.Ioo 0 T) :
    cylZeroExtWrap T f (x, t) = 0 :=
  zeroExtIoo_eq_zero ht

private lemma cylMeasure_eq_restrict {d : ℕ} {T : ℝ} :
    cylinderMeasure d T = (volume : Measure (Euc d × ℝ)).restrict (cylinderSet d T) := by
  rw [cylinderMeasure, torusMeasure, cylinderSet, Measure.prod_restrict,
    Measure.volume_eq_prod (Euc d) ℝ]

theorem cylZeroExtWrap_ae_eq {d : ℕ} {T : ℝ} {F : Type*} [Zero F]
    (f : Euc d × ℝ → F) :
    cylZeroExtWrap T f =ᵐ[cylinderMeasure d T] f := by
  rw [cylMeasure_eq_restrict]
  refine (ae_restrict_mem ((measurableSet_unitCube d).prod measurableSet_Ioo)).mono fun p hp ↦ ?_
  dsimp only [cylZeroExtWrap]
  rw [wrapUnit_eq_self hp.1, zeroExtIoo_eq_self hp.2]

private lemma quasiMeasurePreserving_wrapProd {d : ℕ} {T : ℝ} :
    QuasiMeasurePreserving (Prod.map wrapUnit (id : ℝ → ℝ))
      ((volume : Measure (Euc d)).prod (volume.restrict (Set.Ioo 0 T))) (cylinderMeasure d T) := by
  refine ⟨(measurable_wrapUnit.prodMap measurable_id).aemeasurable, fun s hzero ↦ ?_⟩
  obtain ⟨u, hsu, hu_m, hu0⟩ := exists_measurable_superset_of_null hzero
  refine measure_mono_null hsu ?_
  rw [Measure.map_apply (measurable_wrapUnit.prodMap measurable_id) hu_m]
  rw [cylinderMeasure, Measure.measure_prod_null hu_m] at hu0
  have hwrap : ∀ᵐ x : Euc d ∂volume,
      (volume.restrict (Set.Ioo 0 T)) (Prod.mk (wrapUnit x) ⁻¹' u) = 0 :=
    ae_wrapUnit_of_ae hu0
  have hpre : MeasurableSet (Prod.map wrapUnit (id : ℝ → ℝ) ⁻¹' u) :=
    hu_m.preimage (measurable_wrapUnit.prodMap measurable_id)
  rw [Measure.measure_prod_null hpre]
  exact hwrap

private lemma ae_zeroExtWrap_eq_strongMeasurable_x {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] {f : Euc d × ℝ → F} (hf : Integrable f (cylinderMeasure d T)) :
    let g₀ := hf.aestronglyMeasurable.mk f
    ∀ᵐ y : Euc d ∂volume,
      (fun r ↦ cylZeroExtWrap T f (y, r)) =ᵐ[volume] (fun r ↦ cylZeroExtWrap T g₀ (y, r)) := by
  let g₀ := hf.aestronglyMeasurable.mk f
  have hae : f =ᵐ[cylinderMeasure d T] g₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hmem : ∀ᵐ y ∂torusMeasure d,
      (fun r ↦ f (y, r)) =ᵐ[volume.restrict (Set.Ioo 0 T)] (fun r ↦ g₀ (y, r)) := by
    rw [cylinderMeasure] at hae
    exact Measure.ae_ae_of_ae_prod hae
  refine (ae_wrapUnit_of_ae hmem).mono fun y hy ↦ ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hy] with r hr
  by_cases hI : r ∈ Set.Ioo 0 T
  · dsimp only [cylZeroExtWrap]
    rw [zeroExtIoo_eq_self hI, zeroExtIoo_eq_self hI, hr hI]
  · rw [cylZeroExtWrap_eq_zero_of_notMem f hI, cylZeroExtWrap_eq_zero_of_notMem g₀ hI]

private lemma ae_zeroExtWrap_eq_strongMeasurable_t {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] {f : Euc d × ℝ → F} (hf : Integrable f (cylinderMeasure d T)) :
    let g₀ := hf.aestronglyMeasurable.mk f
    ∀ᵐ r : ℝ ∂volume,
      (fun y : Euc d ↦ cylZeroExtWrap T f (y, r)) =ᵐ[volume]
        (fun y : Euc d ↦ cylZeroExtWrap T g₀ (y, r)) := by
  let g₀ := hf.aestronglyMeasurable.mk f
  have hae : f =ᵐ[cylinderMeasure d T] g₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hswap : (fun p : ℝ × Euc d ↦ f (p.2, p.1)) =ᵐ[(volume.restrict (Set.Ioo 0 T)).prod
      (torusMeasure d)] (fun p : ℝ × Euc d ↦ g₀ (p.2, p.1)) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae
  have hmem : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 T),
      (fun y ↦ f (y, r)) =ᵐ[torusMeasure d] (fun y ↦ g₀ (y, r)) :=
    Measure.ae_ae_of_ae_prod hswap
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hmem] with r hr
  by_cases hI : r ∈ Set.Ioo 0 T
  · refine (ae_wrapUnit_of_ae_torusMeasure (hr hI)).mono fun y hy ↦ ?_
    dsimp only [cylZeroExtWrap]
    rw [zeroExtIoo_eq_self hI, zeroExtIoo_eq_self hI]
    exact hy
  · refine ae_of_all _ fun y ↦ ?_
    dsimp only
    rw [cylZeroExtWrap_eq_zero_of_notMem f hI, cylZeroExtWrap_eq_zero_of_notMem g₀ hI]

private lemma integrable_cylZeroExtWrap_slice_x {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] {f : Euc d × ℝ → F}
    (hf : Integrable f (cylinderMeasure d T)) :
    ∀ᵐ x : Euc d ∂volume, Integrable (fun s ↦ cylZeroExtWrap T f (x, s)) volume := by
  let g₀ := hf.aestronglyMeasurable.mk f
  have hg₀_int : Integrable g₀ (cylinderMeasure d T) :=
    hf.congr hf.aestronglyMeasurable.ae_eq_mk
  have h1 : ∀ᵐ x ∂torusMeasure d,
      Integrable (fun s ↦ g₀ (x, s)) (volume.restrict (Set.Ioo 0 T)) := by
    rw [cylinderMeasure] at hg₀_int
    exact hg₀_int.prod_right_ae
  filter_upwards [ae_wrapUnit_of_ae h1, ae_zeroExtWrap_eq_strongMeasurable_x hf] with x hx hae
  have hind : (fun s ↦ cylZeroExtWrap T g₀ (x, s)) =
      Set.indicator (Set.Ioo 0 T) (fun s ↦ g₀ (wrapUnit x, s)) := by
    dsimp only [cylZeroExtWrap]
    rw [zeroExtIoo_eq_ind]
  have hg₀_s : Integrable (fun s ↦ cylZeroExtWrap T g₀ (x, s)) volume := by
    rw [hind, integrable_indicator_iff measurableSet_Ioo]
    exact hx
  exact hg₀_s.congr hae.symm

private lemma aestronglyMeasurable_cylZeroExtWrap {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] {f : Euc d × ℝ → F} (hf : Integrable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (cylZeroExtWrap T f) volume := by
  let g₀ := hf.aestronglyMeasurable.mk f
  have hg₀_meas : StronglyMeasurable g₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hsm : StronglyMeasurable (cylZeroExtWrap T g₀) := by
    have hpair : Measurable (fun p : Euc d × ℝ ↦ (wrapUnit p.1, p.2)) :=
      (measurable_wrapUnit.comp measurable_fst).prodMk measurable_snd
    have hind : cylZeroExtWrap T g₀ =
        (Set.univ ×ˢ Set.Ioo 0 T).indicator (fun p ↦ g₀ (wrapUnit p.1, p.2)) := by
      ext p
      by_cases ht : p.2 ∈ Set.Ioo 0 T
      · simp [cylZeroExtWrap, zeroExtIoo_eq_self ht, ht]
      · simp [cylZeroExtWrap, zeroExtIoo_eq_zero ht, ht]
    rw [hind]
    exact (hg₀_meas.comp_measurable hpair).indicator (MeasurableSet.univ.prod measurableSet_Ioo)
  have hae_Ioo : (fun p : Euc d × ℝ ↦ g₀ (wrapUnit p.1, p.2)) =ᵐ[
      (volume : Measure (Euc d)).prod (volume.restrict (Set.Ioo 0 T))]
      (fun p ↦ f (wrapUnit p.1, p.2)) :=
    quasiMeasurePreserving_wrapProd.ae hf.aestronglyMeasurable.ae_eq_mk.symm
  have hae_res : ∀ᵐ p : Euc d × ℝ ∂(volume : Measure (Euc d × ℝ)).restrict
      (Set.univ ×ˢ Set.Ioo 0 T), g₀ (wrapUnit p.1, p.2) = f (wrapUnit p.1, p.2) := by
    rwa [Measure.volume_eq_prod (Euc d) ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioo)] at hae_res
  have hae : cylZeroExtWrap T g₀ =ᵐ[volume] cylZeroExtWrap T f := by
    refine hae_res.mono fun p hp ↦ ?_
    by_cases ht : p.2 ∈ Set.Ioo 0 T
    · have hpt := hp ⟨Set.mem_univ _, ht⟩
      dsimp only [cylZeroExtWrap]
      rw [zeroExtIoo_eq_self ht, zeroExtIoo_eq_self ht, hpt]
    · rw [cylZeroExtWrap_eq_zero_of_notMem g₀ ht, cylZeroExtWrap_eq_zero_of_notMem f ht]
  exact hsm.aestronglyMeasurable.congr hae

private lemma locallyIntegrable_cylZeroExtWrap {d : ℕ} {T : ℝ} {F : Type*}
    [NormedAddCommGroup F] {f : Euc d × ℝ → F}
    (hf : Integrable f (cylinderMeasure d T)) :
    LocallyIntegrable (cylZeroExtWrap T f) volume := by
  have hh : Integrable (fun x : Euc d ↦ ∫ t in Set.Ioo 0 T, ‖f (x, t)‖) (torusMeasure d) := by
    have hfn := hf.norm
    rw [cylinderMeasure] at hfn
    exact hfn.integral_prod_left
  have hh_loc : LocallyIntegrable (fun x : Euc d ↦
      ∫ t in Set.Ioo 0 T, ‖f (wrapUnit x, t)‖) volume :=
    locallyIntegrable_wrapUnit hh
  rw [locallyIntegrable_iff]
  intro K hK
  let K₁ : Set (Euc d) := Prod.fst '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  have hh_K₁ : IntegrableOn (fun x : Euc d ↦ ∫ t in Set.Ioo 0 T, ‖f (wrapUnit x, t)‖) K₁ volume :=
    hh_loc.integrableOn_isCompact hK₁
  have hprod_int : IntegrableOn (cylZeroExtWrap T f) (K₁ ×ˢ Set.univ) volume := by
    have hmeas : MeasurableSet (K₁ ×ˢ (Set.univ : Set ℝ)) :=
      hK₁.measurableSet.prod MeasurableSet.univ
    have hasm : AEStronglyMeasurable
        ((K₁ ×ˢ (Set.univ : Set ℝ)).indicator (cylZeroExtWrap T f)) volume :=
      (aestronglyMeasurable_cylZeroExtWrap hf).indicator hmeas
    have hint_prod : Integrable
        ((K₁ ×ˢ (Set.univ : Set ℝ)).indicator (cylZeroExtWrap T f)) (volume.prod volume) := by
      have hasm' : AEStronglyMeasurable
          ((K₁ ×ˢ (Set.univ : Set ℝ)).indicator (cylZeroExtWrap T f)) (volume.prod volume) := by
        convert hasm
      rw [integrable_prod_iff hasm']
      refine ⟨?_, ?_⟩
      · filter_upwards [integrable_cylZeroExtWrap_slice_x hf] with x hx
        by_cases hxK : x ∈ K₁
        · exact hx.congr (ae_of_all _ fun t ↦ by simp [Set.indicator, hxK])
        · simp [Set.indicator, hxK]
      · have hae_int : (fun x : Euc d ↦
            ∫ t : ℝ, ‖(K₁ ×ˢ (Set.univ : Set ℝ)).indicator (cylZeroExtWrap T f) (x, t)‖) =ᵐ[volume]
            K₁.indicator (fun x : Euc d ↦ ∫ t in Set.Ioo 0 T, ‖f (wrapUnit x, t)‖) := by
          refine ae_of_all _ fun x ↦ ?_
          by_cases hxK : x ∈ K₁
          · rw [Set.indicator_of_mem hxK]
            have h1 : (fun t : ℝ ↦
                ‖(K₁ ×ˢ (Set.univ : Set ℝ)).indicator (cylZeroExtWrap T f) (x, t)‖) =
                (Set.Ioo 0 T).indicator (fun t ↦ ‖f (wrapUnit x, t)‖) := by
              ext t; by_cases ht : t ∈ Set.Ioo 0 T
              · simp [Set.indicator, hxK, ht, cylZeroExtWrap, zeroExtIoo_eq_self ht]
              · simp [Set.indicator, hxK, ht, cylZeroExtWrap_eq_zero_of_notMem f ht]
            dsimp only; rw [h1, integral_indicator measurableSet_Ioo]
          · simp [Set.indicator, hxK]
        exact ((integrable_indicator_iff hK₁.measurableSet).mpr hh_K₁).congr hae_int.symm
    exact (integrable_indicator_iff hmeas).mp (by convert hint_prod)
  have hK_sub : K ⊆ K₁ ×ˢ Set.univ := fun p hp ↦ ⟨⟨p, hp, rfl⟩, Set.mem_univ _⟩
  exact IntegrableOn.mono_set hprod_int hK_sub

theorem hasCompactSupport_tensorKernel {d : ℕ} {K : Euc d → ℝ} {L : ℝ → ℝ}
    (hK : HasCompactSupport K) (hL : HasCompactSupport L) :
    HasCompactSupport (tensorKernel K L) := by
  refine HasCompactSupport.of_support_subset_isCompact (hK.isCompact.prod hL.isCompact)
    fun p hp ↦ ?_
  rw [Function.mem_support, tensorKernel] at hp
  exact ⟨subset_tsupport K (Function.mem_support.mpr (left_ne_zero_of_mul hp)),
    subset_tsupport L (Function.mem_support.mpr (right_ne_zero_of_mul hp))⟩

theorem contDiff_tensorKernel {d : ℕ} {K : Euc d → ℝ} {L : ℝ → ℝ} {n : WithTop ℕ∞}
    (hK : ContDiff ℝ n K) (hL : ContDiff ℝ n L) :
    ContDiff ℝ n (tensorKernel K L) :=
  (hK.comp contDiff_fst).mul (hL.comp contDiff_snd)

theorem isUnitPeriodic_convolution_left {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Euc d × ℝ → ℝ)
    {g : Euc d × ℝ → F} (hg : ∀ x t k, g (x + intVec k, t) = g (x, t))
    (x : Euc d) (t : ℝ) (k : Fin d → ℤ) :
    (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (x + intVec k, t) =
      (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (x, t) := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  congr 1
  have hsub : (x + intVec k, t) - s = (x - s.1 + intVec k, t - s.2) := by
    ext i <;> simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  rw [hsub]
  exact hg (x - s.1) (t - s.2) k

theorem isCylinderContDiff_cylTensorMoll {d : ℕ} {T : ℝ} {K : Euc d → ℝ} {L : ℝ → ℝ}
    {f : Euc d × ℝ → ℝ} (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
    (hLc : HasCompactSupport L) (hLs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L)
    (hf : Integrable f (cylinderMeasure d T)) :
    IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (cylTensorMoll K L T f) := by
  have := volume_prod_isAddLeftInvariant (d := d)
  have := volume_prod_isNegInvariant (d := d)
  refine ⟨(hasCompactSupport_tensorKernel hKc hLc).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_tensorKernel hKs hLs)
    (locallyIntegrable_cylZeroExtWrap hf), ?_⟩
  intro x t k
  exact isUnitPeriodic_convolution_left (tensorKernel K L)
    (fun y s m ↦ cylZeroExtWrap_add_intVec T f y s m) x t k

theorem isCylinderContDiff_double_cylTensorMoll {d : ℕ} {T : ℝ} {K : Euc d → ℝ} {L : ℝ → ℝ}
    {f : Euc d × ℝ → ℝ} (hKc : HasCompactSupport K) (hKs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K)
    (hLc : HasCompactSupport L) (hLs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L)
    (hf : Integrable f (cylinderMeasure d T)) :
    IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞)
      (tensorKernel K L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] cylTensorMoll K L T f) := by
  have := volume_prod_isAddLeftInvariant (d := d)
  have := volume_prod_isNegInvariant (d := d)
  have h1 := isCylinderContDiff_cylTensorMoll hKc hKs hLc hLs hf
  refine ⟨(hasCompactSupport_tensorKernel hKc hLc).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_tensorKernel hKs hLs)
    h1.1.continuous.locallyIntegrable, ?_⟩
  intro x t k
  exact isUnitPeriodic_convolution_left (tensorKernel K L) h1.2 x t k

private lemma integrable_cylZeroExtWrap_mul_compact_prod {d : ℕ} {T : ℝ}
    {K : Euc d → ℝ} (hKc : Continuous K) (hKs : HasCompactSupport K)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) (x : Euc d) :
    Integrable (fun p : Euc d × ℝ ↦ K (x - p.1) * cylZeroExtWrap T f p) volume := by
  have hloc := locallyIntegrable_cylZeroExtWrap hf
  have hcs : HasCompactSupport (fun y : Euc d ↦ K (x - y)) :=
    hKs.comp_homeomorph (Homeomorph.subLeft x)
  have hsupp_sub : Function.support (fun p : Euc d × ℝ ↦ K (x - p.1) * cylZeroExtWrap T f p) ⊆
      tsupport (fun y : Euc d ↦ K (x - y)) ×ˢ Set.Icc 0 T := by
    intro p hp
    rw [Function.mem_support] at hp
    refine ⟨subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hp)), ?_⟩
    by_contra hnot
    have hI : p.2 ∉ Set.Ioo 0 T := fun h ↦ hnot (Set.Ioo_subset_Icc_self h)
    exact (right_ne_zero_of_mul hp) (cylZeroExtWrap_eq_zero_of_notMem f hI)
  have hcpt : IsCompact (tsupport (fun y : Euc d ↦ K (x - y)) ×ˢ Set.Icc 0 T) :=
    hcs.isCompact.prod isCompact_Icc
  have hcont : Continuous (fun p : Euc d × ℝ ↦ K (x - p.1)) :=
    hKc.comp (continuous_const.sub continuous_fst)
  have hint_cpt : IntegrableOn (fun p : Euc d × ℝ ↦ K (x - p.1) * cylZeroExtWrap T f p)
      (tsupport (fun y : Euc d ↦ K (x - y)) ×ˢ Set.Icc 0 T) volume :=
    (hloc.integrableOn_isCompact hcpt).continuousOn_mul hcont.continuousOn hcpt
  exact (integrableOn_iff_integrable_of_support_subset hsupp_sub).mp hint_cpt

private lemma integrable_cylZeroExtWrap_mul_x_shift {d : ℕ} {T : ℝ} {K : Euc d → ℝ}
    (hKc : Continuous K) (hKs : HasCompactSupport K) {f : Euc d × ℝ → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) (x : Euc d) :
    Integrable (fun p : Euc d × ℝ ↦ ‖K p.1‖ * ‖cylZeroExtWrap T f (x - p.1, p.2)‖) volume := by
  have h1 := integrable_cylZeroExtWrap_mul_compact_prod hKc hKs hf x
  have hnorm : Integrable (fun q : Euc d × ℝ ↦ ‖K (x - q.1) * cylZeroExtWrap T f q‖) volume :=
    h1.norm
  have hmp : MeasurePreserving (fun p : Euc d × ℝ ↦ (x - p.1, p.2)) volume volume := by
    have hprod : MeasurePreserving (fun p : Euc d × ℝ ↦ (x - p.1, p.2))
        ((volume : Measure (Euc d)).prod volume) ((volume : Measure (Euc d)).prod volume) :=
      (Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id volume)
    convert hprod
  have hemb : MeasurableEmbedding (fun p : Euc d × ℝ ↦ (x - p.1, p.2)) :=
    ((MeasurableEquiv.subLeft x).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
  have hfin := (hmp.integrable_comp_emb hemb).mpr hnorm
  simpa [Function.comp_def, norm_mul, sub_sub_cancel] using hfin

private lemma integrable_cylZeroExtWrap_compactSet_mul {d : ℕ} {T : ℝ}
    {C : Set (Euc d)} (hC : IsCompact C) {f : Euc d × ℝ → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    Integrable (fun r : ℝ ↦ ∫ z in C, ‖cylZeroExtWrap T f (z, r)‖) volume := by
  have hloc := locallyIntegrable_cylZeroExtWrap hf
  have hcpt : IsCompact (C ×ˢ Set.Icc 0 T) := hC.prod isCompact_Icc
  have hint_norm : Integrable ((C ×ˢ Set.Icc 0 T).indicator
      (fun p : Euc d × ℝ ↦ ‖cylZeroExtWrap T f p‖)) (volume.prod volume) := by
    have h0 := (integrable_indicator_iff hcpt.measurableSet).mpr
      (hloc.integrableOn_isCompact hcpt).norm
    convert h0
  have hint_r := hint_norm.integral_prod_right
  have hcongr : (fun r : ℝ ↦ ∫ z : Euc d,
      (C ×ˢ Set.Icc 0 T).indicator (fun p ↦ ‖cylZeroExtWrap T f p‖) (z, r)) =
      fun r : ℝ ↦ ∫ z in C, ‖cylZeroExtWrap T f (z, r)‖ := by
    ext r
    by_cases hr : r ∈ Set.Icc 0 T
    · rw [← integral_indicator hC.measurableSet]
      congr 1; ext z
      by_cases hz : z ∈ C <;> simp [Set.indicator, hz, hr]
    · have hrI : r ∉ Set.Ioo 0 T := fun h ↦ hr (Set.Ioo_subset_Icc_self h)
      have h1 : ∀ z, ‖cylZeroExtWrap T f (z, r)‖ = 0 := fun z ↦ by
        rw [cylZeroExtWrap_eq_zero_of_notMem f hrI, norm_zero]
      simp [Set.indicator, hr, h1]
  rw [← hcongr]
  exact hint_r

private lemma aestronglyMeasurable_time_slice_conv {d : ℕ} {T : ℝ} {L : ℝ → ℝ}
    (hLc : Continuous L) {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    AEStronglyMeasurable
      (fun p : ℝ × Euc d ↦ (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun r ↦ cylZeroExtWrap T f (p.2, r))) p.1)
      volume := by
  let g₀ := hf.aestronglyMeasurable.mk f
  have hg₀_meas : StronglyMeasurable g₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hker_meas : StronglyMeasurable
      (fun q : (ℝ × Euc d) × ℝ ↦ L q.2 * cylZeroExtWrap T g₀ (q.1.2, q.1.1 - q.2)) := by
    have h1 : Measurable (fun q : (ℝ × Euc d) × ℝ ↦ L q.2) := hLc.measurable.comp measurable_snd
    have h2 : Measurable (fun q : (ℝ × Euc d) × ℝ ↦ cylZeroExtWrap T g₀ (q.1.2, q.1.1 - q.2)) := by
      have hpair : Measurable (fun q : (ℝ × Euc d) × ℝ ↦ (wrapUnit q.1.2, q.1.1 - q.2)) :=
        (measurable_wrapUnit.comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd)
      have heq : (fun q : (ℝ × Euc d) × ℝ ↦ cylZeroExtWrap T g₀ (q.1.2, q.1.1 - q.2)) =
          ((fun a : (ℝ × Euc d) × ℝ ↦ a.1.1 - a.2) ⁻¹' Set.Ioo 0 T).indicator
            (g₀ ∘ fun q ↦ (wrapUnit q.1.2, q.1.1 - q.2)) := by
        ext q
        by_cases hq : q.1.1 - q.2 ∈ Set.Ioo 0 T
        · simp [cylZeroExtWrap, zeroExtIoo_eq_self hq, hq]
        · simp [cylZeroExtWrap_eq_zero_of_notMem g₀ hq, hq]
      rw [heq]
      exact (hg₀_meas.measurable.comp hpair).indicator
        (measurableSet_Ioo.preimage ((measurable_fst.comp measurable_fst).sub measurable_snd))
    exact (h1.mul h2).stronglyMeasurable
  have hsm : StronglyMeasurable
      (fun p : ℝ × Euc d ↦ ∫ r : ℝ, L r * cylZeroExtWrap T g₀ (p.2, p.1 - r)) :=
    hker_meas.integral_prod_right'
  have hae_pair : (fun p : ℝ × Euc d ↦ ∫ r : ℝ, L r * cylZeroExtWrap T g₀ (p.2, p.1 - r)) =ᵐ[
      volume] fun p : ℝ × Euc d ↦
      (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ cylZeroExtWrap T f (p.2, r))) p.1 := by
    have hae_prod : (fun p : ℝ × Euc d ↦ ∫ r : ℝ, L r * cylZeroExtWrap T g₀ (p.2, p.1 - r)) =ᵐ[
        volume.prod volume] fun p : ℝ × Euc d ↦
        (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ cylZeroExtWrap T f (p.2, r))) p.1 := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_zeroExtWrap_eq_strongMeasurable_x hf)] with p hp
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine integral_congr_ae
        (((Measure.measurePreserving_sub_left volume p.1).quasiMeasurePreserving.ae hp.symm).mono
          fun r hr ↦ ?_)
      dsimp only at hr ⊢; rw [hr]
    convert hae_prod
  exact hsm.aestronglyMeasurable.congr hae_pair

private lemma stronglyMeasurable_space_slice_conv_mk {d : ℕ} {T : ℝ} {K : Euc d → ℝ}
    (hKc : Continuous K) (g₀ : Euc d × ℝ → ℝ) (hg₀ : StronglyMeasurable g₀) :
    StronglyMeasurable
      (fun p : Euc d × ℝ ↦ ∫ y : Euc d, K y * cylZeroExtWrap T g₀ (p.1 - y, p.2)) := by
  have hker : StronglyMeasurable
      (fun q : (Euc d × ℝ) × Euc d ↦ K q.2 * cylZeroExtWrap T g₀ (q.1.1 - q.2, q.1.2)) := by
    have h1 : Measurable (fun q : (Euc d × ℝ) × Euc d ↦ K q.2) := hKc.measurable.comp measurable_snd
    have h2 : Measurable
        (fun q : (Euc d × ℝ) × Euc d ↦ cylZeroExtWrap T g₀ (q.1.1 - q.2, q.1.2)) := by
      have hpair : Measurable (fun q : (Euc d × ℝ) × Euc d ↦ (wrapUnit (q.1.1 - q.2), q.1.2)) :=
        (measurable_wrapUnit.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).prodMk
          (measurable_snd.comp measurable_fst)
      have heq : (fun q : (Euc d × ℝ) × Euc d ↦ cylZeroExtWrap T g₀ (q.1.1 - q.2, q.1.2)) =
          ((fun a : (Euc d × ℝ) × Euc d ↦ a.1.2) ⁻¹' Set.Ioo 0 T).indicator
            (g₀ ∘ fun q ↦ (wrapUnit (q.1.1 - q.2), q.1.2)) := by
        ext q
        by_cases hq : q.1.2 ∈ Set.Ioo 0 T
        · simp [cylZeroExtWrap, zeroExtIoo_eq_self hq, hq]
        · simp [cylZeroExtWrap_eq_zero_of_notMem g₀ hq, hq]
      rw [heq]
      exact (hg₀.measurable.comp hpair).indicator
        (measurableSet_Ioo.preimage (measurable_snd.comp measurable_fst))
    exact (h1.mul h2).stronglyMeasurable
  exact hker.integral_prod_right'

private lemma aestronglyMeasurable_space_slice_conv {d : ℕ} {T : ℝ} {K : Euc d → ℝ}
    (hKc : Continuous K) {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    AEStronglyMeasurable
      (fun p : Euc d × ℝ ↦ (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y ↦ cylZeroExtWrap T f (y, p.2))) p.1)
      volume := by
  let g₀ := hf.aestronglyMeasurable.mk f
  have hsm := stronglyMeasurable_space_slice_conv_mk (T := T) hKc g₀
    hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae_pair : (fun p : Euc d × ℝ ↦ ∫ y : Euc d, K y * cylZeroExtWrap T g₀ (p.1 - y, p.2))
      =ᵐ[volume] fun p : Euc d × ℝ ↦
      (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y ↦ cylZeroExtWrap T f (y, p.2))) p.1 := by
    have hae_prod : (fun p : Euc d × ℝ ↦
        ∫ y : Euc d, K y * cylZeroExtWrap T g₀ (p.1 - y, p.2)) =ᵐ[
        (volume : Measure (Euc d)).prod (volume : Measure ℝ)] fun p : Euc d × ℝ ↦
        (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y ↦ cylZeroExtWrap T f (y, p.2))) p.1 := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_zeroExtWrap_eq_strongMeasurable_t hf)] with p hp
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine integral_congr_ae
        (((Measure.measurePreserving_sub_left volume p.1).quasiMeasurePreserving.ae hp.symm).mono
          fun y hy ↦ ?_)
      dsimp only at hy ⊢; rw [hy]
    rwa [Measure.volume_eq_prod (Euc d) ℝ]
  exact hsm.aestronglyMeasurable.congr hae_pair

private lemma tensorKernel_conv_integrable_prod {d : ℕ} {K : Euc d → ℝ} {L : ℝ → ℝ}
    {g : Euc d × ℝ → ℝ} (hKc : Continuous K) (hKs : HasCompactSupport K)
    (hLc : Continuous L) (hLs : HasCompactSupport L)
    (hg : LocallyIntegrable g (volume : Measure (Euc d × ℝ))) (x : Euc d) (t : ℝ) :
    Integrable (fun q : Euc d × ℝ ↦ K q.1 * L q.2 * g ((x, t) - q))
      ((volume : Measure (Euc d)).prod (volume : Measure ℝ)) := by
  have := volume_prod_isAddLeftInvariant (d := d)
  have := volume_prod_isNegInvariant (d := d)
  have hex := (hasCompactSupport_tensorKernel hKs hLs).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((hKc.comp continuous_fst).mul (hLc.comp continuous_snd))
    hg (x, t)
  have hint : Integrable (fun q : Euc d × ℝ ↦ K q.1 * L q.2 * g ((x, t) - q)) volume := by
    simpa only [tensorKernel, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hex.integrable
  rwa [Measure.volume_eq_prod (Euc d) ℝ] at hint

private lemma cylTensorMoll_eq_iter_space_time {d : ℕ} {T : ℝ} {K : Euc d → ℝ} {L : ℝ → ℝ}
    (hKc : Continuous K) (hKs : HasCompactSupport K)
    (hLc : Continuous L) (hLs : HasCompactSupport L)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    cylTensorMoll K L T f (x, t) =
      ∫ y : Euc d, K y *
        (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun s ↦ cylZeroExtWrap T f (x - y, s))) t := by
  have hint := tensorKernel_conv_integrable_prod hKc hKs hLc hLs
    (locallyIntegrable_cylZeroExtWrap hf) x t
  rw [cylTensorMoll, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, tensorKernel, smul_eq_mul]
  rw [Measure.volume_eq_prod (Euc d) ℝ, integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    change K y * L s * cylZeroExtWrap T f ((x, t) - (y, s)) = _
    rw [show ((x, t) - (y, s) : Euc d × ℝ) = (x - y, t - s) from rfl]; ring)

private lemma cylTensorMoll_eq_iter_time_space {d : ℕ} {T : ℝ} {K : Euc d → ℝ} {L : ℝ → ℝ}
    (hKc : Continuous K) (hKs : HasCompactSupport K)
    (hLc : Continuous L) (hLs : HasCompactSupport L)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    cylTensorMoll K L T f (x, t) =
      ∫ s : ℝ, L s *
        (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y ↦ cylZeroExtWrap T f (y, t - s))) x := by
  have hint := tensorKernel_conv_integrable_prod hKc hKs hLc hLs
    (locallyIntegrable_cylZeroExtWrap hf) x t
  rw [cylTensorMoll, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, tensorKernel, smul_eq_mul]
  rw [Measure.volume_eq_prod (Euc d) ℝ, integral_prod_symm _ hint]
  refine integral_congr_ae (ae_of_all _ fun s ↦ by
    dsimp only
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    change K y * L s * cylZeroExtWrap T f ((x, t) - (y, s)) = _
    rw [show ((x, t) - (y, s) : Euc d × ℝ) = (x - y, t - s) from rfl]; ring)

private lemma doubleConv_tensor_integrable_prod {d : ℕ} {T : ℝ} {K₁ K₂ : Euc d → ℝ} {L : ℝ → ℝ}
    (hK₁c : Continuous K₁) (hK₁s : HasCompactSupport K₁)
    (hK₂c : Continuous K₂) (hK₂s : HasCompactSupport K₂)
    (hLc : Continuous L) (hLs : HasCompactSupport L)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    Integrable (fun q : Euc d × ℝ ↦
      K₁ q.1 * L q.2 * cylTensorMoll K₂ L T f ((x, t) - q))
      ((volume : Measure (Euc d)).prod (volume : Measure ℝ)) := by
  have := volume_prod_isAddLeftInvariant (d := d)
  have := volume_prod_isNegInvariant (d := d)
  exact tensorKernel_conv_integrable_prod hK₁c hK₁s hLc hLs
    (((hasCompactSupport_tensorKernel hK₂s hLs).continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ((hK₂c.comp continuous_fst).mul (hLc.comp continuous_snd))
      (locallyIntegrable_cylZeroExtWrap hf)).locallyIntegrable
      (μ := (volume : Measure (Euc d × ℝ)))) x t

private lemma doubleConv_tensor_hetero_eq_iterXT {d : ℕ} {T : ℝ} {K₁ K₂ : Euc d → ℝ} {L : ℝ → ℝ}
    (hK₁c : Continuous K₁) (hK₁s : HasCompactSupport K₁)
    (hK₂c : Continuous K₂) (hK₂s : HasCompactSupport K₂)
    (hLc : Continuous L) (hLs : HasCompactSupport L)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    (tensorKernel K₁ L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        cylTensorMoll K₂ L T f) (x, t) =
      (K₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun y ↦ (K₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun z ↦ (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun r ↦ cylZeroExtWrap T f (z, r)))) t)) y)) x := by
  have hint2 := doubleConv_tensor_integrable_prod hK₁c hK₁s hK₂c hK₂s hLc hLs hf x t
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, tensorKernel, smul_eq_mul]
  rw [Measure.volume_eq_prod (Euc d) ℝ, integral_prod _ hint2]
  have houter : (∫ y : Euc d, ∫ s : ℝ,
      K₁ y * L s * cylTensorMoll K₂ L T f ((x, t) - (y, s))) =
      ∫ y : Euc d, K₁ y * ∫ s : ℝ, L s * cylTensorMoll K₂ L T f (x - y, t - s) := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have h1 : (fun s : ℝ ↦ K₁ y * L s * cylTensorMoll K₂ L T f ((x, t) - (y, s))) =
        fun s : ℝ ↦ K₁ y * (L s * cylTensorMoll K₂ L T f (x - y, t - s)) := funext fun s ↦ by
      rw [show ((x, t) - (y, s) : Euc d × ℝ) = (x - y, t - s) from rfl]; ring
    rw [h1, integral_const_mul]
  rw [houter]
  obtain ⟨ML, hML⟩ := hLs.exists_bound_of_continuous hLc
  let B : Euc d → ℝ → ℝ := fun z u ↦
    (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun r ↦ cylZeroExtWrap T f (z, r))) u
  have hinner : ∀ y : Euc d,
      (∫ s : ℝ, L s * cylTensorMoll K₂ L T f (x - y, t - s)) =
        (K₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun z ↦ (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] (B z)) t)) (x - y) := by
    intro y
    have heq_s : ∀ s : ℝ, L s * cylTensorMoll K₂ L T f (x - y, t - s) =
        ∫ y' : Euc d, L s * (K₂ y' * B ((x - y) - y') (t - s)) := fun s ↦ by
      rw [cylTensorMoll_eq_iter_space_time hK₂c hK₂s hLc hLs hf, ← integral_const_mul]
    simp_rw [heq_s]
    have hint_sy' : Integrable (fun q : ℝ × Euc d ↦
        L q.1 * (K₂ q.2 * B ((x - y) - q.2) (t - q.1)))
        ((volume : Measure ℝ).prod (volume : Measure (Euc d))) := by
      have hmp : MeasurePreserving (fun q : ℝ × Euc d ↦ (t - q.1, (x - y) - q.2))
          ((volume : Measure ℝ).prod (volume : Measure (Euc d)))
          ((volume : Measure ℝ).prod (volume : Measure (Euc d))) :=
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) t).prod
          (Measure.measurePreserving_sub_left (volume : Measure (Euc d)) (x - y))
      have hB_asm : AEStronglyMeasurable (fun q : ℝ × Euc d ↦ B ((x - y) - q.2) (t - q.1))
          ((volume : Measure ℝ).prod (volume : Measure (Euc d))) := by
        have hB0 : AEStronglyMeasurable (fun p : ℝ × Euc d ↦ B p.2 p.1)
            ((volume : Measure ℝ).prod (volume : Measure (Euc d))) := by
          have h0 := aestronglyMeasurable_time_slice_conv hLc hf
          rwa [Measure.volume_eq_prod ℝ (Euc d)] at h0
        have hcomp_eq : ((fun p : ℝ × Euc d ↦ B p.2 p.1) ∘
            fun q : ℝ × Euc d ↦ (t - q.1, (x - y) - q.2)) =
            fun q ↦ B ((x - y) - q.2) (t - q.1) := rfl
        rw [← hcomp_eq]
        exact hB0.comp_measurePreserving hmp
      have hasm : AEStronglyMeasurable
          (fun q : ℝ × Euc d ↦ L q.1 * (K₂ q.2 * B ((x - y) - q.2) (t - q.1)))
          ((volume : Measure ℝ).prod (volume : Measure (Euc d))) :=
        (hLc.measurable.comp measurable_fst).aestronglyMeasurable.mul
          ((hK₂c.measurable.comp measurable_snd).aestronglyMeasurable.mul hB_asm)
      have hint_L : Integrable (fun s : ℝ ↦ ‖L s‖) volume :=
        (hLc.integrable_of_hasCompactSupport hLs).norm
      have hint_y' : Integrable (fun y' : Euc d ↦
          ML * ∫ r : ℝ, ‖K₂ y'‖ * ‖cylZeroExtWrap T f ((x - y) - y', r)‖) volume := by
        have hp : Integrable (fun p : Euc d × ℝ ↦
            ‖K₂ p.1‖ * ‖cylZeroExtWrap T f ((x - y) - p.1, p.2)‖)
            ((volume : Measure (Euc d)).prod (volume : Measure ℝ)) := by
          have h0 := integrable_cylZeroExtWrap_mul_x_shift hK₂c hK₂s hf (x - y)
          rwa [Measure.volume_eq_prod (Euc d) ℝ] at h0
        exact hp.integral_prod_left.const_mul ML
      have hae_z : ∀ᵐ q : ℝ × Euc d ∂((volume : Measure ℝ).prod (volume : Measure (Euc d))),
          Integrable (fun r : ℝ ↦ cylZeroExtWrap T f ((x - y) - q.2, r)) volume :=
        Measure.quasiMeasurePreserving_snd.ae
          ((Measure.measurePreserving_sub_left (volume : Measure (Euc d))
            (x - y)).quasiMeasurePreserving.ae (integrable_cylZeroExtWrap_slice_x hf))
      refine (hint_L.mul_prod hint_y').mono' hasm (hae_z.mono fun q hint_z ↦ ?_)
      have hB_bd : ‖B ((x - y) - q.2) (t - q.1)‖ ≤
          ML * ∫ r : ℝ, ‖cylZeroExtWrap T f ((x - y) - q.2, r)‖ := by
        dsimp only [B]
        rw [convolution_def]
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        have hint_sub := hint_z.comp_sub_left (t - q.1)
        have hle := integral_mono
          (hint_sub.bdd_mul hLc.aestronglyMeasurable (ae_of_all _ hML)).norm
          (hint_sub.norm.const_mul ML) fun r ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hML r) (norm_nonneg _)
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun r ↦ ‖cylZeroExtWrap T f ((x - y) - q.2, r)‖) volume (t - q.1)] at hle
        exact (norm_integral_le_integral_norm _).trans hle
      have hleft : ‖L q.1 * (K₂ q.2 * B ((x - y) - q.2) (t - q.1))‖ ≤
          ‖L q.1‖ * (ML * (‖K₂ q.2‖ * ∫ r : ℝ, ‖cylZeroExtWrap T f ((x - y) - q.2, r)‖)) := by
        rw [norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖K₂ q.2‖ * ‖B ((x - y) - q.2) (t - q.1)‖
            ≤ ‖K₂ q.2‖ * (ML * ∫ r : ℝ, ‖cylZeroExtWrap T f ((x - y) - q.2, r)‖) :=
              mul_le_mul_of_nonneg_left hB_bd (norm_nonneg _)
          _ = ML * (‖K₂ q.2‖ * ∫ r : ℝ, ‖cylZeroExtWrap T f ((x - y) - q.2, r)‖) := by ring
      simpa only [integral_const_mul] using hleft
    rw [integral_integral_swap (f := fun s y' ↦ L s * (K₂ y' * B ((x - y) - y') (t - s)))
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Euc d))) hint_sy', convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (ae_of_all _ fun y' ↦ by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun s ↦ mul_left_comm (L s) (K₂ y') _))
  simp_rw [hinner]
  simp only [B, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

private lemma integrableOn_cylZeroExtWrap_compact_ae {d : ℕ} {T : ℝ} {C : Set (Euc d)}
    (hC : IsCompact C) {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    ∀ᵐ u : ℝ ∂volume, IntegrableOn (fun z : Euc d ↦ cylZeroExtWrap T f (z, u)) C volume := by
  have hloc := locallyIntegrable_cylZeroExtWrap hf
  have hcpt : IsCompact (C ×ˢ Set.Icc (0 : ℝ) T) := hC.prod isCompact_Icc
  have hind : Integrable ((C ×ˢ Set.Icc 0 T).indicator
      (cylZeroExtWrap T f)) ((volume : Measure (Euc d)).prod (volume : Measure ℝ)) := by
    have h0 := (integrable_indicator_iff hcpt.measurableSet).mpr
      (hloc.integrableOn_isCompact hcpt)
    rwa [Measure.volume_eq_prod (Euc d) ℝ] at h0
  refine hind.prod_left_ae.mono fun u hu ↦ ?_
  by_cases huI : u ∈ Set.Icc 0 T
  · have heq : (fun z : Euc d ↦ (C ×ˢ Set.Icc 0 T).indicator (cylZeroExtWrap T f) (z, u)) =
        C.indicator (fun z ↦ cylZeroExtWrap T f (z, u)) := by
      ext z; by_cases hz : z ∈ C <;> simp [Set.indicator, hz, huI]
    rw [heq, integrable_indicator_iff hC.measurableSet] at hu
    exact hu
  · have hu0 : ∀ z, cylZeroExtWrap T f (z, u) = 0 := fun z ↦
      cylZeroExtWrap_eq_zero_of_notMem f fun h ↦ huI (Set.Ioo_subset_Icc_self h)
    simp only [hu0, IntegrableOn]
    exact integrable_zero _ _ _

private lemma norm_conv_cylZeroExtWrap_le {d : ℕ} {T M₂ : ℝ} {K₂ : Euc d → ℝ}
    (hK₂c : Continuous K₂) (hM₂0 : 0 ≤ M₂) (hM₂ : ∀ y, ‖K₂ y‖ ≤ M₂)
    {w : Euc d × ℝ → ℝ} {z₀ : Euc d} {r : ℝ} (C₁ : Set (Euc d)) (hC₁ : IsCompact C₁)
    (hC_sub : ∀ y₂ ∈ tsupport K₂, z₀ - y₂ ∈ C₁)
    (hrC : IntegrableOn (fun z : Euc d ↦ cylZeroExtWrap T w (z, r)) C₁ volume) :
    ‖(K₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun z ↦ cylZeroExtWrap T w (z, r))) z₀‖ ≤
      M₂ * ∫ z in C₁, ‖cylZeroExtWrap T w (z, r)‖ := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub_int : Integrable (fun y₂ : Euc d ↦
      C₁.indicator (fun z ↦ ‖cylZeroExtWrap T w (z, r)‖) (z₀ - y₂)) volume :=
    ((integrable_indicator_iff hC₁.measurableSet).mpr hrC.norm).comp_sub_left z₀
  have hpt : ∀ y₂ : Euc d, ‖K₂ y₂ * cylZeroExtWrap T w (z₀ - y₂, r)‖ ≤
      M₂ * C₁.indicator (fun z ↦ ‖cylZeroExtWrap T w (z, r)‖) (z₀ - y₂) := fun y₂ ↦ by
    by_cases hy₂ : y₂ ∈ tsupport K₂
    · rw [Set.indicator_of_mem (hC_sub y₂ hy₂), norm_mul]
      exact mul_le_mul_of_nonneg_right (hM₂ y₂) (norm_nonneg _)
    · simp only [image_eq_zero_of_notMem_tsupport hy₂, zero_mul, norm_zero]
      exact mul_nonneg hM₂0 (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
  have hint_K : Integrable (fun y₂ : Euc d ↦ K₂ y₂ * cylZeroExtWrap T w (z₀ - y₂, r)) volume := by
    rw [show (fun y₂ : Euc d ↦ K₂ y₂ * cylZeroExtWrap T w (z₀ - y₂, r)) = fun y₂ ↦
        K₂ y₂ * C₁.indicator (fun z ↦ cylZeroExtWrap T w (z, r)) (z₀ - y₂) from funext fun y₂ ↦ by
      by_cases hy₂ : y₂ ∈ tsupport K₂
      · rw [Set.indicator_of_mem (hC_sub y₂ hy₂)]
      · simp [image_eq_zero_of_notMem_tsupport hy₂]]
    exact ((integrable_indicator_iff hC₁.measurableSet).mpr hrC).comp_sub_left z₀
      |>.bdd_mul hK₂c.aestronglyMeasurable (ae_of_all _ hM₂)
  have hle := integral_mono hint_K.norm (hsub_int.const_mul M₂) hpt
  rw [integral_const_mul, integral_sub_left_eq_self
    (C₁.indicator (fun z ↦ ‖cylZeroExtWrap T w (z, r)‖)) volume z₀,
    integral_indicator hC₁.measurableSet] at hle
  exact (norm_integral_le_integral_norm _).trans hle

private lemma doubleConv_tensor_hetero_eq_iterTX {d : ℕ} {T : ℝ} {K₁ K₂ : Euc d → ℝ} {L : ℝ → ℝ}
    (hK₁c : Continuous K₁) (hK₁s : HasCompactSupport K₁)
    (hK₂c : Continuous K₂) (hK₂s : HasCompactSupport K₂)
    (hLc : Continuous L) (hLs : HasCompactSupport L)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    (tensorKernel K₁ L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        cylTensorMoll K₂ L T f) (x, t) =
      (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun s ↦ (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun r ↦ (K₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            (K₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
              (fun z ↦ cylZeroExtWrap T f (z, r)))) x)) s)) t := by
  have hint2 := doubleConv_tensor_integrable_prod hK₁c hK₁s hK₂c hK₂s hLc hLs hf x t
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, tensorKernel, smul_eq_mul]
  rw [Measure.volume_eq_prod (Euc d) ℝ, integral_prod_symm _ hint2]
  have houter : (∫ s : ℝ, ∫ y : Euc d,
      K₁ y * L s * cylTensorMoll K₂ L T f ((x, t) - (y, s))) =
      ∫ s : ℝ, L s * ∫ y : Euc d, K₁ y * cylTensorMoll K₂ L T f (x - y, t - s) := by
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    have h1 : (fun y : Euc d ↦ K₁ y * L s * cylTensorMoll K₂ L T f ((x, t) - (y, s))) =
        fun y : Euc d ↦ L s * (K₁ y * cylTensorMoll K₂ L T f (x - y, t - s)) := funext fun y ↦ by
      rw [show ((x, t) - (y, s) : Euc d × ℝ) = (x - y, t - s) from rfl]; ring
    rw [h1, integral_const_mul]
  rw [houter]
  obtain ⟨MK₂, hMK₂⟩ := hK₂s.exists_bound_of_continuous hK₂c
  have hMK₂0 : 0 ≤ MK₂ := (norm_nonneg (K₂ 0)).trans (hMK₂ 0)
  let C₁ : Set (Euc d) :=
    (fun q : Euc d × Euc d ↦ x - q.1 - q.2) '' (tsupport K₁ ×ˢ tsupport K₂)
  have hC₁ : IsCompact C₁ := (hK₁s.isCompact.prod hK₂s.isCompact).image
    ((continuous_const.sub continuous_fst).sub continuous_snd)
  let A : Euc d → ℝ → ℝ := fun z u ↦
    (K₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y' ↦ cylZeroExtWrap T f (y', u))) z
  have hinner : ∀ s : ℝ,
      (∫ y : Euc d, K₁ y * cylTensorMoll K₂ L T f (x - y, t - s)) =
        (L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun r ↦ (K₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun z ↦ A z r)) x)) (t - s) := by
    intro s
    have heq_y : ∀ y : Euc d, K₁ y * cylTensorMoll K₂ L T f (x - y, t - s) =
        ∫ r : ℝ, K₁ y * (L r * A (x - y) ((t - s) - r)) := fun y ↦ by
      rw [cylTensorMoll_eq_iter_time_space hK₂c hK₂s hLc hLs hf, ← integral_const_mul]
    simp_rw [heq_y]
    have hint_yr : Integrable (fun q : Euc d × ℝ ↦
        K₁ q.1 * (L q.2 * A (x - q.1) ((t - s) - q.2)))
        ((volume : Measure (Euc d)).prod (volume : Measure ℝ)) := by
      have hmp : MeasurePreserving (fun q : Euc d × ℝ ↦ (x - q.1, (t - s) - q.2))
          ((volume : Measure (Euc d)).prod (volume : Measure ℝ))
          ((volume : Measure (Euc d)).prod (volume : Measure ℝ)) :=
        (Measure.measurePreserving_sub_left (volume : Measure (Euc d)) x).prod
          (Measure.measurePreserving_sub_left (volume : Measure ℝ) (t - s))
      have hA_asm : AEStronglyMeasurable (fun q : Euc d × ℝ ↦ A (x - q.1) ((t - s) - q.2))
          ((volume : Measure (Euc d)).prod (volume : Measure ℝ)) := by
        have hA0 : AEStronglyMeasurable (fun p : Euc d × ℝ ↦ A p.1 p.2)
            ((volume : Measure (Euc d)).prod (volume : Measure ℝ)) := by
          have h0 := aestronglyMeasurable_space_slice_conv hK₂c hf
          rwa [Measure.volume_eq_prod (Euc d) ℝ] at h0
        have hcomp_eq : ((fun p : Euc d × ℝ ↦ A p.1 p.2) ∘
            fun q : Euc d × ℝ ↦ (x - q.1, (t - s) - q.2)) =
            fun q ↦ A (x - q.1) ((t - s) - q.2) := rfl
        rw [← hcomp_eq]
        exact hA0.comp_measurePreserving hmp
      have hasm : AEStronglyMeasurable
          (fun q : Euc d × ℝ ↦ K₁ q.1 * (L q.2 * A (x - q.1) ((t - s) - q.2)))
          ((volume : Measure (Euc d)).prod (volume : Measure ℝ)) :=
        (hK₁c.measurable.comp measurable_fst).aestronglyMeasurable.mul
          ((hLc.measurable.comp measurable_snd).aestronglyMeasurable.mul hA_asm)
      have hint_K₁ : Integrable (fun y : Euc d ↦ ‖K₁ y‖) volume :=
        (hK₁c.integrable_of_hasCompactSupport hK₁s).norm
      have hint_C₁ := integrable_cylZeroExtWrap_compactSet_mul hC₁ hf
      have hint_r : Integrable (fun r : ℝ ↦
          MK₂ * (‖L r‖ * ∫ z in C₁, ‖cylZeroExtWrap T f (z, (t - s) - r)‖)) volume := by
        have hshift := hint_C₁.comp_sub_left (t - s)
        rcases hLs.exists_bound_of_continuous hLc with ⟨ML, hML⟩
        exact ((hshift.bdd_mul hLc.norm.aestronglyMeasurable (ae_of_all _ fun r ↦ by
          simpa using hML r))).const_mul MK₂
      have hint_C₁_ae := integrableOn_cylZeroExtWrap_compact_ae hC₁ hf
      have hae_u : ∀ᵐ q : Euc d × ℝ ∂((volume : Measure (Euc d)).prod (volume : Measure ℝ)),
          IntegrableOn (fun z : Euc d ↦ cylZeroExtWrap T f (z, (t - s) - q.2)) C₁ volume :=
        Measure.quasiMeasurePreserving_snd.ae
          ((Measure.measurePreserving_sub_left (volume : Measure ℝ)
            (t - s)).quasiMeasurePreserving.ae hint_C₁_ae)
      refine (hint_K₁.mul_prod hint_r).mono' hasm (hae_u.mono fun q hqC ↦ ?_)
      by_cases hy : q.1 ∈ tsupport K₁
      · have hA_bd := norm_conv_cylZeroExtWrap_le (z₀ := x - q.1) hK₂c hMK₂0 hMK₂ C₁ hC₁
          (fun y' hy' ↦ ⟨(q.1, y'), ⟨hy, hy'⟩, rfl⟩) hqC
        rw [norm_mul, norm_mul]
        calc ‖K₁ q.1‖ * (‖L q.2‖ * ‖A (x - q.1) ((t - s) - q.2)‖)
            ≤ ‖K₁ q.1‖ *
                (‖L q.2‖ * (MK₂ * ∫ z in C₁, ‖cylZeroExtWrap T f (z, (t - s) - q.2)‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hA_bd (norm_nonneg _)) (norm_nonneg _)
          _ = ‖K₁ q.1‖ *
                (MK₂ * (‖L q.2‖ * ∫ z in C₁, ‖cylZeroExtWrap T f (z, (t - s) - q.2)‖)) := by ring
      · simp [image_eq_zero_of_notMem_tsupport hy]
    rw [integral_integral_swap (f := fun y r ↦ K₁ y * (L r * A (x - y) ((t - s) - r)))
      (μ := (volume : Measure (Euc d))) (ν := (volume : Measure ℝ)) hint_yr, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    dsimp only [A]
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  simp_rw [hinner]
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, A]

private lemma partialDeriv_convolution_left_euc {d : ℕ} {K g : Euc d → ℝ}
    (hKc : HasCompactSupport K) (hKs : ContDiff ℝ 1 K) (hg : LocallyIntegrable g volume)
    (i : Fin d) (x : Euc d) :
    partialDeriv i (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
      (partialDeriv i K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  have hder := hKc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hKs hg x
  rw [partialDeriv, hder.fderiv]
  change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))
      ((fderiv ℝ K ⋆[ContinuousLinearMap.precompL (Euc d) (ContinuousLinearMap.lsmul ℝ ℝ),
        volume] g) x) = _
  rw [convolution_def, convolution_def]
  have hex := (hKc.fderiv ℝ).convolutionExists_left
    (ContinuousLinearMap.precompL (Euc d) (ContinuousLinearMap.lsmul ℝ ℝ))
    (hKs.continuous_fderiv one_ne_zero) hg x
  have heval := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) hex.integrable
  rw [← heval]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, partialDeriv, mul_comm]

private lemma cylTensorMoll_double_partialDeriv_x {d : ℕ} {T : ℝ} {K₁ K₂ : Euc d → ℝ} {L : ℝ → ℝ}
    (hK₁c : HasCompactSupport K₁) (hK₁s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K₁)
    (hK₂c : HasCompactSupport K₂) (hK₂s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K₂)
    (hLc : HasCompactSupport L) (hLs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) L)
    {f : Euc d × ℝ → ℝ} (hf : Integrable f (cylinderMeasure d T))
    (i : Fin d) (x : Euc d) (t : ℝ) :
    partialDeriv i (fun y ↦
        (tensorKernel K₁ L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] cylTensorMoll K₂ L T f)
          (y, t)) x =
      (tensorKernel (partialDeriv i K₁) L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        cylTensorMoll K₂ L T f) (x, t) := by
  have := volume_prod_isAddLeftInvariant (d := d)
  have := volume_prod_isNegInvariant (d := d)
  have h1 := isCylinderContDiff_cylTensorMoll hK₂c hK₂s hLc hLs hf
  have h1loc : LocallyIntegrable (cylTensorMoll K₂ L T f) (volume : Measure (Euc d × ℝ)) :=
    h1.1.continuous.locallyIntegrable (μ := (volume : Measure (Euc d × ℝ)))
  have hcsKer := hasCompactSupport_tensorKernel hK₁c hLc
  have hcontKer : ContDiff ℝ 1 (tensorKernel K₁ L) :=
    (contDiff_tensorKernel hK₁s hLs).of_le (WithTop.coe_le_coe.mpr le_top)
  have hder := hcsKer.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hcontKer
    h1loc (x, t)
  have hslice : HasFDerivAt (fun y : Euc d ↦ (y, t))
      ((ContinuousLinearMap.id ℝ (Euc d)).prod (0 : Euc d →L[ℝ] ℝ)) x :=
    hasFDerivAt_id x |>.prodMk (hasFDerivAt_const _ _)
  have hcomp := hder.comp x hslice
  have hcomp_eq : (fun y : Euc d ↦ (tensorKernel K₁ L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      cylTensorMoll K₂ L T f) (y, t)) =
      (tensorKernel K₁ L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] cylTensorMoll K₂ L T f) ∘
        fun y : Euc d ↦ (y, t) := rfl
  rw [partialDeriv, hcomp_eq, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))
      ((fderiv ℝ (tensorKernel K₁ L) ⋆[ContinuousLinearMap.precompL (Euc d × ℝ)
        (ContinuousLinearMap.lsmul ℝ ℝ), volume] cylTensorMoll K₂ L T f) (x, t)) = _
  rw [convolution_def, convolution_def]
  have hex_fderiv := (hcsKer.fderiv ℝ).convolutionExists_left
    (ContinuousLinearMap.precompL (Euc d × ℝ) (ContinuousLinearMap.lsmul ℝ ℝ))
    (hcontKer.continuous_fderiv one_ne_zero) h1loc (x, t)
  have heval := ContinuousLinearMap.integral_comp_comm
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)))
    hex_fderiv.integrable
  rw [← heval]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  have hfK : HasFDerivAt (fun p : Euc d × ℝ ↦ K₁ p.1)
      ((fderiv ℝ K₁ q.1).comp (ContinuousLinearMap.fst ℝ (Euc d) ℝ)) q :=
    (hK₁s.differentiable (by simp)).differentiableAt.hasFDerivAt.comp q hasFDerivAt_fst
  have hfL : HasFDerivAt (fun p : Euc d × ℝ ↦ L p.2)
      ((fderiv ℝ L q.2).comp (ContinuousLinearMap.snd ℝ (Euc d) ℝ)) q :=
    (hLs.differentiable (by simp)).differentiableAt.hasFDerivAt.comp q hasFDerivAt_snd
  have hfd : fderiv ℝ (tensorKernel K₁ L) q (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) =
      tensorKernel (partialDeriv i K₁) L q := by
    have hmul : HasFDerivAt (fun p : Euc d × ℝ ↦ K₁ p.1 * L p.2)
        (K₁ q.1 • ((fderiv ℝ L q.2).comp (ContinuousLinearMap.snd ℝ (Euc d) ℝ)) +
          L q.2 • ((fderiv ℝ K₁ q.1).comp (ContinuousLinearMap.fst ℝ (Euc d) ℝ))) q :=
      hfK.mul hfL
    rw [show tensorKernel K₁ L = fun p : Euc d × ℝ ↦ K₁ p.1 * L p.2 from rfl, hmul.fderiv]
    simp [tensorKernel, partialDeriv, mul_comm]
  rw [hfd, mul_comm]

private lemma hasCompactSupport_partialDeriv_of_contDiff {d : ℕ} {K : Euc d → ℝ}
    (hKc : HasCompactSupport K) (i : Fin d) :
    HasCompactSupport (partialDeriv i K) := by
  refine HasCompactSupport.of_support_subset_isCompact hKc.isCompact fun y hy ↦ ?_
  rw [Function.mem_support] at hy; by_contra hnot
  exact hy (by
    simp [partialDeriv, image_eq_zero_of_notMem_tsupport fun h ↦ hnot (tsupport_fderiv_subset ℝ h)])

private lemma contDiff_partialDeriv_top {d : ℕ} {K : Euc d → ℝ}
    (hKs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K) (i : Fin d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialDeriv i K) :=
  (hKs.fderiv_right (by simp)).clm_apply contDiff_const

end TensorSpaceTimeMollifiers

/-! ### 2. Evolutionary Doubly Mollified Perturbations `(η̄^{ρ,δ}, v̄^{ρ,δ})` -/

section EvolutionaryDoubleMollifiers

/-- Forward double time mollification `η̄^ρ = ψ_ρ *_t ψ_ρ *_t z̄`. -/
@[expose] def cylEtaRho {d : ℕ} (T ρ : ℝ) (z : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ fwdTimeMoll ρ (fwdTimeMoll ρ (zeroExtIoo T (fun s ↦ z (p.1, s)))) p.2

/-- Backward double time mollification `v̄^ρ = φ_ρ *_t φ_ρ *_t w̄`. -/
@[expose] def cylVRho {d : ℕ} (T ρ : ℝ) (w : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T (fun s ↦ w (p.1, s)))) p.2

/-- Backward double time mollification of weak spatial gradient `∇_x w̄`. -/
@[expose] def cylGradVRho {d : ℕ} (T ρ : ℝ) (w : Euc d × ℝ → ℝ) : Euc d × ℝ → Euc d :=
  fun p ↦ bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T (fun s ↦ cylWeakGrad T w (p.1, s)))) p.2

/-- Time derivative `∂_t η̄^ρ` (`deriv` of forward double time mollification). -/
@[expose] def cylDtEtaRho {d : ℕ} (T ρ : ℝ) (z : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ deriv (fwdTimeMoll ρ (fwdTimeMoll ρ (zeroExtIoo T (fun s ↦ z (p.1, s))))) p.2

/-- Time derivative `∂_t v̄^ρ` (`deriv` of backward double time mollification). -/
@[expose] def cylDtVRho {d : ℕ} (T ρ : ℝ) (w : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ deriv (bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T (fun s ↦ w (p.1, s))))) p.2

/-- Coefficient-adapted space-time mollification `η̄^{ρ,δ} = a⁻¹ K_δ(a η̄^ρ)`. -/
@[expose] def cylEtaRhoDelta {d : ℕ} (T : ℝ) (a : Euc d → ℝ) (ρ δ : ℝ) (hδ : 0 < δ)
    (z : Euc d × ℝ → ℝ) : Euc d × ℝ → ℝ :=
  fun p ↦ adaptedEta a δ hδ (fun y ↦ cylEtaRho T ρ z (y, p.2)) p.1

/-- Space-time mollified value perturbation `v̄^{ρ,δ} = K_δ v̄^ρ`. -/
@[expose] def cylVRhoDelta {d : ℕ} (T ρ δ : ℝ) (hδ : 0 < δ) (w : Euc d × ℝ → ℝ) :
    Euc d × ℝ → ℝ :=
  fun p ↦ adaptedV δ hδ (fun y ↦ cylVRho T ρ w (y, p.2)) p.1

private lemma periodicMollify_comp_wrapUnit_eq {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ℝ} (hδ : 0 < δ) (g : Euc d → F) :
    periodicMollify δ hδ g ∘ wrapUnit = periodicMollify δ hδ g :=
  (isUnitPeriodic_periodicMollify hδ g).comp_wrapUnit

private lemma spatialConv_comp_wrapUnit {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (g : Euc d → ℝ) :
    (spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g ∘ wrapUnit)) =
      (periodicMollify δ hδ g) ∘ wrapUnit := by
  ext y
  rw [← periodicMollify_eq_convolution]
  exact (congrFun (periodicMollify_comp_wrapUnit_eq hδ g) y).symm

private lemma const_mul_fwdTimeMoll (c ρ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    c * fwdTimeMoll ρ g t = fwdTimeMoll ρ (fun s ↦ c * g s) t := by
  rw [fwdTimeMoll_eq_convolution, fwdTimeMoll_eq_convolution, convolution_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)

private lemma cylVRhoDelta_eq_double_cylTensorMoll {d : ℕ} {T ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) {w : Euc d × ℝ → ℝ}
    (hw : Integrable w (cylinderMeasure d T)) :
    cylVRhoDelta T ρ δ hδ w =
      tensorKernel (spatialMollKernel d δ hδ) (bwdTimeKernel ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] cylTensorMoll (spatialMollKernel d δ hδ) (bwdTimeKernel ρ) T w := by
  ext ⟨x, t⟩
  rw [doubleConv_tensor_hetero_eq_iterXT (contDiff_spatialMollKernel hδ).continuous
    (hasCompactSupport_spatialMollKernel hδ) (contDiff_spatialMollKernel hδ).continuous
    (hasCompactSupport_spatialMollKernel hδ) (contDiff_bwdTimeKernel ρ).continuous
    (hasCompactSupport_bwdTimeKernel hρ) hw x t]
  dsimp only [cylVRhoDelta]
  rw [adaptedV_eq, doublePeriodicMollify_eq]
  have hinner : (fun z ↦
      (bwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (bwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun r ↦ cylZeroExtWrap T w (z, r)))) t) =
      (fun y ↦ cylVRho T ρ w (y, t)) ∘ wrapUnit := by
    ext z; dsimp only [Function.comp_def, cylVRho]
    rw [bwdTimeMoll_eq_convolution, bwdTimeMoll_eq_convolution]; rfl
  have hwrap1 : (fun y ↦ (spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ((fun y₁ ↦ cylVRho T ρ w (y₁, t)) ∘ wrapUnit)) y) =
      (periodicMollify δ hδ (fun y₁ ↦ cylVRho T ρ w (y₁, t))) ∘ wrapUnit :=
    spatialConv_comp_wrapUnit hδ _
  rw [hinner, hwrap1, ← periodicMollify_eq_convolution]

private lemma mul_cylEtaRhoDelta_eq_double_cylTensorMoll {d : ℕ} {T : ℝ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) {z : Euc d × ℝ → ℝ} (hz : Integrable z (cylinderMeasure d T)) :
    (fun p : Euc d × ℝ ↦ a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) =
      tensorKernel (spatialMollKernel d δ hδ) (fwdTimeKernel ρ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
        volume] cylTensorMoll (spatialMollKernel d δ hδ) (fwdTimeKernel ρ) T
          (fun p ↦ a p.1 * z p) := by
  obtain ⟨M, _, hM⟩ := exists_upper_bound_of_periodicContDiff (ha.of_le bot_le)
  have haz : Integrable (fun p ↦ a p.1 * z p) (cylinderMeasure d T) :=
    hz.bdd_mul (ha.1.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hM p.1)
  ext ⟨x, t⟩
  rw [doubleConv_tensor_hetero_eq_iterXT (contDiff_spatialMollKernel hδ).continuous
    (hasCompactSupport_spatialMollKernel hδ) (contDiff_spatialMollKernel hδ).continuous
    (hasCompactSupport_spatialMollKernel hδ) (contDiff_fwdTimeKernel ρ).continuous
    (hasCompactSupport_fwdTimeKernel hρ) haz x t]
  dsimp only [cylEtaRhoDelta]
  rw [adaptedEta_eq, doublePeriodicMollify_eq]
  dsimp only
  rw [mul_inv_cancel_left₀ (ha_pos x).ne']
  have hper : ∀ y : Euc d, a (wrapUnit y) = a y := fun y ↦ congrFun ha.2.comp_wrapUnit y
  have hinner : (fun u ↦
      (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fwdTimeKernel ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun r ↦ cylZeroExtWrap T (fun p ↦ a p.1 * z p) (u, r)))) t) =
      (fun y ↦ a y * cylEtaRho T ρ z (y, t)) ∘ wrapUnit := by
    ext u
    simp_rw [← fwdTimeMoll_eq_convolution]
    dsimp only [Function.comp_def, cylEtaRho]
    have hfun : (fun r ↦ cylZeroExtWrap T (fun p ↦ a p.1 * z p) (u, r)) =
        fun r ↦ a u * zeroExtIoo T (fun s ↦ z (wrapUnit u, s)) r := by
      ext s; by_cases hs : s ∈ Set.Ioo 0 T <;>
        simp [cylZeroExtWrap, hs, zeroExtIoo_eq_self, zeroExtIoo_eq_zero, hper]
    have h1 : fwdTimeMoll ρ (fun r ↦ a u * zeroExtIoo T (fun s ↦ z (wrapUnit u, s)) r) =
        fun r ↦ a u * fwdTimeMoll ρ (zeroExtIoo T (fun s ↦ z (wrapUnit u, s))) r :=
      funext fun r ↦ (const_mul_fwdTimeMoll _ _ _ _).symm
    rw [hfun, h1, hper u]
    exact (const_mul_fwdTimeMoll _ _ _ _).symm
  have hwrap1 : (fun y ↦ (spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ((fun y₁ ↦ a y₁ * cylEtaRho T ρ z (y₁, t)) ∘ wrapUnit)) y) =
      (periodicMollify δ hδ (fun y₁ ↦ a y₁ * cylEtaRho T ρ z (y₁, t))) ∘ wrapUnit :=
    spatialConv_comp_wrapUnit hδ _
  rw [hinner, hwrap1, ← periodicMollify_eq_convolution]

theorem isCylinderContDiff_cylVRhoDelta {d : ℕ} {T ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {w : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T)) :
    IsCylinderContDiff T ((⊤ : ℕ∞) : WithTop ℕ∞) (cylVRhoDelta T ρ δ hδ w) := by
  rw [cylVRhoDelta_eq_double_cylTensorMoll hρ hδ hw]
  exact isCylinderContDiff_double_cylTensorMoll (hasCompactSupport_spatialMollKernel hδ)
    (contDiff_spatialMollKernel hδ) (hasCompactSupport_bwdTimeKernel hρ)
    (contDiff_bwdTimeKernel ρ) hw

theorem isCylinderContDiff_cylEtaRhoDelta {d : ℕ} {T : ℝ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) {z : Euc d × ℝ → ℝ} (hz : Integrable z (cylinderMeasure d T)) :
    IsCylinderContDiff T 2 (cylEtaRhoDelta T a ρ δ hδ z) := by
  obtain ⟨M, _, hM⟩ := exists_upper_bound_of_periodicContDiff (ha.of_le bot_le)
  have haz : Integrable (fun p ↦ a p.1 * z p) (cylinderMeasure d T) :=
    hz.bdd_mul (ha.1.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hM p.1)
  have hprod := isCylinderContDiff_double_cylTensorMoll (hasCompactSupport_spatialMollKernel hδ)
    (contDiff_spatialMollKernel hδ) (hasCompactSupport_fwdTimeKernel hρ)
    (contDiff_fwdTimeKernel ρ) haz
  rw [← mul_cylEtaRhoDelta_eq_double_cylTensorMoll ha ha_pos hρ hδ hz] at hprod
  have ha_inv : IsCylinderContDiff T 2 (fun p : Euc d × ℝ ↦ (a p.1)⁻¹) :=
    ⟨(ha.1.comp contDiff_fst).inv fun p ↦ (ha_pos p.1).ne',
      fun x t k ↦ by dsimp only; rw [ha.2 x k]⟩
  have heq : cylEtaRhoDelta T a ρ δ hδ z =
      fun p : Euc d × ℝ ↦ (a p.1)⁻¹ * (a p.1 * cylEtaRhoDelta T a ρ δ hδ z p) :=
    funext fun p ↦ (inv_mul_cancel_left₀ (ha_pos p.1).ne' _).symm
  rw [heq]
  exact ha_inv.mul (hprod.of_le (WithTop.coe_le_coe.mpr le_top))

/-- Iterated temporal-then-spatial representation of `cylVRhoDelta`. -/
theorem cylVRhoDelta_eq_iterTX {d : ℕ} {T ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {w : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    cylVRhoDelta T ρ δ hδ w (x, t) =
      bwdTimeMoll ρ (bwdTimeMoll ρ
        (zeroExtIoo T (fun s ↦ adaptedV δ hδ (fun y ↦ w (y, s)) x))) t := by
  rw [cylVRhoDelta_eq_double_cylTensorMoll hρ hδ hw,
    doubleConv_tensor_hetero_eq_iterTX (contDiff_spatialMollKernel hδ).continuous
      (hasCompactSupport_spatialMollKernel hδ) (contDiff_spatialMollKernel hδ).continuous
      (hasCompactSupport_spatialMollKernel hδ) (contDiff_bwdTimeKernel ρ).continuous
      (hasCompactSupport_bwdTimeKernel hρ) hw x t]
  rw [← bwdTimeMoll_eq_convolution, ← bwdTimeMoll_eq_convolution]
  refine congr_arg (fun g ↦ bwdTimeMoll ρ (bwdTimeMoll ρ g) t) ?_
  ext r
  by_cases hr : r ∈ Set.Ioo 0 T
  · rw [zeroExtIoo_eq_self hr, adaptedV_eq, doublePeriodicMollify_eq,
      periodicMollify_eq_convolution,
      show (fun z ↦ cylZeroExtWrap T w (z, r)) = (fun y ↦ w (y, r)) ∘ wrapUnit from
        funext fun z ↦ by simp [cylZeroExtWrap, zeroExtIoo_eq_self hr],
      spatialConv_comp_wrapUnit hδ]
  · simp [zeroExtIoo_eq_zero hr, cylZeroExtWrap_eq_zero_of_notMem w hr, convolution_def]

/-- Iterated temporal-then-spatial representation of `a * cylEtaRhoDelta`. -/
theorem mul_cylEtaRhoDelta_eq_iterTX {d : ℕ} {T : ℝ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) {z : Euc d × ℝ → ℝ} (hz : Integrable z (cylinderMeasure d T))
    (x : Euc d) (t : ℝ) :
    a x * cylEtaRhoDelta T a ρ δ hδ z (x, t) =
      fwdTimeMoll ρ (fwdTimeMoll ρ
        (zeroExtIoo T (fun s ↦ doublePeriodicMollify δ hδ (fun y ↦ a y * z (y, s)) x))) t := by
  obtain ⟨M, _, hM⟩ := exists_upper_bound_of_periodicContDiff (ha.of_le bot_le)
  have haz : Integrable (fun p ↦ a p.1 * z p) (cylinderMeasure d T) :=
    hz.bdd_mul (ha.1.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hM p.1)
  have h1 := congrFun (mul_cylEtaRhoDelta_eq_double_cylTensorMoll ha ha_pos hρ hδ hz) (x, t)
  dsimp only at h1
  rw [h1, doubleConv_tensor_hetero_eq_iterTX (contDiff_spatialMollKernel hδ).continuous
    (hasCompactSupport_spatialMollKernel hδ) (contDiff_spatialMollKernel hδ).continuous
    (hasCompactSupport_spatialMollKernel hδ) (contDiff_fwdTimeKernel ρ).continuous
    (hasCompactSupport_fwdTimeKernel hρ) haz x t]
  rw [← fwdTimeMoll_eq_convolution, ← fwdTimeMoll_eq_convolution]
  refine congr_arg (fun g ↦ fwdTimeMoll ρ (fwdTimeMoll ρ g) t) ?_
  ext r
  by_cases hr : r ∈ Set.Ioo 0 T
  · rw [zeroExtIoo_eq_self hr, doublePeriodicMollify_eq, periodicMollify_eq_convolution]
    have hper : ∀ y : Euc d, a (wrapUnit y) = a y := fun y ↦ congrFun ha.2.comp_wrapUnit y
    rw [show (fun u ↦ cylZeroExtWrap T (fun p ↦ a p.1 * z p) (u, r)) =
        (fun y ↦ a y * z (y, r)) ∘ wrapUnit from
          funext fun u ↦ by simp [cylZeroExtWrap, zeroExtIoo_eq_self hr, hper],
      spatialConv_comp_wrapUnit hδ]
  · simp [zeroExtIoo_eq_zero hr, cylZeroExtWrap_eq_zero_of_notMem _ hr, convolution_def]

theorem cylEtaRhoDelta_eq_zero_of_le_zero {d : ℕ} {T : ℝ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) {z : Euc d × ℝ → ℝ} (hz : Integrable z (cylinderMeasure d T))
    (x : Euc d) {t : ℝ} (ht : t ≤ 0) :
    cylEtaRhoDelta T a ρ δ hδ z (x, t) = 0 := by
  have hmul : a x * cylEtaRhoDelta T a ρ δ hδ z (x, t) = 0 := by
    rw [mul_cylEtaRhoDelta_eq_iterTX ha ha_pos hρ hδ hz x t]
    exact fwdTimeMoll_double_zeroExtIoo_eq_zero_of_le_zero hρ _ ht
  exact (mul_eq_zero.mp hmul).resolve_left (ha_pos x).ne'

theorem cylVRhoDelta_eq_zero_of_ge {d : ℕ} {T ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {w : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T))
    (x : Euc d) {t : ℝ} (ht : T ≤ t) :
    cylVRhoDelta T ρ δ hδ w (x, t) = 0 := by
  rw [cylVRhoDelta_eq_iterTX hρ hδ hw x t]
  exact bwdTimeMoll_double_zeroExtIoo_eq_zero_of_ge hρ _ ht

theorem cylTimeDeriv_cylVRhoDelta {d : ℕ} {T ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {w : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    cylTimeDeriv (cylVRhoDelta T ρ δ hδ w) (x, t) =
      deriv (bwdTimeMoll ρ (bwdTimeMoll ρ
        (zeroExtIoo T (fun s ↦ adaptedV δ hδ (fun y ↦ w (y, s)) x)))) t := by
  rw [cylTimeDeriv]; congr 1
  exact funext (cylVRhoDelta_eq_iterTX hρ hδ hw x)

theorem cylTimeDeriv_cylEtaRhoDelta {d : ℕ} {T : ℝ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff 2 a) (ha_pos : ∀ x, 0 < a x) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) {z : Euc d × ℝ → ℝ} (hz : Integrable z (cylinderMeasure d T))
    (x : Euc d) (t : ℝ) :
    cylTimeDeriv (cylEtaRhoDelta T a ρ δ hδ z) (x, t) =
      (a x)⁻¹ * deriv (fwdTimeMoll ρ (fwdTimeMoll ρ
        (zeroExtIoo T (fun s ↦ doublePeriodicMollify δ hδ (fun y ↦ a y * z (y, s)) x)))) t := by
  rw [cylTimeDeriv]
  have heq : (fun s : ℝ ↦ cylEtaRhoDelta T a ρ δ hδ z (x, s)) = fun s ↦
      (a x)⁻¹ * fwdTimeMoll ρ (fwdTimeMoll ρ
        (zeroExtIoo T (fun r ↦ doublePeriodicMollify δ hδ (fun y ↦ a y * z (y, r)) x))) s := by
    ext s
    rw [← mul_cylEtaRhoDelta_eq_iterTX ha ha_pos hρ hδ hz x s, inv_mul_cancel_left₀ (ha_pos x).ne']
  rw [heq, deriv_const_mul_field]

private lemma partialDeriv_doublePeriodicMollify_x {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : Euc d → ℝ} (hg : Integrable g (torusMeasure d)) (i : Fin d) (x : Euc d) :
    partialDeriv i (doublePeriodicMollify δ hδ g) x =
      (partialDeriv i (spatialMollKernel d δ hδ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g ∘ wrapUnit))) x := by
  have hp : LocallyIntegrable (periodicMollify δ hδ g) volume :=
    (isPeriodicContDiff_periodicMollify hδ hg).1.continuous.locallyIntegrable
  rw [periodicMollify_eq_convolution] at hp
  rw [doublePeriodicMollify_eq, periodicMollify_eq_convolution,
    periodicMollify_comp_wrapUnit_eq hδ, periodicMollify_eq_convolution]
  exact partialDeriv_convolution_left_euc (hasCompactSupport_spatialMollKernel hδ)
    ((contDiff_spatialMollKernel hδ).of_le (WithTop.coe_le_coe.mpr le_top)) hp i x

private lemma partialDeriv2_doublePeriodicMollify_x {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {g : Euc d → ℝ} (hg : Integrable g (torusMeasure d)) (i : Fin d) (x : Euc d) :
    partialDeriv i (partialDeriv i (doublePeriodicMollify δ hδ g)) x =
      (partialDeriv i (partialDeriv i (spatialMollKernel d δ hδ)) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g ∘ wrapUnit))) x := by
  have hfn : partialDeriv i (doublePeriodicMollify δ hδ g) =
      partialDeriv i (spatialMollKernel d δ hδ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (g ∘ wrapUnit)) := by
    ext y; exact partialDeriv_doublePeriodicMollify_x hδ hg i y
  rw [hfn]
  have hp' : LocallyIntegrable (spatialMollKernel d δ hδ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (g ∘ wrapUnit)) volume := by
    have hp : LocallyIntegrable (periodicMollify δ hδ g) volume :=
      (isPeriodicContDiff_periodicMollify hδ hg).1.continuous.locallyIntegrable
    rwa [← periodicMollify_eq_convolution]
  exact partialDeriv_convolution_left_euc
    (hasCompactSupport_partialDeriv_of_contDiff (hasCompactSupport_spatialMollKernel hδ) i)
    ((contDiff_partialDeriv_top (contDiff_spatialMollKernel hδ) i).of_le
      (WithTop.coe_le_coe.mpr le_top)) hp' i x

/-- Almost-everywhere congruence for backward temporal mollification. -/
theorem bwdTimeMoll_congr_ae (ρ : ℝ) {f₁ f₂ : ℝ → ℝ} (hae : f₁ =ᵐ[volume] f₂) :
    bwdTimeMoll ρ f₁ = bwdTimeMoll ρ f₂ := by
  ext t
  rw [bwdTimeMoll_eq_convolution, bwdTimeMoll_eq_convolution, convolution_def, convolution_def]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hae]
    with s hs
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hs]

private lemma bwdTimeMoll_finset_sum {ι : Type*} (s : Finset ι) (ρ : ℝ) {hρ : 0 < ρ}
    {F : ι → ℝ → ℝ} (hF : ∀ i ∈ s, Integrable (F i) volume) :
    bwdTimeMoll ρ (fun r ↦ ∑ i ∈ s, F i r) = fun t ↦ ∑ i ∈ s, bwdTimeMoll ρ (F i) t := by
  ext t
  rw [bwdTimeMoll_eq_convolution, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun i hi ↦ ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bwdTimeMoll_eq_convolution, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  · obtain ⟨M, hM⟩ := (hasCompactSupport_bwdTimeKernel hρ).exists_bound_of_continuous
      (contDiff_bwdTimeKernel ρ).continuous
    exact ((hF i hi).comp_sub_left t).bdd_mul
      (contDiff_bwdTimeKernel ρ).continuous.aestronglyMeasurable (ae_of_all _ hM)

private lemma integrable_bwdTimeMoll_of_integrable {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℝ}
    (hf : Integrable f volume) : Integrable (bwdTimeMoll ρ f) volume :=
  memLp_one_iff_integrable.mp <|
    (eLpNorm_bwdTimeMoll_le le_rfl hρ hf.aestronglyMeasurable).trans_lt
      (memLp_one_iff_integrable.mpr hf)

private lemma stronglyMeasurable_double_space_conv_mk {d : ℕ} {T : ℝ} {K₁ K₂ : Euc d → ℝ}
    (hK₁c : Continuous K₁) (hK₂c : Continuous K₂)
    (g₀ : Euc d × ℝ → ℝ) (hg₀ : StronglyMeasurable g₀) (x : Euc d) :
    StronglyMeasurable (fun q : ℝ × Euc d ↦
      K₁ q.2 * ∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T g₀ ((x - q.2) - y₂, q.1)) := by
  have h1 : StronglyMeasurable (fun q : ℝ × Euc d ↦ K₁ q.2) :=
    (hK₁c.comp continuous_snd).measurable.stronglyMeasurable
  have hker : StronglyMeasurable (fun p : (ℝ × Euc d) × Euc d ↦
      K₂ p.2 * cylZeroExtWrap T g₀ ((x - p.1.2) - p.2, p.1.1)) := by
    have ha : Measurable (fun p : (ℝ × Euc d) × Euc d ↦ K₂ p.2) :=
      (hK₂c.comp continuous_snd).measurable
    have hpair : Measurable (fun p : (ℝ × Euc d) × Euc d ↦
        (wrapUnit ((x - p.1.2) - p.2), p.1.1)) :=
      (measurable_wrapUnit.comp (((continuous_const.sub (continuous_snd.comp continuous_fst)).sub
        continuous_snd).measurable)).prodMk (continuous_fst.comp continuous_fst).measurable
    have heq : (fun p : (ℝ × Euc d) × Euc d ↦ cylZeroExtWrap T g₀ ((x - p.1.2) - p.2, p.1.1)) =
        ((fun p : (ℝ × Euc d) × Euc d ↦ p.1.1) ⁻¹' Set.Ioo 0 T).indicator
          (g₀ ∘ fun p ↦ (wrapUnit ((x - p.1.2) - p.2), p.1.1)) := by
      ext p; by_cases hp : p.1.1 ∈ Set.Ioo 0 T <;>
        simp [cylZeroExtWrap, hp, zeroExtIoo_eq_self, zeroExtIoo_eq_zero]
    have hb : Measurable (fun p : (ℝ × Euc d) × Euc d ↦
        cylZeroExtWrap T g₀ ((x - p.1.2) - p.2, p.1.1)) :=
      heq ▸ (hg₀.measurable.comp hpair).indicator
        (measurableSet_Ioo.preimage (continuous_fst.comp continuous_fst).measurable)
    exact (ha.mul hb).stronglyMeasurable
  exact h1.mul hker.integral_prod_right'

private lemma ae_double_space_conv_eq_mk {d : ℕ} {T : ℝ} {K₂ : Euc d → ℝ}
    {w g₀ : Euc d × ℝ → ℝ} (x : Euc d)
    (hae_t : ∀ᵐ r : ℝ ∂volume,
      (fun y : Euc d ↦ cylZeroExtWrap T w (y, r)) =ᵐ[volume]
        fun y ↦ cylZeroExtWrap T g₀ (y, r)) :
    ∀ᵐ r : ℝ ∂volume, ∀ y₁ : Euc d,
      (∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T g₀ ((x - y₁) - y₂, r)) =
        ∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T w ((x - y₁) - y₂, r) := by
  refine hae_t.mono fun r hr y₁ ↦ ?_
  rw [← integral_sub_left_eq_self
      (fun y₂ ↦ K₂ y₂ * cylZeroExtWrap T g₀ ((x - y₁) - y₂, r)) volume (x - y₁),
    ← integral_sub_left_eq_self
      (fun y₂ ↦ K₂ y₂ * cylZeroExtWrap T w ((x - y₁) - y₂, r)) volume (x - y₁)]
  simp only [sub_sub_cancel]
  exact integral_congr_ae (hr.symm.mono fun z hz ↦ congrArg (K₂ ((x - y₁) - z) * ·) hz)

private lemma integrable_double_space_conv_slice_of_sm {d : ℕ} {T : ℝ} {K₁ K₂ : Euc d → ℝ}
    (hK₁c : Continuous K₁) (hK₁s : HasCompactSupport K₁)
    (hK₂c : Continuous K₂) (hK₂s : HasCompactSupport K₂)
    {w g₀ : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T)) (x : Euc d)
    (hK₁H₀_sm : StronglyMeasurable (fun q : ℝ × Euc d ↦
      K₁ q.2 * ∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T g₀ ((x - q.2) - y₂, q.1)))
    (hae_H : ∀ᵐ r : ℝ ∂volume, ∀ y₁ : Euc d,
      (∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T g₀ ((x - y₁) - y₂, r)) =
        ∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T w ((x - y₁) - y₂, r)) :
    Integrable (fun r : ℝ ↦
      (K₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (K₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun z ↦ cylZeroExtWrap T w (z, r)))) x) volume := by
  let C₁ : Set (Euc d) :=
    (fun q : Euc d × Euc d ↦ x - q.1 - q.2) '' (tsupport K₁ ×ˢ tsupport K₂)
  have hC₁ : IsCompact C₁ := (hK₁s.isCompact.prod hK₂s.isCompact).image
    ((continuous_const.sub continuous_fst).sub continuous_snd)
  obtain ⟨M₁, hM₁⟩ := hK₁s.exists_bound_of_continuous hK₁c
  obtain ⟨M₂, hM₂⟩ := hK₂s.exists_bound_of_continuous hK₂c
  have hdom : Integrable (fun r : ℝ ↦
      volume.real (tsupport K₁) * (M₁ * M₂) *
        ∫ z in C₁, ‖cylZeroExtWrap T w (z, r)‖) volume :=
    (integrable_cylZeroExtWrap_compactSet_mul hC₁ hw).const_mul _
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hF_asm : AEStronglyMeasurable (fun r : ℝ ↦
      ∫ y₁ : Euc d, K₁ y₁ * ∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T w ((x - y₁) - y₂, r))
      volume :=
    hK₁H₀_sm.integral_prod_right'.aestronglyMeasurable.congr
      (hae_H.mono fun r hr ↦
        integral_congr_ae (ae_of_all _ fun y₁ ↦ congrArg (K₁ y₁ * ·) (hr y₁)))
  refine hdom.mono' hF_asm ?_
  filter_upwards [hae_H, integrableOn_cylZeroExtWrap_compact_ae hC₁ hw] with r hrH hrC
  let I_r : ℝ := ∫ z in C₁, ‖cylZeroExtWrap T w (z, r)‖
  have hpt_y₁ : ∀ y₁ : Euc d,
      ‖K₁ y₁ * ∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T w ((x - y₁) - y₂, r)‖ ≤
        (M₁ * M₂ * I_r) * (tsupport K₁).indicator (fun _ ↦ (1 : ℝ)) y₁ := fun y₁ ↦ by
    by_cases hy₁ : y₁ ∈ tsupport K₁
    · rw [Set.indicator_of_mem hy₁, mul_one, norm_mul]
      have hH_le := norm_conv_cylZeroExtWrap_le (z₀ := x - y₁) hK₂c
        ((norm_nonneg (K₂ 0)).trans (hM₂ 0)) hM₂ C₁ hC₁
        (fun y₂ hy₂ ↦ ⟨(y₁, y₂), ⟨hy₁, hy₂⟩, rfl⟩) hrC
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hH_le
      calc ‖K₁ y₁‖ * ‖∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T w ((x - y₁) - y₂, r)‖
          ≤ M₁ * (M₂ * I_r) :=
            mul_le_mul (hM₁ y₁) hH_le (norm_nonneg _) ((norm_nonneg (K₁ 0)).trans (hM₁ 0))
        _ = M₁ * M₂ * I_r := by ring
    · simp [image_eq_zero_of_notMem_tsupport hy₁, Set.indicator_of_notMem hy₁]
  have hbd_y₁ : Integrable (fun y₁ : Euc d ↦
      (M₁ * M₂ * I_r) * (tsupport K₁).indicator (fun _ ↦ (1 : ℝ)) y₁) volume :=
    ((integrableOn_const (C := (1 : ℝ)) (s := tsupport K₁)
      hK₁s.isCompact.measure_lt_top.ne).integrable_indicator
        hK₁s.isCompact.measurableSet).const_mul _
  have hint_y₁ : Integrable (fun y₁ : Euc d ↦
      K₁ y₁ * ∫ y₂ : Euc d, K₂ y₂ * cylZeroExtWrap T w ((x - y₁) - y₂, r)) volume :=
    hbd_y₁.mono'
      ((hK₁H₀_sm.comp_measurable (continuous_const.prodMk continuous_id).measurable
        |>.aestronglyMeasurable).congr
          (ae_of_all _ fun y₁ ↦ congrArg (K₁ y₁ * ·) (hrH y₁))) (ae_of_all _ hpt_y₁)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono hint_y₁.norm hbd_y₁ hpt_y₁).trans_eq ?_)
  rw [integral_const_mul, integral_indicator hK₁s.isCompact.measurableSet,
    setIntegral_const, smul_eq_mul, mul_one]; ring

private lemma integrable_double_space_conv_slice {d : ℕ} {T : ℝ} {K₁ K₂ : Euc d → ℝ}
    (hK₁c : Continuous K₁) (hK₁s : HasCompactSupport K₁)
    (hK₂c : Continuous K₂) (hK₂s : HasCompactSupport K₂)
    {w : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T)) (x : Euc d) :
    Integrable (fun r : ℝ ↦
      (K₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (K₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun z ↦ cylZeroExtWrap T w (z, r)))) x) volume :=
  integrable_double_space_conv_slice_of_sm hK₁c hK₁s hK₂c hK₂s hw x
    (stronglyMeasurable_double_space_conv_mk hK₁c hK₂c _
      hw.aestronglyMeasurable.stronglyMeasurable_mk x)
    (ae_double_space_conv_eq_mk x (ae_zeroExtWrap_eq_strongMeasurable_t hw))

/-- Spatial Laplacian of `cylVRhoDelta` commutes inside double backward temporal mollification. -/
theorem cylLaplacian_cylVRhoDelta_eq_bwd {d : ℕ} {T ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {w : Euc d × ℝ → ℝ} (hw : Integrable w (cylinderMeasure d T)) (x : Euc d) (t : ℝ) :
    cylLaplacian (cylVRhoDelta T ρ δ hδ w) (x, t) =
      bwdTimeMoll ρ (bwdTimeMoll ρ (zeroExtIoo T (fun s ↦
        Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x))) t := by
  let K₂ := spatialMollKernel d δ hδ
  let L := bwdTimeKernel ρ
  have hK₂c := hasCompactSupport_spatialMollKernel (d := d) hδ
  have hK₂s := contDiff_spatialMollKernel (d := d) hδ
  have hLc := hasCompactSupport_bwdTimeKernel hρ
  have hLs := contDiff_bwdTimeKernel ρ
  let F : Fin d → ℝ → ℝ := fun i r ↦
    (partialDeriv i (partialDeriv i K₂) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (K₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (fun z ↦ cylZeroExtWrap T w (z, r)))) x
  have hF_int : ∀ i : Fin d, Integrable (F i) volume := fun i ↦
    integrable_double_space_conv_slice
      (contDiff_partialDeriv_top (contDiff_partialDeriv_top hK₂s i) i).continuous
      (hasCompactSupport_partialDeriv_of_contDiff
        (hasCompactSupport_partialDeriv_of_contDiff hK₂c i) i)
      hK₂s.continuous hK₂c hw x
  have hsm_t : ContDiff ℝ 2 (fun y : Euc d ↦ cylVRhoDelta T ρ δ hδ w (y, t)) :=
    ((isCylinderContDiff_cylVRhoDelta hρ hδ hw).1.comp
      (contDiff_id.prodMk contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [cylLaplacian, laplacian_eq_sum_partialDeriv_of_contDiffAt hsm_t.contDiffAt]
  have hterm : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun y ↦ cylVRhoDelta T ρ δ hδ w (y, t))) x =
        bwdTimeMoll ρ (bwdTimeMoll ρ (F i)) t := fun i ↦ by
    have hfn1 : partialDeriv i (fun y ↦ cylVRhoDelta T ρ δ hδ w (y, t)) = fun y ↦
        (tensorKernel (partialDeriv i K₂) L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          cylTensorMoll K₂ L T w) (y, t) := funext fun y ↦ by
      rw [show (fun y ↦ cylVRhoDelta T ρ δ hδ w (y, t)) = fun y ↦
          (tensorKernel K₂ L ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            cylTensorMoll K₂ L T w) (y, t) from
        funext fun z ↦ congrFun (cylVRhoDelta_eq_double_cylTensorMoll hρ hδ hw) (z, t)]
      exact cylTensorMoll_double_partialDeriv_x hK₂c hK₂s hK₂c hK₂s hLc hLs hw i y t
    rw [hfn1, cylTensorMoll_double_partialDeriv_x
      (hasCompactSupport_partialDeriv_of_contDiff hK₂c i)
      (contDiff_partialDeriv_top hK₂s i) hK₂c hK₂s hLc hLs hw i x t,
      doubleConv_tensor_hetero_eq_iterTX
        (contDiff_partialDeriv_top (contDiff_partialDeriv_top hK₂s i) i).continuous
        (hasCompactSupport_partialDeriv_of_contDiff
          (hasCompactSupport_partialDeriv_of_contDiff hK₂c i) i)
        hK₂s.continuous hK₂c hLs.continuous hLc hw x t,
      ← bwdTimeMoll_eq_convolution, ← bwdTimeMoll_eq_convolution]
  simp_rw [hterm]
  rw [← congrFun (bwdTimeMoll_finset_sum Finset.univ ρ (hρ := hρ)
      (fun i _ ↦ integrable_bwdTimeMoll_of_integrable hρ (hF_int i))) t,
    ← bwdTimeMoll_finset_sum Finset.univ ρ (hρ := hρ) (fun i _ ↦ hF_int i)]
  have hae_s : ∀ᵐ r : ℝ ∂volume,
      r ∈ Set.Ioo 0 T → Integrable (fun y : Euc d ↦ w (y, r)) (torusMeasure d) :=
    (ae_restrict_iff' measurableSet_Ioo).mp (by simpa [cylinderMeasure] using hw.prod_left_ae)
  have hae_eq : (fun r : ℝ ↦ ∑ i : Fin d, F i r) =ᵐ[volume]
      zeroExtIoo T (fun s ↦ Δ (adaptedV δ hδ (fun y ↦ w (y, s))) x) := hae_s.mono fun r hr ↦ by
    by_cases hrI : r ∈ Set.Ioo 0 T
    · have hg_int := hr hrI
      rw [zeroExtIoo_eq_self hrI, laplacian_eq_sum_partialDeriv_of_contDiffAt
        ((adaptedV_eq (d := d) δ hδ (fun y ↦ w (y, r)) ▸
          (isPeriodicContDiff_doublePeriodicMollify hδ hg_int).1.of_le
            (WithTop.coe_le_coe.mpr le_top)).contDiffAt)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hwrap : (fun z ↦ cylZeroExtWrap T w (z, r)) = (fun y ↦ w (y, r)) ∘ wrapUnit :=
        funext fun z ↦ by simp [cylZeroExtWrap, zeroExtIoo_eq_self hrI]
      rw [adaptedV_eq, partialDeriv2_doublePeriodicMollify_x hδ hg_int i x]
      simp only [F, K₂, hwrap]
    · simp [F, cylZeroExtWrap_eq_zero_of_notMem w hrI, convolution_def, zeroExtIoo_eq_zero hrI]
  rw [bwdTimeMoll_congr_ae ρ hae_eq]

end EvolutionaryDoubleMollifiers

end Papers.arxiv_2604_00681
