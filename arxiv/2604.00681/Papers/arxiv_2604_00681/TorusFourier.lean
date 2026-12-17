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
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Derivatives
public import PaperLib.Analysis.Fourier.PeriodicSobolev.GibbsWeighted
public import PaperLib.Analysis.Fourier.PeriodicSobolev.Operators

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Toroidal Quotient Bridge & Fourier–Sobolev Equivalence

Connects the Euclidean cube model `(torusMeasure d = volume.restrict (-1/2, 1/2)^d)` with
`PaperLib`'s Fourier-analytic `UnitAddTorus.PeriodicSobolev d 1 m` spaces:

1. Measure-preserving quotient bridge `torusProj d : Euc d → UnitAddTorus (Fin d)` and right-inverse
   section `torusSection d`, inducing `torusL2Equiv d : Lp ℝ 2 (torusMeasure d) ≃ₗᵢ[ℝ] Lp ℝ 2 ...`.
2. Exact Fourier-analytic equivalence `MemPeriodicW1p 2 u ↔ MemPeriodicSobolev 1 1 ...` and
   `C^m_per ↪ H^m_per`, matching weak derivatives, gradients, and Laplacians.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_00681

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open PaperLib.Analysis.PDE PaperLib.UnitAddTorus
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Real

/-! ### 1. Toroidal Quotient Bridge & Isometric `L²` Equivalence -/

section ToroidalQuotientBridge

/-- Half-open unit cube `(-1/2, 1/2]^d` fundamental domain for `𝕋^d`. -/
def unitCubeIoc (d : ℕ) : Set (Euc d) :=
  {x : Euc d | ∀ i : Fin d, x i ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)}

private lemma unitCube_subset_unitCubeIoc (d : ℕ) : unitCube d ⊆ unitCubeIoc d :=
  fun _ hx i ↦ Set.Ioo_subset_Ioc_self (hx i)

private lemma volume_unitCubeIoc (d : ℕ) : volume (unitCubeIoc d) = 1 := by
  have hpre : unitCubeIoc d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp [unitCubeIoc]
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Ioc]
  norm_num

private lemma measurableSet_unitCubeIoc (d : ℕ) : MeasurableSet (unitCubeIoc d) := by
  have hpre : unitCubeIoc d =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) := by
    ext x; simp [unitCubeIoc]
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable

theorem unitCube_ae_eq_unitCubeIoc (d : ℕ) : unitCube d =ᵐ[volume] unitCubeIoc d := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · simp [Set.sdiff_eq_empty.mpr (unitCube_subset_unitCubeIoc d)]
  · have huni := measure_union (μ := (volume : Measure (Euc d)))
      (disjoint_sdiff_self_left : Disjoint (unitCubeIoc d \ unitCube d) (unitCube d))
      (measurableSet_unitCube d)
    rw [Set.sdiff_union_of_subset (unitCube_subset_unitCubeIoc d)] at huni
    have hdiff : volume (unitCubeIoc d \ unitCube d) + volume (unitCube d) =
        volume (unitCubeIoc d) := huni.symm
    rw [volume_unitCube d, volume_unitCubeIoc d] at hdiff
    have hne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
    simpa [ENNReal.add_right_inj hne] using hdiff

private lemma torusMeasure_eq_restrict_Ioc (d : ℕ) :
    torusMeasure d = volume.restrict (unitCubeIoc d) := by
  rw [torusMeasure_eq]
  exact Measure.restrict_congr_set (unitCube_ae_eq_unitCubeIoc d)

/-- Measurable section from `UnitAddTorus (Fin d)` to `(-1/2, 1/2]^d ⊆ Euc d`
via `UnitAddTorus.measurableEquivPiIoc`. -/
def torusSection (d : ℕ) (z : UnitAddTorus (Fin d)) : Euc d :=
  WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ)) z).1

theorem measurable_torusSection (d : ℕ) : Measurable (torusSection d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp <|
    measurable_subtype_coe.comp
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d ↦ (-1 / 2 : ℝ))).measurable

theorem torusProj_torusSection {d : ℕ} (z : UnitAddTorus (Fin d)) :
    UnitAddTorus.torusProj d (torusSection d z) = z := by
  let b : Fin d → ℝ := fun _ ↦ -1 / 2
  rw [UnitAddTorus.torusProj_def]
  change (fun i ↦ ((torusSection d z) i : UnitAddCircle)) = z
  have h : (fun i ↦ ((torusSection d z) i : UnitAddCircle)) =
      (UnitAddTorus.measurableEquivPiIoc b).symm (UnitAddTorus.measurableEquivPiIoc b z) := rfl
  rw [h, (UnitAddTorus.measurableEquivPiIoc b).symm_apply_apply]

theorem torusSection_torusProj_of_mem_unitCubeIoc {d : ℕ} {x : Euc d} (hx : x ∈ unitCubeIoc d) :
    torusSection d (UnitAddTorus.torusProj d x) = x := by
  let b : Fin d → ℝ := fun _ ↦ -1 / 2
  have hx' : ∀ i : Fin d, x i ∈ Set.Ioc (b i) (b i + 1) := fun i ↦ by
    have hxi := hx i
    dsimp only [b]
    norm_num at hxi ⊢
    exact hxi
  let y : {y : Fin d → ℝ // ∀ i, y i ∈ Set.Ioc (b i) (b i + 1)} := ⟨fun i ↦ x i, hx'⟩
  have hproj : UnitAddTorus.torusProj d x = (UnitAddTorus.measurableEquivPiIoc b).symm y := by
    rw [UnitAddTorus.torusProj_def]; rfl
  ext i
  change ((UnitAddTorus.measurableEquivPiIoc b (UnitAddTorus.torusProj d x)).1 i) = x i
  rw [hproj, (UnitAddTorus.measurableEquivPiIoc b).apply_symm_apply]

theorem torusSection_torusProj_ae (d : ℕ) :
    (fun x : Euc d ↦ torusSection d (UnitAddTorus.torusProj d x)) =ᵐ[torusMeasure d] id := by
  rw [torusMeasure_eq_restrict_Ioc]
  exact (ae_restrict_mem (measurableSet_unitCubeIoc d)).mono fun _ hx ↦
    torusSection_torusProj_of_mem_unitCubeIoc hx

theorem measurePreserving_torusProj (d : ℕ) :
    MeasurePreserving (UnitAddTorus.torusProj d) (torusMeasure d)
      (UnitAddTorus.periodicBoxMeasure d 1) := by
  refine ⟨(UnitAddTorus.continuous_torusProj d).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (UnitAddTorus.continuous_torusProj d).measurable hs,
    torusMeasure_eq_restrict_Ioc, Measure.restrict_apply
      (hs.preimage (UnitAddTorus.continuous_torusProj d).measurable)]
  have h1 : volume (((UnitAddTorus.torusProj d) ⁻¹' s) ∩ unitCubeIoc d) =
      ∫⁻ x in unitCubeIoc d, s.indicator (fun _ ↦ 1) (UnitAddTorus.torusProj d x) := by
    rw [show (fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (UnitAddTorus.torusProj d x)) =
        (UnitAddTorus.torusProj d ⁻¹' s).indicator (fun _ ↦ 1) from rfl,
      lintegral_indicator (hs.preimage (UnitAddTorus.continuous_torusProj d).measurable),
      setLIntegral_one, Measure.restrict_apply
        (hs.preimage (UnitAddTorus.continuous_torusProj d).measurable)]
  have h2 :
      ∫⁻ x in unitCubeIoc d, s.indicator (fun _ ↦ 1) (UnitAddTorus.torusProj d x) =
      ∫⁻ y in {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)},
        s.indicator (fun _ ↦ 1) (fun i ↦ (y i : UnitAddCircle)) := by
    have hpreQ : unitCubeIoc d = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)} := by
      ext x; simp only [unitCubeIoc, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
      refine forall_congr' fun _ ↦ ?_; norm_num
    rw [hpreQ, UnitAddTorus.torusProj_def]
    simpa using (PiLp.volume_preserving_ofLp (Fin d)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
      (fun y : Fin d → ℝ ↦ s.indicator (fun _ ↦ 1) (fun i ↦ (y i : UnitAddCircle)))
      {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
  rw [h1, h2]
  have h3 := (UnitAddTorus.lintegral_preimage (d := Fin d)
    (s.indicator (fun _ ↦ (1 : ℝ≥0∞))) (fun _ ↦ (-1 / 2 : ℝ))).symm
  rw [lintegral_indicator hs, setLIntegral_one] at h3
  rw [h3, UnitAddTorus.periodicBoxMeasure_one d,
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  rfl

theorem measurePreserving_torusSection (d : ℕ) :
    MeasurePreserving (torusSection d) (UnitAddTorus.periodicBoxMeasure d 1) (torusMeasure d) := by
  refine ⟨measurable_torusSection d, ?_⟩
  have hmap : Measure.map (UnitAddTorus.torusProj d) (torusMeasure d) =
      UnitAddTorus.periodicBoxMeasure d 1 := (measurePreserving_torusProj d).map_eq
  rw [← hmap, Measure.map_map (measurable_torusSection d)
    (UnitAddTorus.continuous_torusProj d).measurable,
    show torusSection d ∘ UnitAddTorus.torusProj d =
      fun x ↦ torusSection d (UnitAddTorus.torusProj d x) from rfl]
  simpa only [Measure.map_id] using Measure.map_congr (torusSection_torusProj_ae d)

/-- Linear isometric equivalence `L²(𝕋^d_Q) ≃ₗᵢ[ℝ] L²(UnitAddTorus (Fin d))`. -/
def torusL2Equiv (d : ℕ) :
    Lp ℝ 2 (torusMeasure d) ≃ₗᵢ[ℝ] Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d 1) :=
  let fwd : Lp ℝ 2 (torusMeasure d) →ₗ[ℝ] Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d 1) :=
    Lp.compMeasurePreservingₗ ℝ (torusSection d) (measurePreserving_torusSection d)
  let inv : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d 1) →ₗ[ℝ] Lp ℝ 2 (torusMeasure d) :=
    Lp.compMeasurePreservingₗ ℝ (UnitAddTorus.torusProj d) (measurePreserving_torusProj d)
  { toFun := fwd
    invFun := inv
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    left_inv := fun f ↦ Lp.ext <| by
      have h1 := Lp.coeFn_compMeasurePreserving (fwd f) (measurePreserving_torusProj d)
      have h2 := Lp.coeFn_compMeasurePreserving f (measurePreserving_torusSection d)
      have h2' := (measurePreserving_torusProj d).quasiMeasurePreserving.ae h2
      filter_upwards [h1, h2', torusSection_torusProj_ae d] with x hx1 hx2 hxid
      change (Lp.compMeasurePreserving (UnitAddTorus.torusProj d)
        (measurePreserving_torusProj d) (fwd f) : Euc d → ℝ) x = f x
      rw [hx1]; dsimp only [Function.comp_apply] at hx2 ⊢
      change (Lp.compMeasurePreserving (torusSection d)
        (measurePreserving_torusSection d) f : UnitAddTorus (Fin d) → ℝ)
        (UnitAddTorus.torusProj d x) = f x
      rw [hx2]; exact congrArg (f : Euc d → ℝ) hxid
    right_inv := fun g ↦ Lp.ext <| by
      have h1 := Lp.coeFn_compMeasurePreserving (inv g) (measurePreserving_torusSection d)
      have h2 := Lp.coeFn_compMeasurePreserving g (measurePreserving_torusProj d)
      have h2' := (measurePreserving_torusSection d).quasiMeasurePreserving.ae h2
      filter_upwards [h1, h2'] with z hz1 hz2
      change (Lp.compMeasurePreserving (torusSection d)
        (measurePreserving_torusSection d) (inv g) : UnitAddTorus (Fin d) → ℝ) z = g z
      rw [hz1]; dsimp only [Function.comp_apply] at hz2 ⊢
      change (Lp.compMeasurePreserving (UnitAddTorus.torusProj d)
        (measurePreserving_torusProj d) g : Euc d → ℝ) (torusSection d z) = g z
      rw [hz2, torusProj_torusSection]
    norm_map' := fun f ↦ Lp.norm_compMeasurePreserving f (measurePreserving_torusSection d) }

theorem coeFn_torusL2Equiv {d : ℕ} (f : Lp ℝ 2 (torusMeasure d)) :
    (torusL2Equiv d f : UnitAddTorus (Fin d) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure d 1]
      fun z ↦ f (torusSection d z) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_torusSection d)

theorem coeFn_torusL2Equiv_symm {d : ℕ} (g : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d 1)) :
    ((torusL2Equiv d).symm g : Euc d → ℝ) =ᵐ[torusMeasure d]
      fun x ↦ g (UnitAddTorus.torusProj d x) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_torusProj d)

theorem coeFn_torusL2Equiv_comp_torusProj {d : ℕ} (f : Lp ℝ 2 (torusMeasure d)) :
    (fun x ↦ (torusL2Equiv d f) (UnitAddTorus.torusProj d x)) =ᵐ[torusMeasure d] f := by
  have hsym := coeFn_torusL2Equiv_symm (torusL2Equiv d f)
  rw [(torusL2Equiv d).symm_apply_apply f] at hsym
  exact hsym.symm

private lemma integral_comp_torusSection {d : ℕ} {f : Euc d → ℝ}
    (hf : AEStronglyMeasurable f (torusMeasure d)) :
    ∫ z, f (torusSection d z) ∂(UnitAddTorus.periodicBoxMeasure d 1) =
      ∫ x in unitCube d, f x := by
  have hmp := measurePreserving_torusSection d
  rw [← torusMeasure_eq, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)]

theorem inner_torusL2Equiv {d : ℕ} (f g : Lp ℝ 2 (torusMeasure d)) :
    ⟪torusL2Equiv d f, torusL2Equiv d g⟫_ℝ = ⟪f, g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hL :
      ∫ z, ((torusL2Equiv d f : UnitAddTorus (Fin d) → ℝ) z *
          (torusL2Equiv d g : UnitAddTorus (Fin d) → ℝ) z)
        ∂(UnitAddTorus.periodicBoxMeasure d 1) =
      ∫ z, f (torusSection d z) * g (torusSection d z)
        ∂(UnitAddTorus.periodicBoxMeasure d 1) :=
    integral_congr_ae <| (coeFn_torusL2Equiv f).mp <|
      (coeFn_torusL2Equiv g).mono fun z hg hf ↦ by dsimp only at hf hg ⊢; rw [hf, hg]
  let F : Euc d → ℝ := fun x ↦ f x * g x
  have hcomp :
      ∫ z, f (torusSection d z) * g (torusSection d z)
        ∂(UnitAddTorus.periodicBoxMeasure d 1) =
      ∫ x in unitCube d, F x :=
    integral_comp_torusSection
      ((Lp.stronglyMeasurable f).mul (Lp.stronglyMeasurable g)).aestronglyMeasurable
  change _ = ∫ x, F x ∂(torusMeasure d)
  rw [hL, hcomp, torusMeasure_eq]

theorem integral_torusL2Equiv {d : ℕ} (f : Lp ℝ 2 (torusMeasure d)) :
    ∫ z, (torusL2Equiv d f : UnitAddTorus (Fin d) → ℝ) z
      ∂(UnitAddTorus.periodicBoxMeasure d 1) =
    ∫ x in unitCube d, f x := by
  rw [integral_congr_ae (coeFn_torusL2Equiv f)]
  exact integral_comp_torusSection (Lp.aestronglyMeasurable f)

theorem integral_continuous_mul_torusL2Equiv {d : ℕ}
    {g : UnitAddTorus (Fin d) → ℝ} (hg : Continuous g) (f : Lp ℝ 2 (torusMeasure d)) :
    ∫ z, g z * (torusL2Equiv d f : UnitAddTorus (Fin d) → ℝ) z
      ∂(UnitAddTorus.periodicBoxMeasure d 1) =
    ∫ x in unitCube d, g (UnitAddTorus.torusProj d x) * f x := by
  have hae : (fun z ↦ g z * (torusL2Equiv d f : UnitAddTorus (Fin d) → ℝ) z) =ᵐ[
      UnitAddTorus.periodicBoxMeasure d 1]
      fun z ↦ g (UnitAddTorus.torusProj d (torusSection d z)) * f (torusSection d z) :=
    (coeFn_torusL2Equiv f).mono fun z hz ↦ by
      dsimp only at hz ⊢; rw [hz, torusProj_torusSection]
  rw [integral_congr_ae hae]
  have hmeas : AEStronglyMeasurable
      (fun x : Euc d ↦ g (UnitAddTorus.torusProj d x) * f x) (torusMeasure d) :=
    ((hg.comp (UnitAddTorus.continuous_torusProj d)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)
  exact integral_comp_torusSection hmeas

theorem torusL2Equiv_const {d : ℕ} (c : ℝ) :
    torusL2Equiv d (Lp.const 2 (torusMeasure d) c) =
      Lp.const 2 (UnitAddTorus.periodicBoxMeasure d 1) c := by
  refine Lp.ext ?_
  have h1 := coeFn_torusL2Equiv (Lp.const 2 (torusMeasure d) c)
  have hc := (measurePreserving_torusSection d).quasiMeasurePreserving.ae
    (Lp.coeFn_const (E := ℝ) 2 (torusMeasure d) c)
  filter_upwards [h1, hc, Lp.coeFn_const (E := ℝ) 2 (UnitAddTorus.periodicBoxMeasure d 1) c]
    with z hz1 hzc1 hzc2
  rw [hz1, hzc1, hzc2]
  simp only [Function.const_apply]

/-- Canonical Euclidean `L²(𝕋^d_Q)` representative of a `UnitAddTorus` `L²` function. -/
def toEucFun {d : ℕ} (v : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d 1)) : Euc d → ℝ :=
  ((torusL2Equiv d).symm v : Euc d → ℝ)

theorem memLp_toEucFun {d : ℕ} (v : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d 1)) :
    MemLp (toEucFun v) 2 (torusMeasure d) :=
  Lp.memLp _

theorem toLp_toEucFun {d : ℕ} (v : Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure d 1)) :
    (memLp_toEucFun v).toLp (toEucFun v) = (torusL2Equiv d).symm v :=
  Lp.toLp_coeFn _ _

theorem toEucFun_torusL2Equiv_ae {d : ℕ} {u : Euc d → ℝ} (hu : MemLp u 2 (torusMeasure d)) :
    toEucFun (torusL2Equiv d (hu.toLp u)) =ᵐ[torusMeasure d] u := by
  dsimp only [toEucFun]
  rw [(torusL2Equiv d).symm_apply_apply]
  exact hu.coeFn_toLp

theorem toLp_congr_ae {d : ℕ} {p : ℝ≥0∞} {u₁ u₂ : Euc d → ℝ}
    (hu₁ : MemLp u₁ p (torusMeasure d)) (hu₂ : MemLp u₂ p (torusMeasure d))
    (hae : u₁ =ᵐ[torusMeasure d] u₂) : hu₁.toLp u₁ = hu₂.toLp u₂ :=
  Lp.ext <| hu₁.coeFn_toLp.trans <| hae.trans hu₂.coeFn_toLp.symm

theorem memLp_coord {d : ℕ} {p : ℝ≥0∞} {g : Euc d → Euc d}
    (hg : MemLp g p (torusMeasure d)) (i : Fin d) :
    MemLp (fun x ↦ g x i) p (torusMeasure d) := by
  have hm : AEStronglyMeasurable (fun x ↦ g x i) (torusMeasure d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hpt : ∀ x : Euc d, ‖g x i‖ ≤ ‖g x‖ := fun x ↦ by
    have hsq : ‖g x i‖ ^ 2 ≤ ‖g x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun j : Fin d ↦ ‖g x j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (g x i), norm_nonneg (g x)]
  exact hg.mono hm (ae_of_all _ hpt)

theorem torusL2Equiv_congr_ae {d : ℕ} {u₁ u₂ : Euc d → ℝ}
    (hu₁ : MemLp u₁ 2 (torusMeasure d)) (hu₂ : MemLp u₂ 2 (torusMeasure d))
    (hae : u₁ =ᵐ[torusMeasure d] u₂) :
    torusL2Equiv d (hu₁.toLp u₁) = torusL2Equiv d (hu₂.toLp u₂) := by
  congr 1; exact toLp_congr_ae hu₁ hu₂ hae

end ToroidalQuotientBridge

/-! ### 2. Trigonometric Modes & Fourier–Sobolev Equivalence -/

section FourierSobolevBridge

/-- Cosine Fourier mode `cos(2π k·x)` on `Euc d`. -/
def fourierCos {d : ℕ} (k : Fin d → ℤ) (x : Euc d) : ℝ :=
  Real.cos (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i)

/-- Sine Fourier mode `sin(2π k·x)` on `Euc d`. -/
def fourierSin {d : ℕ} (k : Fin d → ℤ) (x : Euc d) : ℝ :=
  Real.sin (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i)

/-- Continuous linear frequency functional `x ↦ 2π ∑ k_i x_i`. -/
def freqCLM {d : ℕ} (k : Fin d → ℤ) : Euc d →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ (Euc d) (WithLp.toLp 2 fun i : Fin d ↦ 2 * Real.pi * (k i : ℝ))

theorem freqCLM_apply {d : ℕ} (k : Fin d → ℤ) (x : Euc d) :
    freqCLM k x = 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i := by
  rw [freqCLM, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]; ring

theorem norm_freqCLM {d : ℕ} (k : Fin d → ℤ) :
    ‖freqCLM k‖ = Real.sqrt (UnitAddTorus.periodicFreqSq 1 k) := by
  have hnorm : ‖freqCLM k‖ = ‖WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.pi * (k i : ℝ))‖ :=
    (InnerProductSpace.toDual ℝ (Euc d)).norm_map _
  rw [hnorm, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  congr 1
  simp only [UnitAddTorus.periodicFreqSq_def, div_one, Real.norm_eq_abs, sq_abs]

theorem fourierCos_neg {d : ℕ} (k : Fin d → ℤ) (x : Euc d) :
    fourierCos (-k) x = fourierCos k x := by
  simp only [fourierCos, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg,
    Real.cos_neg]

theorem fourierSin_neg {d : ℕ} (k : Fin d → ℤ) (x : Euc d) :
    fourierSin (-k) x = -fourierSin k x := by
  simp only [fourierSin, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg,
    Real.sin_neg]

theorem fourierCos_apply {d : ℕ} (k : Fin d → ℤ) (x : Euc d) :
    fourierCos k x = Real.cos (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i) := by
  rfl

theorem fourierSin_apply {d : ℕ} (k : Fin d → ℤ) (x : Euc d) :
    fourierSin k x = Real.sin (2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i) := by
  rfl

@[simp]
theorem fourierCos_zero {d : ℕ} (x : Euc d) : fourierCos 0 x = 1 := by
  simp [fourierCos]

@[simp]
theorem fourierSin_zero {d : ℕ} (x : Euc d) : fourierSin 0 x = 0 := by
  simp [fourierSin]

theorem abs_fourierCos_le_one {d : ℕ} (k : Fin d → ℤ) (x : Euc d) :
    |fourierCos k x| ≤ 1 := by
  simpa only [fourierCos_apply] using Real.abs_cos_le_one _

theorem abs_fourierSin_le_one {d : ℕ} (k : Fin d → ℤ) (x : Euc d) :
    |fourierSin k x| ≤ 1 := by
  simpa only [fourierSin_apply] using Real.abs_sin_le_one _

theorem isPeriodicContDiff_fourierCos {d : ℕ} (k : Fin d → ℤ) :
    IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (fourierCos k) := by
  refine ⟨?_, fun x m ↦ ?_⟩
  · rw [show fourierCos k = Real.cos ∘ freqCLM k from
      funext fun y ↦ (congrArg Real.cos (freqCLM_apply k y)).symm]
    exact (Real.contDiff_cos.of_le (WithTop.coe_le_coe.mpr le_top)).comp (freqCLM k).contDiff
  · dsimp only [fourierCos]
    have hshift : 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * (x + intVec m) i =
        2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i +
          ((∑ i : Fin d, k i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [PiLp.add_apply, intVec_apply, mul_add, Finset.sum_add_distrib, Int.cast_sum,
        Int.cast_mul]
      ring
    rw [hshift, Real.cos_add_int_mul_two_pi]

theorem isPeriodicContDiff_fourierSin {d : ℕ} (k : Fin d → ℤ) :
    IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (fourierSin k) := by
  refine ⟨?_, fun x m ↦ ?_⟩
  · rw [show fourierSin k = Real.sin ∘ freqCLM k from
      funext fun y ↦ (congrArg Real.sin (freqCLM_apply k y)).symm]
    exact (Real.contDiff_sin.of_le (WithTop.coe_le_coe.mpr le_top)).comp (freqCLM k).contDiff
  · dsimp only [fourierSin]
    have hshift : 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * (x + intVec m) i =
        2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i +
          ((∑ i : Fin d, k i * m i : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [PiLp.add_apply, intVec_apply, mul_add, Finset.sum_add_distrib, Int.cast_sum,
        Int.cast_mul]
      ring
    rw [hshift, Real.sin_add_int_mul_two_pi]

theorem partialDeriv_fourierCos {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    partialDeriv i (fourierCos k) = fun x ↦ -(2 * Real.pi * (k i : ℝ)) * fourierSin k x := by
  funext x
  have hhas : HasDerivAt (Real.cos) (-Real.sin (freqCLM k x)) (freqCLM k x) :=
    Real.hasDerivAt_cos _
  have hcomp : HasFDerivAt (fun y ↦ Real.cos (freqCLM k y))
      ((-Real.sin (freqCLM k x)) • (freqCLM k)) x :=
    hhas.comp_hasFDerivAt x (freqCLM k).hasFDerivAt
  rw [show fourierCos k = fun y ↦ Real.cos (freqCLM k y) from funext fun y ↦ by
      simp [fourierCos, freqCLM_apply],
    partialDeriv_apply, hcomp.fderiv, smul_apply, smul_eq_mul, freqCLM_apply]
  have hv : (freqCLM k) (EuclideanSpace.single i (1 : ℝ)) = 2 * Real.pi * (k i : ℝ) := by
    rw [freqCLM, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp
  rw [hv]; dsimp only [fourierSin]; ring

theorem partialDeriv_fourierSin {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    partialDeriv i (fourierSin k) = fun x ↦ 2 * Real.pi * (k i : ℝ) * fourierCos k x := by
  funext x
  have hhas : HasDerivAt (Real.sin) (Real.cos (freqCLM k x)) (freqCLM k x) :=
    Real.hasDerivAt_sin _
  have hcomp : HasFDerivAt (fun y ↦ Real.sin (freqCLM k y))
      ((Real.cos (freqCLM k x)) • (freqCLM k)) x :=
    hhas.comp_hasFDerivAt x (freqCLM k).hasFDerivAt
  rw [show fourierSin k = fun y ↦ Real.sin (freqCLM k y) from funext fun y ↦ by
      simp [fourierSin, freqCLM_apply],
    partialDeriv_apply, hcomp.fderiv, smul_apply, smul_eq_mul, freqCLM_apply]
  have hv : (freqCLM k) (EuclideanSpace.single i (1 : ℝ)) = 2 * Real.pi * (k i : ℝ) := by
    rw [freqCLM, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]; simp
  rw [hv]; dsimp only [fourierCos]; ring

private lemma mFourier_torusProj_re_im {d : ℕ} (k : Fin d → ℤ) (x : Euc d) :
    (mFourier k (UnitAddTorus.torusProj d x)).re = fourierCos k x ∧
    (mFourier k (UnitAddTorus.torusProj d x)).im = fourierSin k x := by
  let θ : ℝ := 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i
  have hm : mFourier k (UnitAddTorus.torusProj d x) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [UnitAddTorus.torusProj_def]
    change mFourier k (fun i ↦ ((x i : ℝ) : UnitAddCircle)) = _
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 1; dsimp only [θ]; push_cast; ring
  have he : Complex.exp ((θ : ℂ) * Complex.I) =
      ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hm, he]
  exact ⟨by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, θ, fourierCos],
    by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero, θ, fourierSin]⟩

theorem torusCosCoeff_torusL2Equiv_eq {d : ℕ} {u : Euc d → ℝ} (hu : MemLp u 2 (torusMeasure d))
    (k : Fin d → ℤ) :
    torusCosCoeff (torusL2Equiv d (hu.toLp u)) k =
      ∫ x in unitCube d, fourierCos k x * u x := by
  rw [torusCosCoeff_def]
  have hcont : Continuous (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k) z).re) :=
    Complex.continuous_re.comp (mFourier (-k)).continuous
  have heq := integral_continuous_mul_torusL2Equiv hcont (hu.toLp u)
  simp only [smul_eq_mul, UnitAddTorus.periodicBoxMeasure_one d] at heq ⊢
  rw [heq]
  have hprod : (fun x ↦ (mFourier (-k) (UnitAddTorus.torusProj d x)).re * (hu.toLp u) x) =ᵐ[
      torusMeasure d] fun x ↦ fourierCos k x * u x := by
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [(mFourier_torusProj_re_im (-k) x).1, fourierCos_neg, hx]
  exact integral_congr_ae hprod

theorem torusSinCoeff_torusL2Equiv_eq {d : ℕ} {u : Euc d → ℝ} (hu : MemLp u 2 (torusMeasure d))
    (k : Fin d → ℤ) :
    torusSinCoeff (torusL2Equiv d (hu.toLp u)) k =
      -∫ x in unitCube d, fourierSin k x * u x := by
  rw [torusSinCoeff_def]
  have hcont : Continuous (fun z : UnitAddTorus (Fin d) ↦ (mFourier (-k) z).im) :=
    Complex.continuous_im.comp (mFourier (-k)).continuous
  have heq := integral_continuous_mul_torusL2Equiv hcont (hu.toLp u)
  simp only [smul_eq_mul, UnitAddTorus.periodicBoxMeasure_one d] at heq ⊢
  rw [heq, ← integral_neg]
  have hprod : (fun x ↦ (mFourier (-k) (UnitAddTorus.torusProj d x)).im * (hu.toLp u) x) =ᵐ[
      torusMeasure d] fun x ↦ -(fourierSin k x * u x) := by
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [(mFourier_torusProj_re_im (-k) x).2, fourierSin_neg, hx]; ring
  exact integral_congr_ae hprod

private lemma hasPeriodicWeakGrad_fourier_coeff {d : ℕ} {u : Euc d → ℝ} {g : Euc d → Euc d}
    (hu : MemLp u 2 (torusMeasure d)) (hg : MemLp g 2 (torusMeasure d))
    (hwg : HasPeriodicWeakGrad u g) (i : Fin d) (k : Fin d → ℤ) :
    let uL2 := torusL2Equiv d (hu.toLp u)
    let giL2 := torusL2Equiv d ((memLp_coord hg i).toLp fun x ↦ g x i)
    torusCosCoeff giL2 k = -(2 * Real.pi * (k i : ℝ)) * torusSinCoeff uL2 k ∧
    torusSinCoeff giL2 k = 2 * Real.pi * (k i : ℝ) * torusCosCoeff uL2 k := by
  intro uL2 giL2
  have hc_test : IsPeriodicContDiff 1 (fourierCos k) :=
    (isPeriodicContDiff_fourierCos k).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hs_test : IsPeriodicContDiff 1 (fourierSin k) :=
    (isPeriodicContDiff_fourierSin k).of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hcos_eq := hwg.integral_mul_partialDeriv hc_test i
  have hsin_eq := hwg.integral_mul_partialDeriv hs_test i
  rw [partialDeriv_fourierCos] at hcos_eq
  rw [partialDeriv_fourierSin] at hsin_eq
  constructor
  · rw [torusCosCoeff_torusL2Equiv_eq (memLp_coord hg i) k,
      torusSinCoeff_torusL2Equiv_eq hu k]
    have hl : ∫ x in unitCube d, fourierCos k x * g x i =
        ∫ x in unitCube d, g x i * fourierCos k x :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _
    have hr : ∫ x in unitCube d, u x * (-(2 * Real.pi * (k i : ℝ)) * fourierSin k x) =
        -(2 * Real.pi * (k i : ℝ)) * ∫ x in unitCube d, fourierSin k x * u x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ by ring
    dsimp only at hcos_eq; linarith
  · rw [torusSinCoeff_torusL2Equiv_eq (memLp_coord hg i) k,
      torusCosCoeff_torusL2Equiv_eq hu k]
    have hl : ∫ x in unitCube d, fourierSin k x * g x i =
        ∫ x in unitCube d, g x i * fourierSin k x :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _
    have hr : ∫ x in unitCube d, u x * (2 * Real.pi * (k i : ℝ) * fourierCos k x) =
        2 * Real.pi * (k i : ℝ) * ∫ x in unitCube d, fourierCos k x * u x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ by ring
    dsimp only at hsin_eq; linarith

theorem memPeriodicSobolev_one_of_memPeriodicW1p {d : ℕ} {u : Euc d → ℝ}
    (hu : MemPeriodicW1p 2 u) :
    UnitAddTorus.MemPeriodicSobolev 1 1 (torusL2Equiv d (hu.memLp.toLp u)) := by
  rw [UnitAddTorus.memPeriodicSobolev_iff]
  let uL2 := torusL2Equiv d (hu.memLp.toLp u)
  have hsum_u : Summable fun k : Fin d → ℤ ↦
      torusCosCoeff uL2 k ^ 2 + torusSinCoeff uL2 k ^ 2 := by
    simpa [one_pow, one_mul] using
      (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one uL2).summable
  have hsum_coord : ∀ i : Fin d, Summable fun k : Fin d → ℤ ↦
      (2 * Real.pi * (k i : ℝ)) ^ 2 * (torusCosCoeff uL2 k ^ 2 + torusSinCoeff uL2 k ^ 2) := by
    intro i
    let giL2 := torusL2Equiv d ((memLp_coord hu.memLp_grad i).toLp fun x ↦ periodicWeakGrad u x i)
    have hgi := (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one giL2).summable
    refine hgi.congr fun k ↦ ?_
    obtain ⟨hc, hs⟩ := hasPeriodicWeakGrad_fourier_coeff hu.memLp hu.memLp_grad
      hu.hasPeriodicWeakGrad i k
    dsimp only at hc hs
    rw [one_pow, one_mul, hc, hs]
    ring
  have hsum_grad : Summable fun k : Fin d → ℤ ↦
      UnitAddTorus.periodicFreqSq 1 k * (torusCosCoeff uL2 k ^ 2 + torusSinCoeff uL2 k ^ 2) := by
    have h1 := summable_sum (s := Finset.univ) fun i _ ↦ hsum_coord i
    refine h1.congr fun k ↦ ?_
    simp only [UnitAddTorus.periodicFreqSq_def, div_one, Finset.sum_mul]
  have htot := hsum_u.add hsum_grad
  refine htot.congr fun k ↦ ?_
  simp only [pow_one]; ring

/-- Lift `u ∈ W^{1,2}(𝕋^d_Q)` into `UnitAddTorus.PeriodicSobolev d 1 1`. -/
def toPeriodicSobolevOne {d : ℕ} {u : Euc d → ℝ} (hu : MemPeriodicW1p 2 u) :
    UnitAddTorus.PeriodicSobolev d 1 1 :=
  ⟨torusL2Equiv d (hu.memLp.toLp u), memPeriodicSobolev_one_of_memPeriodicW1p hu⟩

@[simp]
theorem toPeriodicSobolevOne_val {d : ℕ} {u : Euc d → ℝ} (hu : MemPeriodicW1p 2 u) :
    (toPeriodicSobolevOne hu).val = torusL2Equiv d (hu.memLp.toLp u) := by rfl

theorem torusL2Equiv_weakGrad_eq_periodicPartialL {d : ℕ} {u : Euc d → ℝ}
    (hu : MemPeriodicW1p 2 u) (i : Fin d) :
    torusL2Equiv d ((memLp_coord hu.memLp_grad i).toLp fun x ↦ periodicWeakGrad u x i) =
      (UnitAddTorus.periodicPartialL d 1 0 i (toPeriodicSobolevOne hu)).val := by
  refine UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [UnitAddTorus.torusCosCoeff_periodicPartialL, div_one, toPeriodicSobolevOne_val]
    have h := (hasPeriodicWeakGrad_fourier_coeff hu.memLp hu.memLp_grad
      hu.hasPeriodicWeakGrad i k).1
    dsimp only at h; linarith
  · rw [UnitAddTorus.torusSinCoeff_periodicPartialL, div_one, toPeriodicSobolevOne_val]
    have h := (hasPeriodicWeakGrad_fourier_coeff hu.memLp hu.memLp_grad
      hu.hasPeriodicWeakGrad i k).2
    dsimp only at h; linarith

theorem integral_norm_sq_grad_eq_periodicGradEnergy {d : ℕ} {u : Euc d → ℝ}
    (hu : MemPeriodicW1p 2 u) :
    ∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2 =
      UnitAddTorus.periodicGradEnergy d 1 (toPeriodicSobolevOne hu) := by
  rw [← UnitAddTorus.sum_norm_sq_periodicPartialL_eq_periodicGradEnergy (toPeriodicSobolevOne hu)]
  have hsum : ∑ i : Fin d, ‖(UnitAddTorus.periodicPartialL d 1 0 i
        (toPeriodicSobolevOne hu)).toL2‖ ^ 2 =
      ∑ i : Fin d, ∫ x in unitCube d, (periodicWeakGrad u x i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [UnitAddTorus.PeriodicSobolev.toL2_apply, ← torusL2Equiv_weakGrad_eq_periodicPartialL hu i,
      (torusL2Equiv d).norm_map, sq, ← real_inner_self_eq_norm_mul_norm, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    have hae : (fun x ↦ (((memLp_coord hu.memLp_grad i).toLp
          fun y ↦ periodicWeakGrad u y i) x) *
        (((memLp_coord hu.memLp_grad i).toLp
          fun y ↦ periodicWeakGrad u y i) x)) =ᵐ[torusMeasure d]
        fun x ↦ (periodicWeakGrad u x i) ^ 2 :=
      ((memLp_coord hu.memLp_grad i).coeFn_toLp).mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx, sq]
    exact integral_congr_ae hae
  rw [hsum, ← torusMeasure_eq, ← integral_finsetSum (μ := torusMeasure d) Finset.univ
    fun i _ ↦ (memLp_coord hu.memLp_grad i).integrable_sq]
  refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

theorem norm_sq_periodicSobolevOne_eq {d : ℕ} {u : Euc d → ℝ} (hu : MemPeriodicW1p 2 u) :
    ‖toPeriodicSobolevOne hu‖ ^ 2 =
      ∫ x in unitCube d, (u x) ^ 2 + ‖periodicWeakGrad u x‖ ^ 2 := by
  have hts : ‖toPeriodicSobolevOne hu‖ ^ 2 =
      ‖(toPeriodicSobolevOne hu).toL2‖ ^ 2 +
        UnitAddTorus.periodicGradEnergy d 1 (toPeriodicSobolevOne hu) :=
    UnitAddTorus.norm_sq_one_eq_L2_add_periodicGradEnergy (toPeriodicSobolevOne hu)
  rw [hts, UnitAddTorus.PeriodicSobolev.toL2_apply, toPeriodicSobolevOne_val,
    (torusL2Equiv d).norm_map, sq, ← real_inner_self_eq_norm_mul_norm, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  have hae : (fun x ↦ (hu.memLp.toLp u x) * (hu.memLp.toLp u x)) =ᵐ[torusMeasure d]
      fun x ↦ (u x) ^ 2 :=
    hu.memLp.coeFn_toLp.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx, sq]
  rw [integral_congr_ae hae, ← integral_norm_sq_grad_eq_periodicGradEnergy hu]
  have hi1 : Integrable (fun x ↦ (u x) ^ 2) (torusMeasure d) := hu.memLp.integrable_sq
  have hi2 : Integrable (fun x ↦ ‖periodicWeakGrad u x‖ ^ 2) (torusMeasure d) :=
    (hu.memLp_grad.norm).integrable_sq
  simpa only [torusMeasure_eq] using (integral_add hi1 hi2).symm

private lemma ne_neg_of_ne_zero' {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private lemma integral_mFourier_unitTorus {d : ℕ} (k : Fin d → ℤ) :
    ∫ x : UnitAddTorus (Fin d), mFourier k x = if k = 0 then (1 : ℂ) else 0 := by
  have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier k x) :=
    (mFourier k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre : (∫ x : UnitAddTorus (Fin d), mFourier k x).re = if k = 0 then 1 else 0 := by
    rw [show (∫ x, mFourier k x).re = Complex.reCLM (∫ x, mFourier k x) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    have hcos := torusCosCoeff_const (d := Fin d) (1 : ℝ) (-k)
    rw [torusCosCoeff_def, neg_neg] at hcos
    have hcos' : ∫ x : UnitAddTorus (Fin d), Complex.reCLM (mFourier k x) =
        if -k = 0 then 1 else 0 := by
      simpa only [smul_eq_mul, mul_one, Complex.reCLM_apply] using hcos
    by_cases hk : k = 0
    · subst hk; simp only [neg_zero, ↓reduceIte] at hcos' ⊢; exact hcos'
    · have hnk : -k ≠ 0 := fun h ↦ hk (neg_eq_zero.mp h)
      simp only [hk, hnk, ↓reduceIte] at hcos' ⊢; exact hcos'
  have him : (∫ x : UnitAddTorus (Fin d), mFourier k x).im = 0 := by
    rw [show (∫ x, mFourier k x).im = Complex.imCLM (∫ x, mFourier k x) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    have hsin := torusSinCoeff_const (d := Fin d) (1 : ℝ) (-k)
    rw [torusSinCoeff_def, neg_neg] at hsin
    simpa only [smul_eq_mul, mul_one, Complex.imCLM_apply] using hsin
  apply Complex.ext
  · rw [hre]; split_ifs <;> simp
  · rw [him]; split_ifs <;> simp

private lemma torusCoeff_realMode {d : ℕ} (c s : ℝ) (k n : Fin d → ℤ) :
    let f : UnitAddTorus (Fin d) → ℝ := fun x ↦ c * (mFourier k x).re - s * (mFourier k x).im
    torusCosCoeff f n =
      (if n = k then c / 2 + (if k = 0 then c / 2 else 0) else if n = -k then c / 2 else 0) ∧
    torusSinCoeff f n =
      (if n = k then (if k = 0 then 0 else s / 2) else if n = -k then -s / 2 else 0) := by
  intro f
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hsplit (x : UnitAddTorus (Fin d)) :
      ((f x : ℝ) : ℂ) = (((c : ℂ) + (s : ℂ) * Complex.I) * mFourier k x +
        ((c : ℂ) - (s : ℂ) * Complex.I) * mFourier (-k) x) / 2 := by
    have hre : (mFourier (-k) x).re = (mFourier k x).re := by rw [mFourier_neg]; simp
    have him : (mFourier (-k) x).im = -(mFourier k x).im := by rw [mFourier_neg]; simp
    apply Complex.ext
    · change c * (mFourier k x).re - s * (mFourier k x).im = _
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, hre, him]
    · simp [Complex.mul_im, Complex.add_im, Complex.sub_im, hre, him]; ring
  have hint :
      Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp hf_cont)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hpair : ∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ) =
      (((c : ℂ) + (s : ℂ) * Complex.I) * (if n = k then (1 : ℂ) else 0) +
        ((c : ℂ) - (s : ℂ) * Complex.I) * (if n = -k then (1 : ℂ) else 0)) / 2 := by
    have hfun : (fun x : UnitAddTorus (Fin d) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) =
        fun x ↦ ((((c : ℂ) + (s : ℂ) * Complex.I) * mFourier (-n + k) x) +
          (((c : ℂ) - (s : ℂ) * Complex.I) * mFourier (-n + -k) x)) / 2 := by
      funext x; rw [hsplit x, mFourier_add, mFourier_add]; ring
    have h1 : (-n + k = 0) ↔ n = k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have h2 : (-n + -k = 0) ↔ n = -k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have hint1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((c : ℂ) + (s : ℂ) * Complex.I) * mFourier (-n + k) x) :=
      (continuous_const.mul (mFourier (-n + k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((c : ℂ) - (s : ℂ) * Complex.I) * mFourier (-n + -k) x) :=
      (continuous_const.mul (mFourier (-n + -k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hfun, integral_div, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      integral_mFourier_unitTorus, integral_mFourier_unitTorus,
      if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  have hcos_re : torusCosCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_re])
  have hsin_im : torusSinCoeff f n =
      (∫ x : UnitAddTorus (Fin d), mFourier (-n) x * ((f x : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_im])
  constructor
  · rw [hcos_re, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero']
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]
  · rw [hsin_im, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero']
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]

private lemma mem_symmClosure_iff' {d : ℕ} (S : Finset (Fin d → ℤ)) (k : Fin d → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hk | ⟨j, hj, hjk⟩)
    · right; exact ⟨-k, hk, neg_neg k⟩
    · left; exact (neg_inj.1 hjk.symm) ▸ hj
  · rintro (hk | ⟨j, hj, hjk⟩)
    · right; exact ⟨k, hk, rfl⟩
    · left; exact hjk ▸ (neg_neg j).symm ▸ hj

private lemma torusCoeff_finset_realTrigSum' {d : ℕ} (T : Finset (Fin d → ℤ))
    (hT : ∀ k, -k ∈ T ↔ k ∈ T) (c s : (Fin d → ℤ) → ℝ)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k) (n : Fin d → ℤ) :
    let F : UnitAddTorus (Fin d) → ℝ := fun z ↦
      ∑ k ∈ T, (c k * (mFourier k z).re - s k * (mFourier k z).im)
    torusCosCoeff F n = (if n ∈ T then c n else 0) ∧
    torusSinCoeff F n = (if n ∈ T then s n else 0) := by
  intro F
  have hmode (k : Fin d → ℤ) : Continuous fun z : UnitAddTorus (Fin d) ↦
      c k * (mFourier k z).re - s k * (mFourier k z).im := by fun_prop
  have hhs0 : s 0 = 0 := by have := hs 0; simp at this; linarith
  have hpair_sub (hnT : n ∈ T) : ({n, -n} : Finset (Fin d → ℤ)) ⊆ T := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl; exacts [hnT, (hT n).2 hnT]
  constructor
  · have hsum : torusCosCoeff F n = ∑ k ∈ T,
        torusCosCoeff (fun z ↦ c k * (mFourier k z).re - s k * (mFourier k z).im) n := by
      simp_rw [torusCosCoeff_def, F, Finset.smul_sum]
      exact integral_finsetSum (μ := volume) T fun k _ ↦
        ((Complex.continuous_re.comp (mFourier (-n)).continuous).smul
          (hmode k)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hsum, Finset.sum_congr rfl fun k _ ↦ (torusCoeff_realMode (c k) (s k) k n).1]
    by_cases hnT : n ∈ T
    · simp only [hnT, ↓reduceIte]; by_cases hn0 : n = 0
      · subst hn0; rw [Finset.sum_eq_single (0 : Fin d → ℤ)
          (fun k _ hk0 ↦ by simp [Ne.symm hk0, hk0]) (fun h ↦ absurd hnT h)]; simp
      · have hne := ne_neg_of_ne_zero' hn0
        rw [← Finset.sum_subset (hpair_sub hnT) fun k _ hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])],
          Finset.sum_pair hne]; simp [hn0, hne, hc n]
    · simp only [hnT, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show n ≠ k from fun h ↦ hnT (h ▸ hk),
          show n ≠ -k from fun h ↦ hnT (h ▸ (hT k).2 hk)]
  · have hsum : torusSinCoeff F n = ∑ k ∈ T,
        torusSinCoeff (fun z ↦ c k * (mFourier k z).re - s k * (mFourier k z).im) n := by
      simp_rw [torusSinCoeff_def, F, Finset.smul_sum]
      exact integral_finsetSum (μ := volume) T fun k _ ↦
        ((Complex.continuous_im.comp (mFourier (-n)).continuous).smul
          (hmode k)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hsum, Finset.sum_congr rfl fun k _ ↦ (torusCoeff_realMode (c k) (s k) k n).2]
    by_cases hnT : n ∈ T
    · simp only [hnT, ↓reduceIte]; by_cases hn0 : n = 0
      · subst hn0; rw [Finset.sum_eq_single (0 : Fin d → ℤ)
          (fun k _ hk0 ↦ by simp [Ne.symm hk0, hk0]) (fun h ↦ absurd hnT h)]; simp [hhs0]
      · have hne := ne_neg_of_ne_zero' hn0
        rw [← Finset.sum_subset (hpair_sub hnT) fun k _ hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])],
          Finset.sum_pair hne]
        simp only [↓reduceIte, hn0, hne, neg_neg]
        have hhs : s (-n) = -s n := hs n
        linarith
    · simp only [hnT, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [show n ≠ k from fun h ↦ hnT (h ▸ hk),
          show n ≠ -k from fun h ↦ hnT (h ▸ (hT k).2 hk)]

/-- Symmetric finite trigonometric partial sum on `Euc d`. -/
def symmTrigSum {d : ℕ} {m : ℕ} (S : Finset (Fin d → ℤ))
    (u : UnitAddTorus.PeriodicSobolev d 1 m) (x : Euc d) : ℝ :=
  ∑ k ∈ S ∪ S.image Neg.neg,
    (torusCosCoeff u.val k * fourierCos k x - torusSinCoeff u.val k * fourierSin k x)

theorem symmTrigSum_apply {d : ℕ} {m : ℕ} (S : Finset (Fin d → ℤ))
    (u : UnitAddTorus.PeriodicSobolev d 1 m) (x : Euc d) :
    symmTrigSum S u x = ∑ k ∈ S ∪ S.image Neg.neg,
      (torusCosCoeff u.val k * fourierCos k x - torusSinCoeff u.val k * fourierSin k x) := by
  rfl

theorem symmTrigSum_isPeriodicContDiff {d : ℕ} {m : ℕ} (S : Finset (Fin d → ℤ))
    (u : UnitAddTorus.PeriodicSobolev d 1 m) :
    IsPeriodicContDiff 1 (symmTrigSum S u) := by
  refine ⟨ContDiff.sum fun k _ ↦ ?_, fun x p ↦ ?_⟩
  · exact ((contDiff_const.mul ((isPeriodicContDiff_fourierCos k).1.of_le
        (WithTop.coe_le_coe.mpr le_top))).sub
      (contDiff_const.mul ((isPeriodicContDiff_fourierSin k).1.of_le
        (WithTop.coe_le_coe.mpr le_top))))
  · dsimp only [symmTrigSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(isPeriodicContDiff_fourierCos k).2 x p, (isPeriodicContDiff_fourierSin k).2 x p]

private lemma partialDeriv_symmTrigSum {d : ℕ} (S : Finset (Fin d → ℤ))
    (u : UnitAddTorus.PeriodicSobolev d 1 1) (i : Fin d) :
    partialDeriv i (symmTrigSum S u) =
      symmTrigSum S (UnitAddTorus.periodicPartialL d 1 0 i u) := by
  funext x
  have hd : ∀ k ∈ S ∪ S.image Neg.neg, DifferentiableAt ℝ
      (fun y ↦ torusCosCoeff u.val k * fourierCos k y -
        torusSinCoeff u.val k * fourierSin k y) x := fun k _ ↦
    (((isPeriodicContDiff_fourierCos k).1.differentiable (by simp) x).const_mul _).sub
      (((isPeriodicContDiff_fourierSin k).1.differentiable (by simp) x).const_mul _)
  rw [partialDeriv_apply, show symmTrigSum S u = ∑ k ∈ S ∪ S.image Neg.neg,
      fun y ↦ torusCosCoeff u.val k * fourierCos k y -
        torusSinCoeff u.val k * fourierSin k y from by ext y; simp [symmTrigSum],
    fderiv_sum hd, sum_apply]
  dsimp only [symmTrigSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdc : DifferentiableAt ℝ (fourierCos k) x :=
    (isPeriodicContDiff_fourierCos k).1.differentiable (by simp) x
  have hds : DifferentiableAt ℝ (fourierSin k) x :=
    (isPeriodicContDiff_fourierSin k).1.differentiable (by simp) x
  have hterm : fderiv ℝ (fun y ↦ torusCosCoeff u.val k * fourierCos k y -
      torusSinCoeff u.val k * fourierSin k y) x =
      torusCosCoeff u.val k • fderiv ℝ (fourierCos k) x -
        torusSinCoeff u.val k • fderiv ℝ (fourierSin k) x :=
    ((hdc.hasFDerivAt.const_mul _).sub (hds.hasFDerivAt.const_mul _)).fderiv
  rw [hterm, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← partialDeriv_apply, ← partialDeriv_apply, partialDeriv_fourierCos, partialDeriv_fourierSin,
    UnitAddTorus.torusCosCoeff_periodicPartialL,
    UnitAddTorus.torusSinCoeff_periodicPartialL, div_one]
  ring

theorem symmTrigSum_ae_eq_freqTrunc {d : ℕ} {m : ℕ} (S : Finset (Fin d → ℤ))
    (u : UnitAddTorus.PeriodicSobolev d 1 m) :
    toEucFun (UnitAddTorus.PeriodicSobolev.freqTrunc S u).val =ᵐ[torusMeasure d]
      symmTrigSum S u := by
  classical
  let T : UnitAddTorus (Fin d) → ℝ := fun z ↦
    ∑ k ∈ S ∪ S.image Neg.neg,
      (torusCosCoeff u.val k * (mFourier k z).re - torusSinCoeff u.val k * (mFourier k z).im)
  have hT_cont : Continuous T := by
    have hm : ∀ T0 : Finset (Fin d → ℤ), Continuous fun z : UnitAddTorus (Fin d) ↦
        ∑ k ∈ T0, (torusCosCoeff u.val k * (mFourier k z).re -
          torusSinCoeff u.val k * (mFourier k z).im) := fun T0 ↦ by
      induction T0 using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_const.mul (Complex.continuous_re.comp (mFourier a).continuous)).sub
          (continuous_const.mul (Complex.continuous_im.comp (mFourier a).continuous))).add ih
    exact hm (S ∪ S.image Neg.neg)
  have hT_mem : MemLp T 2 (UnitAddTorus.periodicBoxMeasure d 1) :=
    hT_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hcoe : (UnitAddTorus.PeriodicSobolev.freqTrunc S u).val = hT_mem.toLp T := by
    refine UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [UnitAddTorus.PeriodicSobolev.torusCosCoeff_freqTrunc,
        torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff zero_lt_one).1 hT_mem.coeFn_toLp) n]
      exact (torusCoeff_finset_realTrigSum' (S ∪ S.image Neg.neg) (mem_symmClosure_iff' S)
        (torusCosCoeff u.val) (torusSinCoeff u.val) (torusCosCoeff_neg _)
        (torusSinCoeff_neg _) n).1.symm
    · rw [UnitAddTorus.PeriodicSobolev.torusSinCoeff_freqTrunc,
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff zero_lt_one).1 hT_mem.coeFn_toLp) n]
      exact (torusCoeff_finset_realTrigSum' (S ∪ S.image Neg.neg) (mem_symmClosure_iff' S)
        (torusCosCoeff u.val) (torusSinCoeff u.val) (torusCosCoeff_neg _)
        (torusSinCoeff_neg _) n).2.symm
  rw [hcoe]
  have hL := coeFn_torusL2Equiv_symm (hT_mem.toLp T)
  have hR := (measurePreserving_torusProj d).quasiMeasurePreserving.ae hT_mem.coeFn_toLp
  filter_upwards [hL, hR] with x hxL hxR
  change ((torusL2Equiv d).symm (hT_mem.toLp T) : Euc d → ℝ) x = symmTrigSum S u x
  rw [hxL, hxR]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(mFourier_torusProj_re_im k x).1, (mFourier_torusProj_re_im k x).2]

private lemma tendsto_integral_mul_of_tendsto_L2 {d : ℕ}
    (fL : Finset (Fin d → ℤ) → Lp ℝ 2 (torusMeasure d))
    {fStar : Lp ℝ 2 (torusMeasure d)}
    (htend : Tendsto fL atTop (𝓝 fStar))
    {ψ : Euc d → ℝ} (hψ : IsPeriodicContDiff 0 ψ) :
    Tendsto (fun S ↦ ∫ x in unitCube d, (fL S x) * ψ x) atTop
      (𝓝 (∫ x in unitCube d, (fStar x) * ψ x)) := by
  let ψLp : Lp ℝ 2 (torusMeasure d) := (hψ.memLp 2).toLp ψ
  have hinner : ∀ S, ∫ x in unitCube d, (fL S x) * ψ x = ⟪fL S, ψLp⟫_ℝ := fun S ↦ by
    rw [← torusMeasure_eq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hψ.memLp 2).coeFn_toLp] with x hx
    dsimp only [ψLp]; simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hinnerStar : ∫ x in unitCube d, (fStar x) * ψ x = ⟪fStar, ψLp⟫_ℝ := by
    rw [← torusMeasure_eq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hψ.memLp 2).coeFn_toLp] with x hx
    dsimp only [ψLp]; simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  simp_rw [hinner, hinnerStar]
  exact htend.inner tendsto_const_nhds

theorem memPeriodicW1p_of_periodicSobolev {d : ℕ} {m : ℕ} (hm : 1 ≤ m)
    (u : UnitAddTorus.PeriodicSobolev d 1 m) :
    MemPeriodicW1p 2 (toEucFun u.val) ∧
    ∀ i : Fin d, (fun x ↦ periodicWeakGrad (toEucFun u.val) x i) =ᵐ[torusMeasure d]
      toEucFun (UnitAddTorus.periodicPartialL d 1 0 i (u.toLower hm)).val := by
  let u1 : UnitAddTorus.PeriodicSobolev d 1 1 := u.toLower hm
  let g : Euc d → Euc d := fun x ↦ WithLp.toLp 2 fun i : Fin d ↦
    toEucFun (UnitAddTorus.periodicPartialL d 1 0 i u1).val x
  have hg_mem_i : ∀ i : Fin d, MemLp (fun x ↦ g x i) 2 (torusMeasure d) := fun _ ↦
    memLp_toEucFun _
  have hg_mem : MemLp g 2 (torusMeasure d) := by
    have hsum : g = fun x ↦ ∑ i : Fin d, g x i • EuclideanSpace.single i (1 : ℝ) :=
      funext fun x ↦ euc_eq_sum_single (g x)
    have hfin : ∀ s : Finset (Fin d),
        MemLp (fun x ↦ ∑ i ∈ s, g x i • EuclideanSpace.single i (1 : ℝ)) 2 (torusMeasure d) :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact MemLp.zero
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hsc : MemLp (fun x ↦ g x a • EuclideanSpace.single a (1 : ℝ)) 2
              (torusMeasure d) := by
            let sc : ℝ →L[ℝ] Euc d :=
              (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single a (1 : ℝ))
            have hsc_aem : AEStronglyMeasurable
                (fun x ↦ g x a • EuclideanSpace.single a (1 : ℝ)) (torusMeasure d) :=
              sc.continuous.comp_aestronglyMeasurable (hg_mem_i a).aestronglyMeasurable
            refine ((hg_mem_i a).const_smul ‖EuclideanSpace.single a (1 : ℝ)‖).mono hsc_aem ?_
            exact ae_of_all _ fun x ↦ by
              rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
                mul_comm]
          exact hsc.add ih
    rw [hsum]; exact hfin Finset.univ
  have hu_mem : MemLp (toEucFun u1.val) 2 (torusMeasure d) := memLp_toEucFun _
  have hu_int : Integrable (toEucFun u1.val) (torusMeasure d) :=
    memLp_one_iff_integrable.mp (hu_mem.mono_exponent one_le_two)
  have hg_int : Integrable g (torusMeasure d) :=
    memLp_one_iff_integrable.mp (hg_mem.mono_exponent one_le_two)
  have hwg : HasPeriodicWeakGrad (toEucFun u1.val) g := by
    refine hasPeriodicWeakGrad_of_forall_partialDeriv hu_int hg_int fun φ hφ i ↦ ?_
    have htend_u : Tendsto (fun S : Finset (Fin d → ℤ) ↦
        (torusL2Equiv d).symm (UnitAddTorus.PeriodicSobolev.freqTrunc S u1).val)
        atTop (𝓝 ((torusL2Equiv d).symm u1.val)) := by
      simp_rw [← UnitAddTorus.PeriodicSobolev.toL2_apply]
      exact (torusL2Equiv d).symm.continuous.continuousAt.tendsto.comp <|
        UnitAddTorus.PeriodicSobolev.toL2.continuous.continuousAt.tendsto.comp
          (UnitAddTorus.PeriodicSobolev.tendsto_freqTrunc u1)
    have htend_gi : Tendsto (fun S : Finset (Fin d → ℤ) ↦
        (torusL2Equiv d).symm (UnitAddTorus.PeriodicSobolev.freqTrunc S
          (UnitAddTorus.periodicPartialL d 1 0 i u1)).val)
        atTop (𝓝 ((torusL2Equiv d).symm
          (UnitAddTorus.periodicPartialL d 1 0 i u1).val)) := by
      simp_rw [← UnitAddTorus.PeriodicSobolev.toL2_apply]
      exact (torusL2Equiv d).symm.continuous.continuousAt.tendsto.comp <|
        UnitAddTorus.PeriodicSobolev.toL2.continuous.continuousAt.tendsto.comp
          (UnitAddTorus.PeriodicSobolev.tendsto_freqTrunc _)
    have hL := tendsto_integral_mul_of_tendsto_L2
      (fun S ↦ (torusL2Equiv d).symm (UnitAddTorus.PeriodicSobolev.freqTrunc S u1).val)
      htend_u (hφ.partialDeriv_of_one i)
    have hR := tendsto_integral_mul_of_tendsto_L2
      (fun S ↦ (torusL2Equiv d).symm (UnitAddTorus.PeriodicSobolev.freqTrunc S
        (UnitAddTorus.periodicPartialL d 1 0 i u1)).val)
      htend_gi (hφ.of_le bot_le)
    have hR_neg : Tendsto (fun S : Finset (Fin d → ℤ) ↦
        -∫ x in unitCube d, ((torusL2Equiv d).symm (UnitAddTorus.PeriodicSobolev.freqTrunc S
          (UnitAddTorus.periodicPartialL d 1 0 i u1)).val x) * φ x)
        atTop (𝓝 (-∫ x in unitCube d, φ x * g x i)) := by
      simpa only [g, PiLp.toLp_apply, toEucFun, mul_comm (φ _)] using hR.neg
    have h_eq : ∀ S : Finset (Fin d → ℤ),
        ∫ x in unitCube d, ((torusL2Equiv d).symm
            (UnitAddTorus.PeriodicSobolev.freqTrunc S u1).val x) * partialDeriv i φ x =
        -∫ x in unitCube d, ((torusL2Equiv d).symm (UnitAddTorus.PeriodicSobolev.freqTrunc S
            (UnitAddTorus.periodicPartialL d 1 0 i u1)).val x) * φ x := by
      intro S
      have hsm := symmTrigSum_isPeriodicContDiff S u1
      have hwgS := hsm.hasPeriodicWeakGrad.integral_mul_partialDeriv hφ i
      simp_rw [gradient_apply_eq_partialDeriv, partialDeriv_symmTrigSum] at hwgS
      have haeL : (fun x ↦ ((torusL2Equiv d).symm
            (UnitAddTorus.PeriodicSobolev.freqTrunc S u1).val x) * partialDeriv i φ x) =ᵐ[
            torusMeasure d] fun x ↦ symmTrigSum S u1 x * partialDeriv i φ x :=
        (symmTrigSum_ae_eq_freqTrunc S u1).mono fun _ hx ↦ by
          dsimp only [toEucFun] at hx ⊢; rw [hx]
      have haeR : (fun x ↦ ((torusL2Equiv d).symm (UnitAddTorus.PeriodicSobolev.freqTrunc S
            (UnitAddTorus.periodicPartialL d 1 0 i u1)).val x) * φ x) =ᵐ[
            torusMeasure d]
          fun x ↦ symmTrigSum S (UnitAddTorus.periodicPartialL d 1 0 i u1) x *
            φ x := by
        have hp := symmTrigSum_ae_eq_freqTrunc S
          (UnitAddTorus.periodicPartialL d 1 0 i u1)
        exact hp.mono fun _ hx ↦ by dsimp only [toEucFun] at hx ⊢; rw [hx]
      rw [← torusMeasure_eq, integral_congr_ae haeL, integral_congr_ae haeR, torusMeasure_eq, hwgS]
      congr 1
      exact setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _
    exact tendsto_nhds_unique (hL.congr h_eq) hR_neg
  have hu1_val : u1.val = u.val := UnitAddTorus.PeriodicSobolev.val_toLower hm u
  rw [hu1_val] at hu_mem hwg
  have hu_w1p : MemPeriodicW1p 2 (toEucFun u.val) :=
    memPeriodicW1p_mk hu_mem hg_mem hwg
  refine ⟨hu_w1p, fun i ↦ ?_⟩
  have hae := hu_w1p.hasPeriodicWeakGrad.ae_eq hwg
  exact hae.mono fun x hx ↦ congrFun (congrArg WithLp.ofLp hx) i

theorem isPeriodicContDiff_partialDeriv {d : ℕ} {m : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff ((m + 1 : ℕ) : WithTop ℕ∞) f) (i : Fin d) :
    IsPeriodicContDiff (m : WithTop ℕ∞) (partialDeriv i f) := by
  refine ⟨?_, hf.2.partialDeriv_periodic i⟩
  have h1 : ContDiff ℝ (m : WithTop ℕ∞) (fderiv ℝ f) :=
    (hf.1.fderiv_right (by norm_cast : ((m : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞)))
  have h2 := h1.clm_apply (contDiff_const (c := EuclideanSpace.single i (1 : ℝ)))
  rw [show partialDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) from
    funext fun x ↦ partialDeriv_apply i f x]
  exact h2

theorem memPeriodicSobolev_of_isPeriodicContDiff {d : ℕ} :
    ∀ (m : ℕ) {f : Euc d → ℝ} (hf : IsPeriodicContDiff (m : WithTop ℕ∞) f),
      UnitAddTorus.MemPeriodicSobolev 1 m
        (torusL2Equiv d (((hf.of_le bot_le).memLp 2).toLp f))
  | 0, f, hf => by
      rw [UnitAddTorus.memPeriodicSobolev_iff]
      simpa only [pow_zero, one_mul, one_pow] using
        (UnitAddTorus.hasSum_norm_sq_periodicBoxMeasure zero_lt_one
          (torusL2Equiv d (((hf.of_le bot_le).memLp 2).toLp f))).summable
  | m + 1, f, hf => by
      have hf0 : IsPeriodicContDiff 0 f := hf.of_le bot_le
      have hf1 : IsPeriodicContDiff 1 f := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
      have hfm : IsPeriodicContDiff (m : WithTop ℕ∞) f :=
        hf.of_le (by exact_mod_cast Nat.le_succ m)
      have ih_f := memPeriodicSobolev_of_isPeriodicContDiff m hfm
      rw [UnitAddTorus.memPeriodicSobolev_iff] at ih_f ⊢
      let fL2 := torusL2Equiv d ((hf0.memLp 2).toLp f)
      have hcoord : ∀ i : Fin d, Summable fun k : Fin d → ℤ ↦
          (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m * (2 * Real.pi * (k i : ℝ)) ^ 2 *
            (torusCosCoeff fL2 k ^ 2 + torusSinCoeff fL2 k ^ 2) := by
        intro i
        have hdf := isPeriodicContDiff_partialDeriv hf i
        have ih_df := memPeriodicSobolev_of_isPeriodicContDiff m hdf
        rw [UnitAddTorus.memPeriodicSobolev_iff] at ih_df
        have hwg := hf1.hasPeriodicWeakGrad
        have hg_mem : MemLp (∇ f) 2 (torusMeasure d) := hf1.gradient_of_one.memLp 2
        have hcf := fun k ↦ hasPeriodicWeakGrad_fourier_coeff (hf0.memLp 2) hg_mem hwg i k
        let dfL2 := torusL2Equiv d (((hdf.of_le bot_le).memLp 2).toLp (partialDeriv i f))
        have hdf_eq : dfL2 =
            torusL2Equiv d ((memLp_coord hg_mem i).toLp fun x ↦ (∇ f x) i) :=
          torusL2Equiv_congr_ae _ _
            (ae_of_all _ fun x ↦ (gradient_apply_eq_partialDeriv f x i).symm)
        refine ih_df.congr fun k ↦ ?_
        obtain ⟨hc, hs⟩ := hcf k
        dsimp only at hc hs
        rw [← hdf_eq] at hc hs
        change (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m *
            (torusCosCoeff dfL2 k ^ 2 + torusSinCoeff dfL2 k ^ 2) = _
        rw [hc, hs]
        ring
      have hsum_grad : Summable fun k : Fin d → ℤ ↦
          (1 + UnitAddTorus.periodicFreqSq 1 k) ^ m * UnitAddTorus.periodicFreqSq 1 k *
            (torusCosCoeff fL2 k ^ 2 + torusSinCoeff fL2 k ^ 2) := by
        have hs := summable_sum (s := Finset.univ) fun i _ ↦ hcoord i
        refine hs.congr fun k ↦ ?_
        simp only [UnitAddTorus.periodicFreqSq_def, div_one, Finset.sum_mul, Finset.mul_sum]
      exact (ih_f.add hsum_grad).congr fun k ↦ by rw [pow_succ]; ring

theorem torusL2Equiv_partialDeriv {d m : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff ((m + 1 : ℕ) : WithTop ℕ∞) f) (i : Fin d) :
    let fSob : UnitAddTorus.PeriodicSobolev d 1 (m + 1) :=
      ⟨torusL2Equiv d (((hf.of_le bot_le).memLp 2).toLp f),
        memPeriodicSobolev_of_isPeriodicContDiff (m + 1) hf⟩
    (UnitAddTorus.periodicPartialL d 1 m i fSob).val =
      torusL2Equiv d ((((isPeriodicContDiff_partialDeriv hf i).of_le bot_le).memLp 2).toLp
        (partialDeriv i f)) := by
  intro fSob
  have hf1 := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m : (1 : WithTop ℕ∞) ≤ _)
  have hg_mem := hf1.gradient_of_one.memLp 2
  have hcf := fun k ↦ hasPeriodicWeakGrad_fourier_coeff ((hf.of_le bot_le).memLp 2) hg_mem
    hf1.hasPeriodicWeakGrad i k
  refine UnitAddTorus.eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [UnitAddTorus.torusCosCoeff_periodicPartialL, div_one]
    have heq : torusL2Equiv d ((((isPeriodicContDiff_partialDeriv hf i).of_le bot_le).memLp 2).toLp
          (partialDeriv i f)) =
        torusL2Equiv d ((memLp_coord hg_mem i).toLp fun x ↦ (∇ f x) i) :=
      torusL2Equiv_congr_ae _ _ (ae_of_all _ fun x ↦ (gradient_apply_eq_partialDeriv f x i).symm)
    rw [heq]; have hk := (hcf k).1; dsimp only [fSob] at hk ⊢; linarith
  · rw [UnitAddTorus.torusSinCoeff_periodicPartialL, div_one]
    have heq : torusL2Equiv d ((((isPeriodicContDiff_partialDeriv hf i).of_le bot_le).memLp 2).toLp
          (partialDeriv i f)) =
        torusL2Equiv d ((memLp_coord hg_mem i).toLp fun x ↦ (∇ f x) i) :=
      torusL2Equiv_congr_ae _ _ (ae_of_all _ fun x ↦ (gradient_apply_eq_partialDeriv f x i).symm)
    rw [heq]; have hk := (hcf k).2; dsimp only [fSob] at hk ⊢; linarith

private lemma ae_finset_sum_eq_helper {d : ℕ} (s : Finset (Fin d))
    (g : Fin d → Lp ℝ 2 (torusMeasure d)) :
    (↑(∑ i ∈ s, g i) : Euc d → ℝ) =ᵐ[torusMeasure d] fun x ↦ ∑ i ∈ s, (g i : Euc d → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 (torusMeasure d)).mono fun x hx ↦ by
      simp only [Finset.sum_empty]
      exact hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hadd := Lp.coeFn_add (g a) (∑ i ∈ s, g i)
    filter_upwards [hadd, ih] with x hxadd hxih
    rw [hxadd, Pi.add_apply, hxih, Finset.sum_insert ha]

theorem torusL2Equiv_laplacian {d m : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff ((m + 2 : ℕ) : WithTop ℕ∞) f) :
    let fSob : UnitAddTorus.PeriodicSobolev d 1 (m + 2) :=
      ⟨torusL2Equiv d (((hf.of_le bot_le).memLp 2).toLp f),
        memPeriodicSobolev_of_isPeriodicContDiff (m + 2) hf⟩
    (UnitAddTorus.periodicLaplacianL d 1 m fSob).val =
      torusL2Equiv d (((IsPeriodicContDiff.laplacian_periodic (n := 0)
        (hf.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)))).memLp 2).toLp (Δ f)) := by
  intro fSob
  have hf2 : IsPeriodicContDiff (2 : WithTop ℕ∞) f :=
    hf.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2))
  have hsum : (UnitAddTorus.periodicLaplacianL d 1 m fSob).val =
      ∑ i : Fin d, (UnitAddTorus.periodicSecondPartialL d 1 m i i fSob).val := by
    rw [← UnitAddTorus.sum_periodicSecondPartialL_eq_periodicLaplacianL fSob]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, UnitAddTorus.PeriodicSobolev.val_add, ih, Finset.sum_insert ha]
  rw [hsum]
  have hterm : ∀ i : Fin d,
      (UnitAddTorus.periodicSecondPartialL d 1 m i i fSob).val =
      torusL2Equiv d ((((isPeriodicContDiff_partialDeriv
        (isPeriodicContDiff_partialDeriv hf i) i).of_le bot_le).memLp 2).toLp
        (partialDeriv i (partialDeriv i f))) := fun i ↦ by
    rw [UnitAddTorus.periodicSecondPartialL_def, ContinuousLinearMap.comp_apply]
    have hp1 : (UnitAddTorus.periodicPartialL d 1 (m + 1) i fSob) =
        ⟨torusL2Equiv d ((((isPeriodicContDiff_partialDeriv hf i).of_le bot_le).memLp 2).toLp
          (partialDeriv i f)),
          memPeriodicSobolev_of_isPeriodicContDiff (m + 1)
            (isPeriodicContDiff_partialDeriv hf i)⟩ :=
      UnitAddTorus.PeriodicSobolev.ext (torusL2Equiv_partialDeriv hf i)
    rw [hp1]
    exact torusL2Equiv_partialDeriv (isPeriodicContDiff_partialDeriv hf i) i
  have hmap_sum :
      ∑ i : Fin d, torusL2Equiv d
          ((((isPeriodicContDiff_partialDeriv
            (isPeriodicContDiff_partialDeriv hf i) i).of_le bot_le).memLp 2).toLp
          (partialDeriv i (partialDeriv i f))) =
      torusL2Equiv d (((IsPeriodicContDiff.laplacian_periodic (n := 0)
        hf2).memLp 2).toLp (Δ f)) := by
    rw [← map_sum]
    congr 1
    refine Lp.ext ?_
    have hL : ((∑ i : Fin d, ((((isPeriodicContDiff_partialDeriv
          (isPeriodicContDiff_partialDeriv hf i) i).of_le bot_le).memLp 2).toLp
          (partialDeriv i (partialDeriv i f)) : Lp ℝ 2 (torusMeasure d)) :
          Lp ℝ 2 (torusMeasure d)) : Euc d → ℝ) =ᵐ[torusMeasure d]
        fun x ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i f) x := by
      have hae : ∀ i : Fin d, ((((((isPeriodicContDiff_partialDeriv
            (isPeriodicContDiff_partialDeriv hf i) i).of_le bot_le).memLp 2).toLp
            (partialDeriv i (partialDeriv i f)) : Lp ℝ 2 (torusMeasure d))) : Euc d → ℝ) =ᵐ[
            torusMeasure d] fun x ↦ partialDeriv i (partialDeriv i f) x :=
        fun i ↦ MemLp.coeFn_toLp _
      exact (ae_finset_sum_eq_helper Finset.univ _).trans
        ((ae_all_iff.mpr hae).mono fun x hx ↦ Finset.sum_congr rfl fun i _ ↦ hx i)
    have hR := (((IsPeriodicContDiff.laplacian_periodic (n := 0) hf2).memLp 2)).coeFn_toLp
    filter_upwards [hL, hR] with x hxL hxR
    rw [hxL, hxR]
    exact (laplacian_eq_sum_partialDeriv_of_contDiffAt hf2.1.contDiffAt).symm
  exact (Finset.sum_congr rfl fun i _ ↦ hterm i).trans hmap_sum

end FourierSobolevBridge

end Papers.arxiv_2604_00681
