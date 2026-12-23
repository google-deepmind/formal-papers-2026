/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim, Hung V. Tran, Yuming P. Zhang
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diogo A. Gomes, Xiaoqin Guo, Yeoneung Kim,
   Hung V. Tran, Yuming P. Zhang, "Newton's Method and Policy Iterations for Viscous
   Hamilton--Jacobi Equations", arXiv:2611.15678 (v2), https://arxiv.org/abs/2611.15678.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_15678.HeatMildSol

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Gradient
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Bielecki Existence and Smoothness for Linear Viscous Transport-Heat Equations

This module defines `HasContBoundedSpatialDerivs`, proves its closure under algebraic,
bilinear, Laplacian, smoothing, and heat Duhamel operations, establishes Bielecki
exponentially weighted contraction bounds for `heatMildSol`, proves
`uniform_limit_hasContBoundedSpatialDerivs`, constructs `C^k` classical solutions
(`exists_sol_viscousLin_of_spatial_Ck`) via simultaneous Picard iteration, and establishes
the initial-time derivative formula `solvesViscousLin_hasDerivWithinAt_zero`.
-/

namespace Papers.arxiv_2611_15678

open Filter Finset InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ContDiff Convolution InnerProductSpace NNReal Topology

public section

noncomputable section

private lemma bd_contDiff {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T k w) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ (k : ℕ) (fun y ↦ w y t) :=
  ((hasBoundedSpatialDerivs_iff _).mp hw).1 t ht

private lemma degree_mono_le' {d : ℕ} {α β : MultiIndex d} (h : α ≤ β) :
    α.degree ≤ β.degree := by
  simpa only [MultiIndex.degree_def] using Finset.sum_le_sum fun i _ ↦ h i

private lemma continuousOn_sum' {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset ι) {t : Set α} (f : ι → α → E)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Jointly Continuous `C_b^k` Spatial Regularity -/

/-- Jointly continuous and uniformly bounded spatial derivatives up to order `k` on
`ℝⁿ × [0, T]`. -/
def HasContBoundedSpatialDerivs (n : ℕ) (T : ℝ) (k : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : Prop :=
  HasBoundedSpatialDerivs n T k w ∧
    ∀ β ∈ MultiIndex.degreeLeFinset n k,
      ContinuousOn (Function.uncurry (spatialPartial β w)) (Set.univ ×ˢ Set.Icc 0 T)

theorem HasContBoundedSpatialDerivs.bounded {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasContBoundedSpatialDerivs n T k w) : HasBoundedSpatialDerivs n T k w :=
  hw.1

theorem hasContBoundedSpatialDerivs_iff {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    HasContBoundedSpatialDerivs n T k w ↔
      HasBoundedSpatialDerivs n T k w ∧
        ∀ β ∈ MultiIndex.degreeLeFinset n k,
          ContinuousOn (Function.uncurry (spatialPartial β w)) (Set.univ ×ˢ Set.Icc 0 T) :=
  Iff.rfl

theorem HasContBoundedSpatialDerivs.cont_partial {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasContBoundedSpatialDerivs n T k w) {β : MultiIndex n}
    (hβ : β ∈ MultiIndex.degreeLeFinset n k) :
    ContinuousOn (Function.uncurry (spatialPartial β w)) (Set.univ ×ˢ Set.Icc 0 T) :=
  hw.2 β hβ

theorem HasContBoundedSpatialDerivs.zero_fun (n : ℕ) (T : ℝ) (k : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HasContBoundedSpatialDerivs n T k (fun _ _ ↦ (0 : F)) := by
  refine ⟨HasBoundedSpatialDerivs.zero_fun n T k, fun β _ ↦
    (continuousOn_const (c := (0 : F))).congr ?_⟩
  rintro ⟨x, t⟩ _
  rw [Function.uncurry_apply_pair, spatialPartial_def]
  change β.partialDerivAlpha (0 : Euc n → F) x = 0
  rw [MultiIndex.partialDerivAlpha_zero_fun]

theorem HasContBoundedSpatialDerivs.mono {n : ℕ} {T : ℝ} {k₁ k₂ : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasContBoundedSpatialDerivs n T k₂ w) (hk : k₁ ≤ k₂) :
    HasContBoundedSpatialDerivs n T k₁ w :=
  ⟨hw.bounded.mono hk, fun β hβ ↦ hw.2 β (MultiIndex.mem_degreeLeFinset_iff.mpr
    ((MultiIndex.mem_degreeLeFinset_iff.mp hβ).trans hk))⟩

theorem HasContBoundedSpatialDerivs.cont_zero {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasContBoundedSpatialDerivs n T k w) :
    ContinuousOn (Function.uncurry w) (Set.univ ×ˢ Set.Icc 0 T) :=
  (hw.2 0 (MultiIndex.zero_mem_degreeLeFinset n k)).congr fun ⟨x, t⟩ _ ↦ by
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, spatialPartial_zero]

theorem HasContBoundedSpatialDerivs.congr {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w₁ w₂ : Euc n → ℝ → F}
    (hw₁ : HasContBoundedSpatialDerivs n T k w₁)
    (hxy : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, w₁ x t = w₂ x t) :
    HasContBoundedSpatialDerivs n T k w₂ :=
  ⟨hw₁.bounded.congr hxy, fun β hβ ↦ (hw₁.2 β hβ).congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ by
    dsimp only at ht ⊢
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, spatialPartial_def,
      spatialPartial_def]
    congr 1; funext y; exact (hxy y t ht).symm⟩

theorem HasContBoundedSpatialDerivs.of_clm {n : ℕ} {T : ℝ} {k : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {w : Euc n → ℝ → F} (hw : HasContBoundedSpatialDerivs n T k w) :
    HasContBoundedSpatialDerivs n T k (fun x t ↦ L (w x t)) :=
  ⟨hw.bounded.of_clm L, fun β hβ ↦ (L.continuous.comp_continuousOn (hw.2 β hβ)).congr <| by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht' : t ∈ Set.Icc 0 T := ht
    have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
    rw [Function.uncurry_apply_pair, Function.comp_apply, Function.uncurry_apply_pair]
    exact spatialPartial_clm L β
      ((bd_contDiff hw.bounded ht').of_le (by exact_mod_cast hβ_deg)) x⟩

theorem HasContBoundedSpatialDerivs.add {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasContBoundedSpatialDerivs n T k u) (hv : HasContBoundedSpatialDerivs n T k v) :
    HasContBoundedSpatialDerivs n T k (fun x t ↦ u x t + v x t) :=
  ⟨hu.bounded.add hv.bounded, fun β hβ ↦ ((hu.2 β hβ).add (hv.2 β hβ)).congr <| by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht' : t ∈ Set.Icc 0 T := ht
    have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
    rw [Function.uncurry_apply_pair, Pi.add_apply, Function.uncurry_apply_pair,
      Function.uncurry_apply_pair]
    exact spatialPartial_add β
      ((bd_contDiff hu.bounded ht').of_le (by exact_mod_cast hβ_deg)).contDiffAt
      ((bd_contDiff hv.bounded ht').of_le (by exact_mod_cast hβ_deg)).contDiffAt⟩

theorem HasContBoundedSpatialDerivs.const_smul {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {w : Euc n → ℝ → F}
    (hw : HasContBoundedSpatialDerivs n T k w) :
    HasContBoundedSpatialDerivs n T k (fun x t ↦ c • w x t) :=
  ⟨hw.bounded.const_smul c, fun β hβ ↦ ((hw.2 β hβ).const_smul c).congr <| by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht' : t ∈ Set.Icc 0 T := ht
    have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
    rw [Function.uncurry_apply_pair, Pi.smul_apply, Function.uncurry_apply_pair]
    exact spatialPartial_const_smul β c
      ((bd_contDiff hw.bounded ht').of_le (by exact_mod_cast hβ_deg)).contDiffAt⟩

theorem HasContBoundedSpatialDerivs.sub {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasContBoundedSpatialDerivs n T k u) (hv : HasContBoundedSpatialDerivs n T k v) :
    HasContBoundedSpatialDerivs n T k (fun x t ↦ u x t - v x t) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hu.add (hv.const_smul (-1))

theorem HasContBoundedSpatialDerivs.finset_sum {n : ℕ} {T : ℝ} {k : ℕ} {ι F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → Euc n → ℝ → F)
    (hf : ∀ i ∈ s, HasContBoundedSpatialDerivs n T k (f i)) :
    HasContBoundedSpatialDerivs n T k (fun x t ↦ ∑ i ∈ s, f i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasContBoundedSpatialDerivs.zero_fun n T k
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem HasContBoundedSpatialDerivs.partial_single {n : ℕ} {T : ℝ} {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasContBoundedSpatialDerivs n T (k + 1) w) (i : Fin n) :
    HasContBoundedSpatialDerivs n T k (spatialPartial (Pi.single i 1) w) := by
  refine ⟨hw.bounded.partial (Pi.single i 1) (by rw [degree_single_one (d := n) i]),
    fun β hβ ↦ ?_⟩
  have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  have hmem : β + Pi.single i 1 ∈ MultiIndex.degreeLeFinset n (k + 1) :=
    MultiIndex.mem_degreeLeFinset_iff.mpr
      (by rw [degree_add_eq, degree_single_one (d := n) i]; omega)
  refine (hw.2 (β + Pi.single i 1) hmem).congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, spatialPartial_def,
    spatialPartial_def, MultiIndex.partialDerivAlpha_add_single_inner β i
      ((bd_contDiff hw.bounded ht).of_le
        (by exact_mod_cast (by omega : β.degree + 1 ≤ k + 1))).contDiffAt]
  congr 1; funext y; exact spatialPartial_single_one i w y t

theorem HasContBoundedSpatialDerivs.spatialGradVec {n : ℕ} {T : ℝ} {k : ℕ} {w : Euc n → ℝ → ℝ}
    (hw : HasContBoundedSpatialDerivs n T (k + 1) w) :
    HasContBoundedSpatialDerivs n T k (spatialGradVec w) := by
  refine ⟨hw.bounded.spatialGradVec, fun β hβ ↦ ?_⟩
  have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  have hcoord : ContinuousOn (fun p : Euc n × ℝ ↦
      (WithLp.toLp 2 fun i : Fin n ↦ spatialPartial (β + Pi.single i 1) w p.1 p.2 : Euc n))
      (Set.univ ×ˢ Set.Icc 0 T) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    exact continuousOn_iff_continuous_domRestrict.mp (hw.2 (β + Pi.single i 1)
      (MultiIndex.mem_degreeLeFinset_iff.mpr
        (by rw [degree_add_eq, degree_single_one (d := n) i]; omega)))
  refine hcoord.congr ?_
  rintro ⟨x, t⟩ ⟨_, ht⟩
  have ht' : t ∈ Set.Icc 0 T := ht
  rw [Function.uncurry_apply_pair]
  exact spatialPartial_spatialGradVec β ((bd_contDiff hw.bounded ht').of_le
    (by exact_mod_cast (by omega : β.degree + 1 ≤ k + 1))) x

theorem HasContBoundedSpatialDerivs.laplacian {n : ℕ} {T : ℝ} {k : ℕ} {w : Euc n → ℝ → ℝ}
    (hw : HasContBoundedSpatialDerivs n T (k + 2) w) :
    HasContBoundedSpatialDerivs n T k (fun x t ↦ Laplacian.laplacian (fun y ↦ w y t) x) := by
  have hpart : ∀ i : Fin n, HasContBoundedSpatialDerivs n T k
      (spatialPartial (Pi.single i 2) w) := fun i ↦ by
    refine ((hw.partial_single i).partial_single i).congr fun x t ht ↦ ?_
    let e : MultiIndex n := Pi.single i 1
    have hcd : ContDiffAt ℝ ((e.degree + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ w y t) x := by
      rw [show e.degree = 1 from degree_single_one (d := n) i]
      exact ((bd_contDiff hw.bounded ht).of_le (by norm_cast; omega)).contDiffAt
    have hsum : e + Pi.single i 1 = Pi.single i 2 := by
      ext j; dsimp only [e]; by_cases hji : j = i <;> simp [hji]
    have heq : (fun y ↦ spatialPartial e w y t) =
        fun y ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y :=
      funext fun y ↦ spatialPartial_single_one i w y t
    rw [spatialPartial_def, show (fun y ↦ spatialPartial (Pi.single i 1) w y t) =
      fun y ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y from heq,
      ← MultiIndex.partialDerivAlpha_add_single_inner e i hcd, hsum]
    exact (spatialPartial_def (Pi.single i 2) w x t).symm
  exact (HasContBoundedSpatialDerivs.finset_sum Finset.univ
    (fun i ↦ spatialPartial (Pi.single i 2) w) fun i _ ↦ hpart i).congr fun x t ht ↦
      (laplacian_eq_sum_partialDeriv
        ((bd_contDiff hw.bounded ht).of_le (by norm_cast; omega)) x).symm

theorem HasContBoundedSpatialDerivs.bilinear {n : ℕ} {T : ℝ} {k : ℕ} {F₁ F₂ F₃ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] (B : F₁ →L[ℝ] F₂ →L[ℝ] F₃)
    {u : Euc n → ℝ → F₁} {v : Euc n → ℝ → F₂}
    (hu : HasContBoundedSpatialDerivs n T k u) (hv : HasContBoundedSpatialDerivs n T k v) :
    HasContBoundedSpatialDerivs n T k (fun x t ↦ B (u x t) (v x t)) := by
  refine ⟨hu.bounded.bilinear B hv.bounded, fun β hβ ↦ ?_⟩
  have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  have hsum_cont : ContinuousOn (fun p : Euc n × ℝ ↦ ∑ γ ∈ β.iicFinset,
      (β.choose γ : ℝ) • B (spatialPartial γ u p.1 p.2) (spatialPartial (β - γ) v p.1 p.2))
      (Set.univ ×ˢ Set.Icc 0 T) := by
    refine continuousOn_sum' β.iicFinset _ fun γ hγ ↦ ?_
    have hle := MultiIndex.mem_iicFinset_iff.mp hγ
    exact continuousOn_const.smul (B.continuous₂.comp_continuousOn
      ((hu.2 γ (MultiIndex.mem_degreeLeFinset_iff.mpr
          ((degree_mono_le' hle).trans hβ_deg))).prodMk
        (hv.2 (β - γ) (MultiIndex.mem_degreeLeFinset_iff.mpr
          (by rw [degree_sub_of_le hle]; exact (Nat.sub_le _ _).trans hβ_deg)))))
  refine hsum_cont.congr ?_
  rintro ⟨x, t⟩ ⟨_, ht⟩
  have ht' : t ∈ Set.Icc 0 T := ht
  rw [Function.uncurry_apply_pair]
  exact spatialPartial_bilinear B β
    ((bd_contDiff hu.bounded ht').of_le (by exact_mod_cast hβ_deg))
    ((bd_contDiff hv.bounded ht').of_le (by exact_mod_cast hβ_deg)) x

theorem HasContBoundedSpatialDerivs.inner_prod {n : ℕ} {T : ℝ} {k : ℕ}
    {u v : Euc n → ℝ → Euc n} (hu : HasContBoundedSpatialDerivs n T k u)
    (hv : HasContBoundedSpatialDerivs n T k v) :
    HasContBoundedSpatialDerivs n T k (fun x t ↦ inner ℝ (u x t) (v x t)) := by
  rw [show (fun x t ↦ inner ℝ (u x t) (v x t)) =
    fun x t ↦ (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) (u x t) (v x t) from
    funext fun x ↦ funext fun t ↦ by simp [innerSL_apply_apply]]
  exact hu.bilinear (innerSL ℝ) hv

theorem HasContBoundedSpatialDerivs.of_smoothOp {n r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (K : SmoothingKernel n r)
    {T θ : ℝ} (hθ : 1 ≤ θ) (k : ℕ) {w : Euc n → ℝ → F}
    (hw : HasContBoundedSpatialDerivs n T 0 w) :
    HasContBoundedSpatialDerivs n T k (smoothOp K θ w) := by
  obtain ⟨_, _, hs⟩ := lemma_6_2_smoothing n r 0 k (Nat.zero_le k) K le_rfl zero_lt_one
  exact ⟨((hasFiniteSpatialHolder_iff _).mp (hs T θ hθ w hw.bounded).1).1,
    fun β _ ↦ smoothOp_continuousOn_partial K (by linarith) hw.cont_zero hw.bounded β⟩

/-! ### Joint Continuity and Higher Spatial Regularity of `heatMildSol` -/

private lemma continuousOn_heatMildSol {n : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {Γ : Euc n → ℝ → ℝ} (hΓ_bd : HasBoundedSpatialDerivs n T 0 Γ)
    (hΓ_cont : ContinuousOn (Function.uncurry Γ) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry (heatMildSol ε Γ)) (Set.univ ×ˢ Set.Icc 0 T) := by
  let g : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ y (clampTime T (s / ε))
  let M_g : ℝ := ε⁻¹ * spatialNorm n T 0 Γ
  have hg_cont : Continuous (Function.uncurry g) :=
    continuous_rescaledClamped hT.le hε.ne' hΓ_cont
  have hg_bd : ∀ s y, |g s y| ≤ M_g := fun s y ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
    have hn := norm_le_spatialNorm hΓ_bd y (clampTime_mem_Icc hT.le (s / ε))
    rw [Real.norm_eq_abs] at hn
    exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hε).le
  let Ψ : ℝ × ℝ × Euc n → ℝ := fun q ↦
    TauCeti.heatCauchyPotential (g (q.2.1 - q.1)) q.1 q.2.2
  have hΨ_cont : Continuous Ψ := by
    rw [show Ψ = fun q : ℝ × ℝ × Euc n ↦
        ∫ y : Euc n, TauCeti.heatKernel 1 y * g (q.2.1 - q.1) (q.2.2 - √q.1 • y) from
      funext fun q ↦ by simp only [Ψ, TauCeti.heatCauchyPotential_def, smul_eq_mul]]
    exact continuous_of_dominated
      (bound := fun y : Euc n ↦ TauCeti.heatKernel 1 y * M_g)
      (fun q ↦ ((TauCeti.contDiff_heatKernel (E := Euc n) (t := 1) (k := 0)).continuous.mul
        (hg_cont.comp (by fun_prop : Continuous fun y : Euc n ↦
          (q.2.1 - q.1, q.2.2 - √q.1 • y)))).aestronglyMeasurable)
      (fun q ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos one_pos y)]
        exact mul_le_mul_of_nonneg_left (hg_bd _ _) (TauCeti.heatKernel_pos one_pos y).le)
      ((TauCeti.integrable_heatKernel one_pos).mul_const M_g)
      (ae_of_all _ fun y ↦ continuous_const.mul (hg_cont.comp (by fun_prop :
        Continuous fun q : ℝ × ℝ × Euc n ↦ (q.2.1 - q.1, q.2.2 - √q.1 • y))))
  let F : ℝ × Euc n → ℝ → ℝ := fun p r ↦
    (Set.Iic p.1).indicator (fun τ ↦ Ψ (τ, p.1, p.2)) r
  have hF_cont : Continuous fun p : ℝ × Euc n ↦ ∫ τ in (0 : ℝ)..(ε * T), F p τ := by
    rw [continuous_iff_continuousAt]; intro p₀
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M_g)
      (Eventually.of_forall fun p ↦ ((hΨ_cont.comp
        (by fun_prop : Continuous fun τ : ℝ ↦ (τ, p.1, p.2))).stronglyMeasurable.indicator
        measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ae_of_all _ fun τ _ ↦ (norm_indicator_le_norm_self _ _).trans
        (TauCeti.norm_heatCauchyPotential_le (fun y ↦ hg_bd _ y) τ p.2))
      intervalIntegrable_const ?_
    have hae_ne : ∀ᵐ τ ∂volume, τ ≠ p₀.1 := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hae_ne] with τ hτ _
    rcases lt_or_gt_of_ne hτ with hlt | hlt
    · refine ((hΨ_cont.comp (by fun_prop :
        Continuous fun p : ℝ × Euc n ↦ (τ, p.1, p.2))).continuousAt).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hlt)] with p hp
      exact Set.indicator_of_mem (Set.mem_Iic.mpr hp.le) _
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hlt)] with p hp
      exact Set.indicator_of_notMem (Set.notMem_Iic.mpr hp) _
  have hcomp_cont : ContinuousOn (fun p : Euc n × ℝ ↦
      ∫ τ in (0 : ℝ)..(ε * T), F (ε * p.2, p.1) τ) (Set.univ ×ˢ Set.Icc 0 T) :=
    (hF_cont.comp ((continuous_const.mul continuous_snd).prodMk continuous_fst)).continuousOn
  refine hcomp_cont.congr ?_
  rintro ⟨x, t⟩ ⟨_, ht⟩
  have ht' : t ∈ Set.Icc 0 T := ht
  have hcongr_hm : heatMildSol ε Γ x t = TauCeti.heatDuhamelPotential g (ε * t) x :=
    heatDuhamelPotential_congr_Ioo (mul_nonneg hε.le ht'.1) (fun s hs z ↦ by
      simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht' hs)]) x
  rw [Function.uncurry_apply_pair, hcongr_hm,
    TauCeti.heatDuhamelPotential_eq_integral_heatCauchyPotential (mul_nonneg hε.le ht'.1) x]
  have hsub : (∫ s in (0 : ℝ)..(ε * t), TauCeti.heatCauchyPotential (g s) (ε * t - s) x) =
      ∫ τ in (0 : ℝ)..(ε * t), TauCeti.heatCauchyPotential (g (ε * t - τ)) τ x := by
    simpa only [sub_self, sub_zero, sub_sub_cancel] using
      intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := ε * t)
        (fun τ ↦ TauCeti.heatCauchyPotential (g (ε * t - τ)) τ x) (ε * t)
  have hinter : Set.Ioc 0 (ε * T) ∩ Set.Iic (ε * t) = Set.Ioc 0 (ε * t) := by
    ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (mul_le_mul_of_nonneg_left ht'.2 hε.le)⟩, h2⟩⟩
  dsimp only
  rw [hsub, intervalIntegral.integral_of_le (mul_nonneg hε.le ht'.1),
    intervalIntegral.integral_of_le (mul_nonneg hε.le hT.le),
    MeasureTheory.setIntegral_indicator measurableSet_Iic, hinter]

private lemma fderiv_eq_sum_partialDeriv {n : ℕ} {f : Euc n → ℝ} (_hf : Differentiable ℝ f)
    (x : Euc n) :
    fderiv ℝ f x = ∑ i : Fin n, (PaperLib.Analysis.PDE.partialDeriv i f x) •
      (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) := by
  ext v
  have hproj : ∀ i : Fin n, (EuclideanSpace.proj (𝕜 := ℝ) i) v = v.ofLp i := fun _ ↦ rfl
  simp only [sum_apply, smul_apply, smul_eq_mul, hproj]
  conv_lhs => rw [euc_eq_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, PaperLib.Analysis.PDE.partialDeriv_apply]

private lemma contDiff_succ_of_partialDeriv {n m : ℕ} {f : Euc n → ℝ}
    (hf1 : Differentiable ℝ f)
    (hpartial : ∀ i : Fin n, ContDiff ℝ (m : ℕ) (PaperLib.Analysis.PDE.partialDeriv i f)) :
    ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f := by
  rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 by norm_cast, contDiff_succ_iff_fderiv]
  refine ⟨hf1, fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [show fderiv ℝ f = fun x ↦ ∑ i : Fin n, (PaperLib.Analysis.PDE.partialDeriv i f x) •
    (EuclideanSpace.proj (𝕜 := ℝ) i) from funext (fderiv_eq_sum_partialDeriv hf1)]
  exact ContDiff.sum fun i _ ↦ (hpartial i).smul contDiff_const

private lemma hasContBoundedSpatialDerivs_heatMildSol_one {n : ℕ} {T ε : ℝ} (hT : 0 < T)
    (hε : 0 < ε) {Γ : Euc n → ℝ → ℝ} (hΓ : HasContBoundedSpatialDerivs n T 0 Γ) :
    HasContBoundedSpatialDerivs n T 1 (heatMildSol ε Γ) := by
  have hΓ_bd0 := hΓ.bounded; have hΓ0_cont := hΓ.cont_zero
  let g : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ y (clampTime T (s / ε))
  have hg_cont := continuous_rescaledClamped hT.le hε.ne' hΓ0_cont
  have hg_bd_all : ∀ s y, ‖g s y‖ ≤ ε⁻¹ * spatialNorm n T 0 Γ := fun s y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    have hn := norm_le_spatialNorm hΓ_bd0 y (clampTime_mem_Icc hT.le (s / ε))
    rw [Real.norm_eq_abs] at hn
    exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hε).le
  have hcd1 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (1 : ℕ) (fun x ↦ heatMildSol ε Γ x t) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [show (fun x : Euc n ↦ heatMildSol ε Γ x 0) = 0 from funext fun x ↦ heatMildSol_zero _ _ x]
      exact contDiff_const
    · have hεt_pos : 0 < ε * t := mul_pos hε (lt_of_le_of_ne ht.1 (Ne.symm ht0))
      rw [show (fun x ↦ heatMildSol ε Γ x t) = TauCeti.heatDuhamelPotential g (ε * t) from
        funext fun y ↦ heatDuhamelPotential_congr_Ioo hεt_pos.le (fun s hs z ↦ by
          simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y]
      exact TauCeti.contDiff_heatDuhamelPotential hg_cont.stronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ hg_bd_all s y)
        hεt_pos
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_norm_spatialGradVec_heatMildSol_le n
  let M_bd : ℝ := max (spatialNorm n T 0 Γ * T)
    (C₁ * ε ^ (-1 / 2 : ℝ) * √T * spatialNorm n T 0 Γ)
  have hbd1 : HasBoundedSpatialDerivs n T 1 (heatMildSol ε Γ) := by
    rw [hasBoundedSpatialDerivs_iff]
    refine ⟨hcd1, M_bd, fun α hα x t ht ↦ ?_⟩
    have hα_deg := MultiIndex.mem_degreeLeFinset_iff.mp hα
    by_cases h0 : α.degree = 0
    · have hα0 := multiIndex_eq_zero_of_degree_eq_zero h0
      subst hα0; rw [spatialPartial_zero, Real.norm_eq_abs]
      exact ((norm_heatMildSol_le hε hΓ_bd0 x ht).trans
        (mul_le_mul_of_nonneg_left ht.2 (spatialNorm_nonneg _ _ _ _))).trans (le_max_left _ _)
    · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ α.degree)
      have hsub0 : α - Pi.single i 1 = 0 := multiIndex_eq_zero_of_degree_eq_zero (by
        have hd := congr_arg MultiIndex.degree (sub_single_add_single hi)
        rw [degree_add_eq, degree_single_one (d := n) i] at hd; omega)
      have hαeq : α = Pi.single i 1 := by
        have hs := sub_single_add_single hi; rw [hsub0, zero_add] at hs; exact hs.symm
      subst hαeq
      rw [spatialPartial_single_one, ← spatialGradVec_apply, Real.norm_eq_abs]
      have hcoord : |spatialGradVec (heatMildSol ε Γ) x t i| ≤
          ‖spatialGradVec (heatMildSol ε Γ) x t‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (spatialGradVec (heatMildSol ε Γ) x t) i
      have hrhs : C₁ * ε ^ (-1 / 2 : ℝ) * √t * spatialNorm n T 0 Γ ≤
          C₁ * ε ^ (-1 / 2 : ℝ) * √T * spatialNorm n T 0 Γ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2)
          (mul_nonneg hC₁.le (Real.rpow_nonneg hε.le _))) (spatialNorm_nonneg _ _ _ _)
      exact (hcoord.trans ((hgrad hT hε hΓ0_cont hΓ_bd0 x t ht).trans hrhs)).trans
        (le_max_right _ _)
  refine ⟨hbd1, fun β hβ ↦ ?_⟩
  have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
  by_cases h0 : β.degree = 0
  · have hβ0 := multiIndex_eq_zero_of_degree_eq_zero h0
    subst hβ0
    refine (continuousOn_heatMildSol hT hε hΓ_bd0 hΓ0_cont).congr ?_
    rintro ⟨x, t⟩ _
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, spatialPartial_zero]
  · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
    have hsub0 : β - Pi.single i 1 = 0 := multiIndex_eq_zero_of_degree_eq_zero (by
      have hd := congr_arg MultiIndex.degree (sub_single_add_single hi)
      rw [degree_add_eq, degree_single_one (d := n) i] at hd; omega)
    have hβeq : β = Pi.single i 1 := by
      have hs := sub_single_add_single hi; rw [hsub0, zero_add] at hs; exact hs.symm
    subst hβeq
    let eval_i : (Euc n →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    refine (eval_i.continuous.comp_continuousOn
      ((TauCeti.continuousOn_fderiv_heatDuhamelPotential hg_cont hg_bd_all).comp
        ((continuous_const.mul continuous_snd).prodMk continuous_fst).continuousOn
        fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ⟨mul_nonneg hε.le ht.1, Set.mem_univ _⟩)).congr ?_
    rintro ⟨x, t⟩ ⟨_, ht⟩
    rw [Function.uncurry_apply_pair, spatialPartial_single_one,
      PaperLib.Analysis.PDE.partialDeriv_apply]
    dsimp only [eval_i, Function.comp_apply, ContinuousLinearMap.apply_apply, Pi.mul_apply,
      Prod.fst, Prod.snd]
    rw [show (fun y ↦ heatMildSol ε Γ y t) = TauCeti.heatDuhamelPotential g (ε * t) from
      funext fun y ↦ heatDuhamelPotential_congr_Ioo (mul_nonneg hε.le ht.1) (fun s hs z ↦ by
        simp only [g, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y]

/-- Higher spatial regularity and continuity of the Duhamel heat solver:
if `Γ ∈ C_b^m` with jointly continuous spatial partials up to order `m`, then
`heatMildSol ε Γ ∈ C_b^{m+1}` with jointly continuous spatial partials up to order `m + 1`. -/
theorem hasContBoundedSpatialDerivs_heatMildSol {n : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∀ (m : ℕ) {Γ : Euc n → ℝ → ℝ}, HasContBoundedSpatialDerivs n T m Γ →
      HasContBoundedSpatialDerivs n T (m + 1) (heatMildSol ε Γ) := by
  intro m; induction m with
  | zero => intro Γ hΓ; exact hasContBoundedSpatialDerivs_heatMildSol_one hT hε hΓ
  | succ m ih =>
    intro Γ hΓ
    have h1 := hasContBoundedSpatialDerivs_heatMildSol_one hT hε (hΓ.mono (Nat.zero_le _))
    have hW : ∀ i : Fin n, HasContBoundedSpatialDerivs n T (m + 1)
        (heatMildSol ε (spatialPartial (Pi.single i 1) Γ)) := fun i ↦ ih (hΓ.partial_single i)
    have hcomm_i : ∀ i : Fin n, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ heatMildSol ε Γ y t) x =
          heatMildSol ε (spatialPartial (Pi.single i 1) Γ) x t := fun i x t ht ↦ by
      rw [← spatialPartial_single_one]
      exact partialDerivAlpha_heatMildSol hT hε hΓ.bounded hΓ.2 (Pi.single i 1)
        (MultiIndex.mem_degreeLeFinset_iff.mpr (by rw [degree_single_one (d := n) i]; omega))
        x t ht
    have hcd : ∀ t ∈ Set.Icc 0 T,
        ContDiff ℝ ((m + 1 + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ heatMildSol ε Γ x t) := fun t ht ↦
      contDiff_succ_of_partialDeriv ((bd_contDiff h1.bounded ht).differentiable (by norm_num))
        fun i ↦ by
          rw [show PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ heatMildSol ε Γ y t) =
            fun x ↦ heatMildSol ε (spatialPartial (Pi.single i 1) Γ) x t from
            funext fun x ↦ hcomm_i i x t ht]
          exact bd_contDiff (hW i).bounded ht
    have hbd : HasBoundedSpatialDerivs n T (m + 2) (heatMildSol ε Γ) :=
      hasBoundedSpatialDerivs_succ_of_partials hcd (h1.bounded.mono (Nat.zero_le _)) fun i ↦
        (hW i).bounded.congr fun x t ht ↦ (hcomm_i i x t ht).symm
    refine ⟨hbd, fun β hβ ↦ ?_⟩
    have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
    by_cases h0 : β.degree = 0
    · have hβ0 := multiIndex_eq_zero_of_degree_eq_zero h0
      subst hβ0; exact h1.2 0 (MultiIndex.zero_mem_degreeLeFinset n 1)
    · obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
      let γ : MultiIndex n := β - Pi.single i 1
      have hsplit : γ + Pi.single i 1 = β := sub_single_add_single hi
      have hγ_deg : γ.degree ≤ m + 1 := by
        have hd := congr_arg MultiIndex.degree hsplit
        rw [degree_add_eq, degree_single_one (d := n) i] at hd; omega
      refine ((hW i).2 γ (MultiIndex.mem_degreeLeFinset_iff.mpr hγ_deg)).congr
        fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_
      rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, spatialPartial_def,
        spatialPartial_def, ← hsplit, MultiIndex.partialDerivAlpha_add_single_inner γ i
          ((hcd t ht).of_le (by exact_mod_cast (by omega : γ.degree + 1 ≤ m + 2))).contDiffAt]
      congr 1; funext y; exact hcomm_i i y t ht

/-! ### Bielecki Exponentially Weighted Contraction Bounds -/

private lemma rpow_quarter_le_exp {u : ℝ} (hu : 0 ≤ u) :
    u ^ (1 / 4 : ℝ) ≤ Real.exp u := by
  by_cases hu1 : u ≤ 1
  · exact (Real.rpow_le_rpow hu hu1 (by norm_num)).trans_eq (Real.one_rpow _) |>.trans
      (Real.one_le_exp hu)
  · push Not at hu1
    have h1 := Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num : (1 / 4 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h1; linarith [Real.add_one_le_exp u]

private lemma exp_neg_mul_le_rpow_neg_quarter {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    Real.exp (-(μ * r)) ≤ μ ^ (-1 / 4 : ℝ) * r ^ (-1 / 4 : ℝ) := by
  have hprod := rpow_quarter_le_exp (mul_nonneg hμ.le hr.le)
  rw [Real.mul_rpow hμ.le hr.le] at hprod
  rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hμ.le, Real.rpow_neg hr.le,
    Real.exp_neg, ← mul_inv]
  exact inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hμ _) (Real.rpow_pos_of_pos hr _)) hprod

private lemma lam_div_eps_rpow {lam ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) :
    (lam / ε) ^ (-1 / 4 : ℝ) = lam ^ (-1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
  rw [div_eq_mul_inv, Real.mul_rpow hlam (inv_pos.mpr hε).le, Real.inv_rpow hε.le,
    ← Real.rpow_neg hε.le]; ring_nf

/-- Bielecki sup-norm estimate for `heatMildSol`:
if `|g(x, s)| ≤ A e^{λ s}` on `ℝⁿ × [0, T]`, then
`|heatMildSol ε g(x, t)| ≤ (4 / 3) T^{3/4} λ^{-1/4} A e^{λ t}` independently of `ε`. -/
theorem abs_heatMildSol_bielecki_le {n : ℕ} {T ε lam A : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hlam : 0 < lam) (hA : 0 ≤ A)
    {g : Euc n → ℝ → ℝ} (hg : ∀ x : Euc n, ∀ s ∈ Set.Icc 0 T, |g x s| ≤ A * Real.exp (lam * s))
    (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |heatMildSol ε g x t| ≤
      (4 / 3 : ℝ) * T ^ (3 / 4 : ℝ) * lam ^ (-1 / 4 : ℝ) * A * Real.exp (lam * t) := by
  by_cases ht0 : t = 0
  · subst ht0; simp only [heatMildSol_zero, abs_zero]; positivity
  · have hτ_pos : 0 < ε * t := mul_pos hε (lt_of_le_of_ne ht.1 (Ne.symm ht0))
    let f : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * g y (clampTime T (s / ε))
    have hcongr : heatMildSol ε g x t = TauCeti.heatDuhamelPotential f (ε * t) x :=
      heatDuhamelPotential_congr_Ioo hτ_pos.le (fun s hs z ↦ by
        simp only [f, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) x
    rw [hcongr, TauCeti.heatDuhamelPotential_def]
    let K_bd : ℝ := (A * Real.exp (lam * t)) * ε⁻¹ * (lam / ε) ^ (-1 / 4 : ℝ)
    have hint : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (ε * t)),
        ‖(TauCeti.heatKernel (ε * t - s) ⋆ f s) x‖ ≤ K_bd * (ε * t - s) ^ (-1 / 4 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hae_ne : ∀ᵐ s ∂volume, s ≠ ε * t := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hae_ne] with s hs_ne hs_mem
      have hs_oo : s ∈ Set.Ioo 0 (ε * t) := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
      have hrs : 0 < ε * t - s := sub_pos.mpr hs_oo.2
      have hse_mem := rescaled_mem_Icc hε ht hs_oo
      have hconv : ‖(TauCeti.heatKernel (ε * t - s) ⋆ f s) x‖ ≤
          ε⁻¹ * (A * Real.exp (lam * (s / ε))) := by
        rw [← TauCeti.heatCauchyPotential_eq_convolution (f s) hrs x]
        refine TauCeti.norm_heatCauchyPotential_le (fun y ↦ ?_) (ε * t - s) x
        dsimp only [f]
        rw [clampTime_eq_of_mem_Icc hse_mem, Real.norm_eq_abs, abs_mul,
          abs_of_pos (inv_pos.mpr hε)]
        exact mul_le_mul_of_nonneg_left (hg y (s / ε) hse_mem) (inv_pos.mpr hε).le
      have hexp_eq : Real.exp (lam * (s / ε)) =
          Real.exp (lam * t) * Real.exp (-((lam / ε) * (ε * t - s))) := by
        rw [← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
      have hle_exp := exp_neg_mul_le_rpow_neg_quarter (div_pos hlam hε) hrs
      calc
        ‖(TauCeti.heatKernel (ε * t - s) ⋆ f s) x‖
          ≤ ε⁻¹ * (A * Real.exp (lam * (s / ε))) := hconv
        _ = (A * Real.exp (lam * t)) * ε⁻¹ * Real.exp (-((lam / ε) * (ε * t - s))) := by
            rw [hexp_eq]; ring
        _ ≤ (A * Real.exp (lam * t)) * ε⁻¹ *
              ((lam / ε) ^ (-1 / 4 : ℝ) * (ε * t - s) ^ (-1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_exp
              (mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (inv_pos.mpr hε).le)
        _ = K_bd * (ε * t - s) ^ (-1 / 4 : ℝ) := by dsimp only [K_bd]; ring
    have hnorm_bd := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
      (a := 0) (b := ε * t) (K := K_bd) (u := -1 / 4) (by norm_num) hτ_pos.le hint
    rw [Real.norm_eq_abs, sub_zero, show (-(1 : ℝ) / 4 + 1) = 3 / 4 by norm_num] at hnorm_bd
    have hε_pow : ε⁻¹ * ε ^ (1 / 4 : ℝ) * ε ^ (3 / 4 : ℝ) = 1 := by
      rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε, ← Real.rpow_add hε]; norm_num
    calc
      |∫ s in (0 : ℝ)..(ε * t), (TauCeti.heatKernel (ε * t - s) ⋆ f s) x|
        ≤ K_bd * ((ε * t) ^ (3 / 4 : ℝ) / (3 / 4 : ℝ)) := hnorm_bd
      _ = (4 / 3 : ℝ) * t ^ (3 / 4 : ℝ) * lam ^ (-1 / 4 : ℝ) * A * Real.exp (lam * t) := by
          dsimp only [K_bd]; rw [lam_div_eps_rpow hlam.le hε, Real.mul_rpow hε.le ht.1]
          calc
            _ = (4 / 3 : ℝ) * t ^ (3 / 4 : ℝ) * lam ^ (-1 / 4 : ℝ) * A * Real.exp (lam * t) *
                (ε⁻¹ * ε ^ (1 / 4 : ℝ) * ε ^ (3 / 4 : ℝ)) := by ring
            _ = _ := by rw [hε_pow, mul_one]
      _ ≤ (4 / 3 : ℝ) * T ^ (3 / 4 : ℝ) * lam ^ (-1 / 4 : ℝ) * A * Real.exp (lam * t) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow ht.1 ht.2 (by norm_num)) (by norm_num))
              (Real.rpow_nonneg hlam.le _)) hA) (Real.exp_pos _).le

/-- Bielecki spatial-gradient estimate for `heatMildSol`:
there is `C > 0` depending only on `n` such that if `g` is jointly continuous and
`|g(x, s)| ≤ A e^{λ s}` on `ℝⁿ × [0, T]`, then
`‖D (heatMildSol ε g)(x, t)‖ ≤ C ε^{-1/2} T^{1/4} λ^{-1/4} A e^{λ t}`. -/
theorem exists_norm_spatialGradVec_heatMildSol_bielecki_le (n : ℕ) :
    ∃ C > 0, ∀ {T ε lam A : ℝ}, 0 < T → 0 < ε → 0 < lam → 0 ≤ A →
      ∀ {g : Euc n → ℝ → ℝ}, ContinuousOn (Function.uncurry g) (Set.univ ×ˢ Set.Icc 0 T) →
      (∀ x : Euc n, ∀ s ∈ Set.Icc 0 T, |g x s| ≤ A * Real.exp (lam * s)) →
      ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
        ‖spatialGradVec (heatMildSol ε g) x t‖ ≤
          C * ε ^ (-1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) * lam ^ (-1 / 4 : ℝ) * A * Real.exp (lam * t) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := Euc n) 1
  let C : ℝ := max (4 * C₀) 1
  refine ⟨C, zero_lt_one.trans_le (le_max_right _ _),
    fun {T ε lam A} hT hε hlam hA {g} hg_cont hg_bd x t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : spatialGradVec (heatMildSol ε g) x 0 = 0 := by
      ext i
      simp only [spatialGradVec_apply, PiLp.zero_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
        heatMildSol_zero]
      change (fderiv ℝ (fun _ : Euc n ↦ (0 : ℝ)) x) _ = 0; simp
    rw [h0, norm_zero]; positivity
  · have hτ_pos : 0 < ε * t := mul_pos hε (lt_of_le_of_ne ht.1 (Ne.symm ht0))
    let f : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * g y (clampTime T (s / ε))
    have hcongr_fn : (fun y ↦ heatMildSol ε g y t) = TauCeti.heatDuhamelPotential f (ε * t) :=
      funext fun y ↦ heatDuhamelPotential_congr_Ioo hτ_pos.le (fun s hs z ↦ by
        simp only [f, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) y
    have hf_glob : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
        ‖f s y‖ ≤ ε⁻¹ * (A * Real.exp (lam * T)) :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ by
        dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
        have hcm := clampTime_mem_Icc hT.le (s / ε)
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcm.2 hlam.le)
        exact mul_le_mul_of_nonneg_left
          ((hg_bd y _ hcm).trans (mul_le_mul_of_nonneg_left hexp hA)) (inv_pos.mpr hε).le
    have hiter_pt := congr_fun (TauCeti.iteratedFDeriv_heatDuhamelPotential
      (continuous_rescaledClamped hT.le hε.ne' hg_cont).stronglyMeasurable
      hf_glob hτ_pos (k := 1) le_rfl) x
    have hnorm_fd : ‖fderiv ℝ (TauCeti.heatDuhamelPotential f (ε * t)) x‖ ≤
        ‖iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential f (ε * t)) x‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [← iteratedFDeriv_one_apply (fun _ ↦ v)]
        simpa only [Fin.prod_univ_one] using
          (iteratedFDeriv ℝ 1 (TauCeti.heatDuhamelPotential f (ε * t)) x).le_opNorm (fun _ ↦ v)
    let K_bd : ℝ := (C / 4) * (A * Real.exp (lam * t)) * ε⁻¹ * (lam / ε) ^ (-1 / 4 : ℝ)
    have hC0_le : C₀ ≤ C / 4 := by have : 4 * C₀ ≤ C := le_max_left _ _; linarith
    have hint : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (ε * t)),
        ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ f s) x‖ ≤
          K_bd * (ε * t - s) ^ (-3 / 4 : ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hae_ne : ∀ᵐ s ∂volume, s ≠ ε * t := ae_iff.mpr (by simp [measure_singleton])
      filter_upwards [hae_ne] with s hs_ne hs_mem
      have hs_oo : s ∈ Set.Ioo 0 (ε * t) := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
      have hrs : 0 < ε * t - s := sub_pos.mpr hs_oo.2
      have hse_mem := rescaled_mem_Icc hε ht hs_oo
      have hf_bd : ∀ᵐ y : Euc n, ‖f s y‖ ≤ ε⁻¹ * (A * Real.exp (lam * (s / ε))) :=
        ae_of_all _ fun y ↦ by
          dsimp only [f]; rw [clampTime_eq_of_mem_Icc hse_mem, Real.norm_eq_abs, abs_mul,
            abs_of_pos (inv_pos.mpr hε)]
          exact mul_le_mul_of_nonneg_left (hg_bd y (s / ε) hse_mem) (inv_pos.mpr hε).le
      have hK1 := hC₀ (ε * t - s) hrs; simp only [Nat.cast_one] at hK1
      have hK1' : (∫ z : Euc n, ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s)) z‖) ≤
          (C / 4) * (ε * t - s) ^ (-1 / 2 : ℝ) := by
        simpa only [neg_div] using hK1.trans (mul_le_mul_of_nonneg_right hC0_le
          (Real.rpow_nonneg hrs.le (-(1 : ℝ) / 2)))
      have hexp_eq : Real.exp (lam * (s / ε)) =
          Real.exp (lam * t) * Real.exp (-((lam / ε) * (ε * t - s))) := by
        rw [← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
      have hrpow_comb : (ε * t - s) ^ (-1 / 2 : ℝ) * (ε * t - s) ^ (-1 / 4 : ℝ) =
          (ε * t - s) ^ (-3 / 4 : ℝ) := by rw [← Real.rpow_add hrs]; congr 1; norm_num
      calc
        ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ f s) x‖
          ≤ ((C / 4) * (ε * t - s) ^ (-1 / 2 : ℝ)) * (ε⁻¹ * (A * Real.exp (lam * (s / ε)))) :=
            (TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hrs hf_bd 1 x).trans
              (mul_le_mul_of_nonneg_right hK1' (by positivity))
        _ = (C / 4) * (ε * t - s) ^ (-1 / 2 : ℝ) * (A * Real.exp (lam * t)) * ε⁻¹ *
              Real.exp (-((lam / ε) * (ε * t - s))) := by rw [hexp_eq]; ring
        _ ≤ (C / 4) * (ε * t - s) ^ (-1 / 2 : ℝ) * (A * Real.exp (lam * t)) * ε⁻¹ *
              ((lam / ε) ^ (-1 / 4 : ℝ) * (ε * t - s) ^ (-1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (exp_neg_mul_le_rpow_neg_quarter (div_pos hlam hε) hrs)
              (by positivity)
        _ = K_bd * ((ε * t - s) ^ (-1 / 2 : ℝ) * (ε * t - s) ^ (-1 / 4 : ℝ)) := by
            dsimp only [K_bd]; ring
        _ = K_bd * (ε * t - s) ^ (-3 / 4 : ℝ) := by rw [hrpow_comb]
    have hnorm_int := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
      (a := 0) (b := ε * t) (K := K_bd) (u := -3 / 4) (by norm_num) hτ_pos.le hint
    rw [sub_zero, show (-(3 : ℝ) / 4 + 1) = 1 / 4 by norm_num] at hnorm_int
    have hε_pow : ε⁻¹ * ε ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) = ε ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_neg_one ε, ← Real.rpow_add hε, ← Real.rpow_add hε]; congr 1; norm_num
    calc
      ‖spatialGradVec (heatMildSol ε g) x t‖
        ≤ ‖∫ s in (0 : ℝ)..(ε * t),
            iteratedFDeriv ℝ 1 (TauCeti.heatKernel (ε * t - s) ⋆ f s) x‖ := by
          rw [norm_spatialGradVec_eq_fderiv, hcongr_fn, ← hiter_pt]; exact hnorm_fd
      _ ≤ K_bd * ((ε * t) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ)) := hnorm_int
      _ = C * ε ^ (-1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) * lam ^ (-1 / 4 : ℝ) * A * Real.exp (lam * t) := by
          dsimp only [K_bd]; rw [lam_div_eps_rpow hlam.le hε, Real.mul_rpow hε.le ht.1]
          calc
            _ = C * (ε⁻¹ * ε ^ (1 / 4 : ℝ) * ε ^ (1 / 4 : ℝ)) * t ^ (1 / 4 : ℝ) *
                lam ^ (-1 / 4 : ℝ) * A * Real.exp (lam * t) := by ring
            _ = _ := by rw [hε_pow]
      _ ≤ C * ε ^ (-1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) * lam ^ (-1 / 4 : ℝ) * A * Real.exp (lam * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by norm_num))
              (mul_nonneg (zero_lt_one.trans_le (le_max_right _ _)).le
                (Real.rpow_nonneg hε.le _)))
            (Real.rpow_nonneg hlam.le _)) hA) (Real.exp_pos _).le

/-! ### Uniform Limit Theorem and Simultaneous `C^k` Picard Existence -/

private lemma norm_proj_le_one (n : ℕ) (i : Fin n) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul]
    have hp : (EuclideanSpace.proj (𝕜 := ℝ) i : Euc n →L[ℝ] ℝ) v = v.ofLp i := rfl
    rw [hp]; simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma geom_cauchy_tail_le {a : ℕ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hcau : ∀ m : ℕ, |a (m + 1) - a m| ≤ M * (1 / 2 : ℝ) ^ m) (m j : ℕ) :
    |a (m + j) - a m| ≤ 2 * M * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show m + (j + 1) = m + j + 1 by omega]
    have htri : |a (m + j + 1) - a m| ≤ |a (m + j + 1) - a (m + j)| + |a (m + j) - a m| := by
      rw [show a (m + j + 1) - a m = (a (m + j + 1) - a (m + j)) + (a (m + j) - a m) by ring]
      exact abs_add_le _ _
    have hstep := hcau (m + j)
    calc
      |a (m + j + 1) - a m|
        ≤ M * (1 / 2 : ℝ) ^ (m + j) +
            2 * M * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + j)) := htri.trans (add_le_add hstep ih)
      _ = 2 * M * ((1 / 2 : ℝ) ^ m - (1 / 2 : ℝ) ^ (m + j + 1)) := by
          rw [show (1 / 2 : ℝ) ^ (m + j + 1) = (1 / 2 : ℝ) ^ (m + j) * (1 / 2 : ℝ) by rw [pow_succ]]
          ring

private lemma heatMildSol_sub {n : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {Γ₁ Γ₂ : Euc n → ℝ → ℝ}
    (h1_bd : HasBoundedSpatialDerivs n T 0 Γ₁)
    (h1_cont : ContinuousOn (Function.uncurry Γ₁) (Set.univ ×ˢ Set.Icc 0 T))
    (h2_bd : HasBoundedSpatialDerivs n T 0 Γ₂)
    (h2_cont : ContinuousOn (Function.uncurry Γ₂) (Set.univ ×ˢ Set.Icc 0 T))
    (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    heatMildSol ε Γ₁ x t - heatMildSol ε Γ₂ x t =
      heatMildSol ε (fun y s ↦ Γ₁ y s - Γ₂ y s) x t := by
  by_cases ht0 : t = 0
  · subst ht0; simp only [heatMildSol_zero, sub_self]
  · have hτ0 : 0 ≤ ε * t := mul_nonneg hε.le ht.1
    let g₁ : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ₁ y (clampTime T (s / ε))
    let g₂ : ℝ → Euc n → ℝ := fun s y ↦ ε⁻¹ * Γ₂ y (clampTime T (s / ε))
    have hg₁_b : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
        ‖g₁ s y‖ ≤ ε⁻¹ * spatialNorm n T 0 Γ₁ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
        have hn := norm_le_spatialNorm h1_bd y (clampTime_mem_Icc hT.le (s / ε))
        rw [Real.norm_eq_abs] at hn
        exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hε).le
    have hg₂_b : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 (ε * t)), ∀ᵐ y : Euc n,
        ‖(-1 : ℝ) • g₂ s y‖ ≤ ε⁻¹ * spatialNorm n T 0 Γ₂ :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun s _ ↦ ae_of_all _ fun y ↦ by
        rw [neg_one_smul, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε)]
        have hn := norm_le_spatialNorm h2_bd y (clampTime_mem_Icc hT.le (s / ε))
        rw [Real.norm_eq_abs] at hn
        exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hε).le
    have hg₂_m : StronglyMeasurable (Function.uncurry fun s y ↦ (-1 : ℝ) • g₂ s y) := by
      have heq : Function.uncurry (fun s y ↦ (-1 : ℝ) • g₂ s y) = (-1 : ℝ) • Function.uncurry g₂ :=
        rfl
      rw [heq]
      exact
        (continuous_rescaledClamped hT.le hε.ne' h2_cont).stronglyMeasurable.const_smul _
    have hadd := TauCeti.heatDuhamelPotential_add
      (continuous_rescaledClamped hT.le hε.ne' h1_cont).stronglyMeasurable hg₁_b hg₂_m hg₂_b hτ0 x
    have hc1 : heatMildSol ε Γ₁ x t = TauCeti.heatDuhamelPotential g₁ (ε * t) x :=
      heatDuhamelPotential_congr_Ioo hτ0 (fun s hs z ↦ by
        simp only [g₁, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) x
    have hc2 : heatMildSol ε Γ₂ x t = TauCeti.heatDuhamelPotential g₂ (ε * t) x :=
      heatDuhamelPotential_congr_Ioo hτ0 (fun s hs z ↦ by
        simp only [g₂, clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]) x
    have hc3 : heatMildSol ε (fun y s ↦ Γ₁ y s - Γ₂ y s) x t =
        TauCeti.heatDuhamelPotential (g₁ + (-1 : ℝ) • g₂) (ε * t) x :=
      heatDuhamelPotential_congr_Ioo hτ0 (fun s hs z ↦ by
        dsimp only [g₁, g₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [clampTime_eq_of_mem_Icc (rescaled_mem_Icc hε ht hs)]; ring) x
    have hfun_eq : (fun s y ↦ (-1 : ℝ) • (ε⁻¹ * Γ₂ y (clampTime T (s / ε)))) =
        (-1 : ℝ) • fun s y ↦ ε⁻¹ * Γ₂ y (clampTime T (s / ε)) := rfl
    dsimp only [g₁, g₂] at hc1 hc2 hc3 hadd
    rw [hfun_eq] at hadd
    rw [hc1, hc2, hc3, hadd, TauCeti.heatDuhamelPotential_smul (-1 : ℝ) g₂ (ε * t) x,
      neg_one_smul, sub_eq_add_neg]

/-- Uniform limit theorem for `HasContBoundedSpatialDerivs`: if a sequence `(uSeq m)` in
`C_b^k` with jointly continuous spatial partials is uniformly Cauchy with vanishing tail bound
`tail m → 0` in all derivatives `|α| ≤ k`, then it converges in `C_b^k` to a limit `h`
satisfying `HasContBoundedSpatialDerivs n T k h` and the same tail error bound `≤ tail m`. -/
theorem uniform_limit_hasContBoundedSpatialDerivs {n k : ℕ} {T : ℝ} (hk : 1 ≤ k)
    (uSeq : ℕ → Euc n → ℝ → ℝ) (hu_bd : ∀ m, HasContBoundedSpatialDerivs n T k (uSeq m))
    {tail : ℕ → ℝ} (htail_tend : Tendsto tail atTop (𝓝 0))
    (hcau : ∀ m j : ℕ, ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      |spatialPartial α (uSeq (m + j)) x t - spatialPartial α (uSeq m) x t| ≤ tail m) :
    ∃ h : Euc n → ℝ → ℝ, HasContBoundedSpatialDerivs n T k h ∧
      ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ∀ m : ℕ,
        |spatialPartial α (uSeq m) x t - spatialPartial α h x t| ≤ tail m := by
  have hcau_seq : ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      CauchySeq (fun m ↦ spatialPartial α (uSeq m) x t) := fun α hα x t ht ↦ by
    rw [Metric.cauchySeq_iff]; intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_tend (δ / 2) (half_pos hδ)
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hp_le := hcau N (p - N) α hα x t ht
    have hq_le := hcau N (q - N) α hα x t ht
    rw [Nat.add_sub_cancel' hp] at hp_le; rw [Nat.add_sub_cancel' hq] at hq_le
    have htailN : tail N < δ / 2 := by
      have hn := hN N le_rfl; rw [Real.dist_eq, sub_zero] at hn
      exact lt_of_le_of_lt (le_abs_self _) hn
    rw [Real.dist_eq]
    calc
      |spatialPartial α (uSeq p) x t - spatialPartial α (uSeq q) x t|
        ≤ |spatialPartial α (uSeq p) x t - spatialPartial α (uSeq N) x t| +
            |spatialPartial α (uSeq q) x t - spatialPartial α (uSeq N) x t| := by
          rw [show spatialPartial α (uSeq p) x t - spatialPartial α (uSeq q) x t =
            (spatialPartial α (uSeq p) x t - spatialPartial α (uSeq N) x t) -
              (spatialPartial α (uSeq q) x t - spatialPartial α (uSeq N) x t) by ring]
          exact abs_sub _ _
      _ ≤ tail N + tail N := add_le_add hp_le hq_le
      _ < δ / 2 + δ / 2 := add_lt_add htailN htailN
      _ = δ := add_halves δ
  let g : MultiIndex n → Euc n → ℝ → ℝ := fun α x t ↦
    limUnder atTop (fun m ↦ spatialPartial α (uSeq m) x t)
  have htend : ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun m ↦ spatialPartial α (uSeq m) x t) atTop (𝓝 (g α x t)) := fun α hα x t ht ↦ by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcau_seq α hα x t ht)
    have hlim : g α x t = L := hL.limUnder_eq
    simpa only [hlim] using hL
  have hdiff_lim : ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, ∀ m : ℕ,
      |spatialPartial α (uSeq m) x t - g α x t| ≤ tail m := fun α hα x t ht m ↦ by
    have hconst : Tendsto (fun _ : ℕ ↦ spatialPartial α (uSeq m) x t) atTop
        (𝓝 (spatialPartial α (uSeq m) x t)) := tendsto_const_nhds
    refine le_of_tendsto ((hconst.sub ((htend α hα x t ht).comp
      (tendsto_add_atTop_nat m))).abs) (Eventually.of_forall fun j ↦ ?_)
    rw [Function.comp_apply, add_comm j m, abs_sub_comm]; exact hcau m j α hα x t ht
  have hg_cont : ∀ α ∈ MultiIndex.degreeLeFinset n k,
      ContinuousOn (Function.uncurry (g α)) (Set.univ ×ˢ Set.Icc 0 T) := fun α hα ↦ by
    have hunif : TendstoUniformlyOn
        (fun m (p : Euc n × ℝ) ↦ spatialPartial α (uSeq m) p.1 p.2)
        (fun p ↦ g α p.1 p.2) atTop (Set.univ ×ˢ Set.Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
      obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp htail_tend δ hδ
      refine eventually_atTop.mpr ⟨m₀, fun m hm p hp ↦ ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      have htm := hm₀ m hm; rw [Real.dist_eq, sub_zero] at htm
      exact (hdiff_lim α hα p.1 p.2 hp.2 m).trans_lt ((le_abs_self _).trans_lt htm)
    exact hunif.continuousOn (Filter.Eventually.of_forall (p := fun m : ℕ ↦
      ContinuousOn (Function.uncurry (spatialPartial α (uSeq m))) (Set.univ ×ˢ Set.Icc 0 T))
      fun m ↦ (hu_bd m).2 α hα).frequently
  have hg_fderiv : ∀ t ∈ Set.Icc 0 T, ∀ β : MultiIndex n, β.degree ≤ k - 1 → ∀ x : Euc n,
      HasFDerivAt (fun y ↦ g β y t) (∑ j : Fin n, g (β + Pi.single j 1) x t •
        (EuclideanSpace.proj (𝕜 := ℝ) j : Euc n →L[ℝ] ℝ)) x ∧
      ∀ i : Fin n, PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ g β y t) x =
        g (β + Pi.single i 1) x t := by
    intro t ht β hβ x
    have hβ_mem := MultiIndex.mem_degreeLeFinset_iff.mpr (by omega : β.degree ≤ k)
    let fSeq : ℕ → Euc n → ℝ := fun m y ↦ spatialPartial β (uSeq m) y t
    let f'Seq : ℕ → Euc n → Euc n →L[ℝ] ℝ := fun m z ↦
      ∑ j : Fin n, spatialPartial (β + Pi.single j 1) (uSeq m) z t •
        (EuclideanSpace.proj (𝕜 := ℝ) j : Euc n →L[ℝ] ℝ)
    let g' : Euc n → Euc n →L[ℝ] ℝ := fun z ↦
      ∑ j : Fin n, g (β + Pi.single j 1) z t •
        (EuclideanSpace.proj (𝕜 := ℝ) j : Euc n →L[ℝ] ℝ)
    have hf' : TendstoUniformly f'Seq g' atTop := by
      rw [Metric.tendstoUniformly_iff]; intro δ hδ
      obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp htail_tend
        (δ / ((n : ℝ) + 1)) (div_pos hδ (by positivity))
      refine eventually_atTop.mpr ⟨m₀, fun m hm z ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have hsub_sum : f'Seq m z - g' z = ∑ j : Fin n,
          (spatialPartial (β + Pi.single j 1) (uSeq m) z t - g (β + Pi.single j 1) z t) •
            (EuclideanSpace.proj (𝕜 := ℝ) j : Euc n →L[ℝ] ℝ) := by
        dsimp only [f'Seq, g']; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
      have htm := hm₀ m hm; rw [Real.dist_eq, sub_zero] at htm
      have htm' : tail m < δ / ((n : ℝ) + 1) := (le_abs_self _).trans_lt htm
      have htm_nn : 0 ≤ tail m := (abs_nonneg _).trans (hdiff_lim β hβ_mem z t ht m)
      have hbd_norm : ‖f'Seq m z - g' z‖ ≤ (n : ℝ) * tail m := by
        rw [hsub_sum]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
        rw [norm_smul, Real.norm_eq_abs]
        have hmem_j : β + Pi.single j 1 ∈ MultiIndex.degreeLeFinset n k :=
          MultiIndex.mem_degreeLeFinset_iff.mpr
            (by rw [degree_add_eq, degree_single_one (d := n) j]; omega)
        exact (mul_le_mul (hdiff_lim _ hmem_j z t ht m) (norm_proj_le_one n j)
          (norm_nonneg _) htm_nn).trans_eq (mul_one _)
      calc
        ‖f'Seq m z - g' z‖ ≤ ((n : ℝ) + 1) * tail m := by nlinarith
        _ < ((n : ℝ) + 1) * (δ / ((n : ℝ) + 1)) := mul_lt_mul_of_pos_left htm' (by positivity)
        _ = δ := by field_simp
    have hfun : ∀ m : ℕ,
        fSeq m = MultiIndex.partialDerivAlpha β (fun y ↦ uSeq m y t) := fun m ↦
      funext fun y ↦ spatialPartial_def β (uSeq m) y t
    have hderiv_eq : ∀ m : ℕ, ∀ z : Euc n,
        HasFDerivAt (fSeq m) (f'Seq m z) z ∧ fderiv ℝ (fSeq m) z = f'Seq m z := fun m z ↦ by
      have hm_cd : ContDiff ℝ (1 : WithTop ℕ∞) (fSeq m) := by
        have h1 : ContDiff ℝ ((1 + β.degree : ℕ) : WithTop ℕ∞) (fun y ↦ uSeq m y t) :=
          (bd_contDiff (hu_bd m).bounded ht).of_le
            (by exact_mod_cast (by omega : 1 + β.degree ≤ k))
        rw [hfun m]
        exact MultiIndex.ContDiff.partialDerivAlpha (m := (1 : WithTop ℕ∞)) h1 β
          (by simpa only [Nat.cast_add, Nat.cast_one] using le_rfl)
      have heq : fderiv ℝ (fSeq m) z = f'Seq m z := by
        rw [fderiv_eq_sum_partialDeriv (hm_cd.differentiable (by norm_num)) z]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
        rw [hfun m, spatialPartial_def]
        exact (MultiIndex.partialDerivAlpha_add_single β j ((bd_contDiff (hu_bd m).bounded ht).of_le
          (by exact_mod_cast (by omega : β.degree + 1 ≤ k))).contDiffAt).symm
      have hfd := (hm_cd.differentiable (by norm_num) z).hasFDerivAt
      exact ⟨by rwa [heq] at hfd, heq⟩
    have hfd_g := hasFDerivAt_of_tendstoUniformly hf'
      (fun m z ↦ (hderiv_eq m z).1) (fun z ↦ htend β hβ_mem z t ht) x
    refine ⟨hfd_g, fun i ↦ ?_⟩
    rw [PaperLib.Analysis.PDE.partialDeriv_apply, hfd_g.fderiv]
    have hfx : Tendsto (fun m ↦ f'Seq m x) atTop (𝓝 (g' x)) :=
      Metric.tendsto_atTop.mpr fun δ hδ ↦ eventually_atTop.mp
        ((Metric.tendstoUniformly_iff.mp hf' δ hδ).mono fun m hm ↦ by simpa [dist_comm] using hm x)
    have hclm : Continuous (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous
    refine tendsto_nhds_unique (hclm.continuousAt.tendsto.comp hfx) ?_
    have hmem_i : β + Pi.single i 1 ∈ MultiIndex.degreeLeFinset n k :=
      MultiIndex.mem_degreeLeFinset_iff.mpr
        (by rw [degree_add_eq, degree_single_one (d := n) i]; omega)
    refine (htend _ hmem_i x t ht).congr fun m ↦ ?_
    dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
    rw [← (hderiv_eq m x).2, ← PaperLib.Analysis.PDE.partialDeriv_apply, hfun m,
      spatialPartial_def]
    exact MultiIndex.partialDerivAlpha_add_single β i ((bd_contDiff (hu_bd m).bounded ht).of_le
      (by exact_mod_cast (by omega : β.degree + 1 ≤ k))).contDiffAt
  have hg_cd : ∀ t ∈ Set.Icc 0 T, ∀ (r : ℕ), r ≤ k → ∀ β : MultiIndex n, β.degree ≤ k - r →
      ContDiff ℝ (r : ℕ) (fun x ↦ g β x t) := by
    intro t ht r; induction r with
    | zero =>
      intro _ β hβ; rw [Nat.cast_zero, contDiff_zero]
      exact (hg_cont β (MultiIndex.mem_degreeLeFinset_iff.mpr (by omega))).comp_continuous
        (continuous_id.prodMk continuous_const) fun x ↦ ⟨trivial, ht⟩
    | succ r ih =>
      intro hr β hβ; have hdeg_le : β.degree ≤ k - 1 := by omega
      refine contDiff_succ_of_partialDeriv (fun x ↦
        (hg_fderiv t ht β hdeg_le x).1.differentiableAt) fun i ↦ ?_
      rw [show PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ g β y t) =
        fun y ↦ g (β + Pi.single i 1) y t from
        funext fun y ↦ (hg_fderiv t ht β hdeg_le y).2 i]
      exact ih (by omega) _ (by rw [degree_add_eq, degree_single_one (d := n) i]; omega)
  have hg_eq : ∀ (d : ℕ), d ≤ k → ∀ α : MultiIndex n, α.degree = d → ∀ x : Euc n,
      ∀ t ∈ Set.Icc 0 T, spatialPartial α (g 0) x t = g α x t := by
    intro d; induction d with
    | zero =>
      intro _ α hα x t _; obtain hα0 := multiIndex_eq_zero_of_degree_eq_zero hα
      subst hα0; rw [spatialPartial_zero]
    | succ d ih =>
      intro hd α hα x t ht
      obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ α.degree)
      let γ : MultiIndex n := α - Pi.single i 1
      have hsplit : γ + Pi.single i 1 = α := sub_single_add_single hi
      have hγ_deg : γ.degree = d := by
        have hdd := congr_arg MultiIndex.degree hsplit
        rw [degree_add_eq, degree_single_one (d := n) i] at hdd; omega
      rw [spatialPartial_def, ← hsplit, MultiIndex.partialDerivAlpha_add_single γ i
        ((hg_cd t ht k le_rfl 0 (by simp)).of_le
          (by exact_mod_cast (by omega : γ.degree + 1 ≤ k))).contDiffAt,
        show γ.partialDerivAlpha (fun y ↦ g 0 y t) = fun y ↦ g γ y t from
          funext fun y ↦ by rw [← spatialPartial_def]; exact ih (by omega) γ hγ_deg y t ht,
        (hg_fderiv t ht γ (by omega) x).2 i, hsplit]
  have hbd_g0 : HasBoundedSpatialDerivs n T k (g 0) := by
    rw [hasBoundedSpatialDerivs_iff]
    refine ⟨fun t ht ↦ hg_cd t ht k le_rfl 0 (by simp),
      spatialNorm n T k (uSeq 0) + tail 0, fun α hα x t ht ↦ ?_⟩
    rw [hg_eq α.degree (MultiIndex.mem_degreeLeFinset_iff.mp hα) α rfl x t ht, Real.norm_eq_abs]
    have htri : |g α x t| ≤ |spatialPartial α (uSeq 0) x t| +
        |spatialPartial α (uSeq 0) x t - g α x t| := by
      calc
        |g α x t| = |spatialPartial α (uSeq 0) x t -
            (spatialPartial α (uSeq 0) x t - g α x t)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have h0 := norm_spatialPartial_le (hu_bd 0).bounded hα x ht
    rw [Real.norm_eq_abs] at h0
    linarith [hdiff_lim α hα x t ht 0]
  refine ⟨g 0, ⟨hbd_g0, fun β hβ ↦ (hg_cont β hβ).congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ ?_⟩,
    fun α hα x t ht m ↦ ?_⟩
  · rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair,
      hg_eq β.degree (MultiIndex.mem_degreeLeFinset_iff.mp hβ) β rfl x t ht]
  · rw [hg_eq α.degree (MultiIndex.mem_degreeLeFinset_iff.mp hα) α rfl x t ht]
    exact hdiff_lim α hα x t ht m

private lemma picard_grad_err_le {n : ℕ} {T : ℝ} {h u : Euc n → ℝ → ℝ} {err : ℝ}
    (herr : ∀ i : Fin n, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      |spatialPartial (Pi.single i 1) u x t - spatialPartial (Pi.single i 1) h x t| ≤ err)
    (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖spatialGradVec h x t - spatialGradVec u x t‖ ≤ (n : ℝ) * err := by
  have hsing : ∀ w : Euc n → ℝ → ℝ, spatialGradVec w x t =
      ∑ i : Fin n, spatialPartial (Pi.single i 1) w x t •
        (EuclideanSpace.single i (1 : ℝ) : Euc n) := fun w ↦ by
    rw [spatialGradVec_eq_sum_single]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [spatialPartial_single_one]
  rw [hsing h, hsing u, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
  simp only [← sub_smul, norm_smul, Real.norm_eq_abs, norm_single_one, mul_one]
  rw [abs_sub_comm]
  exact herr i x t ht

/-- **Simultaneous `C^k` Picard existence theorem** for linear viscous transport-heat equations:
for `0 < ε`, `0 < T`, `k ≥ 2`, and `b, f ∈ C_b^{k-1}` with jointly continuous spatial partials,
there exists a classical solution `h` of `h_t + b · Dh - ε Δh = f`, `h(·, 0) = 0`, satisfying
`HasContBoundedSpatialDerivs n T k h`. -/
theorem exists_sol_viscousLin_of_spatial_Ck {n k : ℕ} {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε)
    (hk : 2 ≤ k) {b : Euc n → ℝ → Euc n} {f : Euc n → ℝ → ℝ}
    (hb : HasContBoundedSpatialDerivs n T (k - 1) b)
    (hf : HasContBoundedSpatialDerivs n T (k - 1) f) :
    ∃ h : Euc n → ℝ → ℝ, SolvesViscousLin n T ε b f h ∧ HasContBoundedSpatialDerivs n T k h := by
  let C_ch : ℝ := ∑ γ ∈ MultiIndex.degreeLeFinset n (k - 1),
    ∑ μ ∈ γ.iicFinset, (γ.choose μ : ℝ)
  have hC_ch0 : 0 ≤ C_ch :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let M_b : ℝ := spatialNorm n T (k - 1) b
  have hMb_nn : 0 ≤ M_b := spatialNorm_nonneg _ _ _ _
  let C_b : ℝ := (C_ch + 1) * (M_b + 1) * ((n : ℝ) + 1)
  have hC_b_pos : 0 < C_b := by positivity
  obtain ⟨C₁, _, hgrad_biel⟩ := exists_norm_spatialGradVec_heatMildSol_bielecki_le n
  let K_lin : ℝ := max ((4 / 3 : ℝ) * T ^ (3 / 4 : ℝ) * C_b)
    (C₁ * ε ^ (-1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) * C_b)
  let lam : ℝ := (2 * (K_lin + 1)) ^ (4 : ℕ)
  have hK_nn : 0 ≤ K_lin := le_trans (by positivity) (le_max_left _ _)
  have hlam_pos : 0 < lam := by positivity
  have hlam_rpow : lam ^ (-1 / 4 : ℝ) = (2 * (K_lin + 1))⁻¹ := by
    have ha : 0 < 2 * (K_lin + 1) := by linarith
    dsimp only [lam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le,
      show ((4 : ℕ) : ℝ) * (-1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hK_half : K_lin * lam ^ (-1 / 4 : ℝ) ≤ 1 / 2 := by
    rw [hlam_rpow, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  have hstep_biel : ∀ {u : Euc n → ℝ → ℝ} {A : ℝ}, 0 ≤ A →
      HasContBoundedSpatialDerivs n T k u →
      (∀ β ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ s ∈ Set.Icc 0 T,
        |spatialPartial β u x s| ≤ A * Real.exp (lam * s)) →
      HasContBoundedSpatialDerivs n T k
          (heatMildSol ε (fun x t ↦ -inner ℝ (b x t) (spatialGradVec u x t))) ∧
        ∀ β ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
          |spatialPartial β (heatMildSol ε
              (fun y s ↦ -inner ℝ (b y s) (spatialGradVec u y s))) x t| ≤
            (1 / 2 : ℝ) * A * Real.exp (lam * t) := by
    intro u A hA0 hu_cb hu_bd
    let Γ_u : Euc n → ℝ → ℝ := fun x t ↦ -inner ℝ (b x t) (spatialGradVec u x t)
    have hDu_cb : HasContBoundedSpatialDerivs n T (k - 1) (spatialGradVec u) := by
      have hu' := hu_cb; rw [show k = k - 1 + 1 by omega] at hu'; exact hu'.spatialGradVec
    have hΓu_cb : HasContBoundedSpatialDerivs n T (k - 1) Γ_u := by
      simpa only [Γ_u, neg_one_smul] using (hb.inner_prod hDu_cb).const_smul (-1)
    have hv_cb : HasContBoundedSpatialDerivs n T k (heatMildSol ε Γ_u) := by
      have h1 := hasContBoundedSpatialDerivs_heatMildSol hT hε (k - 1) hΓu_cb
      rwa [show k - 1 + 1 = k by omega] at h1
    have hΓu_bd : ∀ γ ∈ MultiIndex.degreeLeFinset n (k - 1),
        ∀ x : Euc n, ∀ s ∈ Set.Icc 0 T,
        |spatialPartial γ Γ_u x s| ≤ C_b * A * Real.exp (lam * s) := by
      intro γ hγ x s hs
      have hγ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hγ
      have hsp_eq : spatialPartial γ Γ_u x s = -(∑ μ ∈ γ.iicFinset, (γ.choose μ : ℝ) •
          inner ℝ (spatialPartial μ b x s)
            (spatialPartial (γ - μ) (spatialGradVec u) x s)) := by
        dsimp only [Γ_u]
        have heq_in : (fun y τ ↦ inner ℝ (b y τ) (spatialGradVec u y τ)) =
            fun y τ ↦ (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
              (b y τ) (spatialGradVec u y τ) := by ext y τ; simp [innerSL_apply_apply]
        rw [spatialPartial_neg, heq_in, spatialPartial_bilinear (innerSL ℝ) γ
          ((bd_contDiff hb.bounded hs).of_le (by exact_mod_cast hγ_deg))
          ((bd_contDiff hDu_cb.bounded hs).of_le (by exact_mod_cast hγ_deg)) x]
        congr 1
      rw [hsp_eq, abs_neg]
      have hterm : ∀ μ ∈ γ.iicFinset, |(γ.choose μ : ℝ) • inner ℝ
          (spatialPartial μ b x s) (spatialPartial (γ - μ) (spatialGradVec u) x s)| ≤
          (γ.choose μ : ℝ) * (M_b * ((n : ℝ) * (A * Real.exp (lam * s)))) := by
        intro μ hμ; have hle := MultiIndex.mem_iicFinset_iff.mp hμ
        have hsub_deg : (γ - μ).degree ≤ k - 1 := by rw [degree_sub_of_le hle]; omega
        have hb_norm := norm_spatialPartial_le hb.bounded
          (MultiIndex.mem_degreeLeFinset_iff.mpr ((degree_mono_le' hle).trans hγ_deg)) x hs
        have hDu_norm : ‖spatialPartial (γ - μ) (spatialGradVec u) x s‖ ≤
            (n : ℝ) * (A * Real.exp (lam * s)) := by
          rw [spatialPartial_spatialGradVec (γ - μ) ((bd_contDiff hu_cb.bounded hs).of_le
            (by exact_mod_cast (by omega : (γ - μ).degree + 1 ≤ k))) x]
          have hvec : (WithLp.toLp 2 fun i : Fin n ↦
              spatialPartial ((γ - μ) + Pi.single i 1) u x s : Euc n) =
              ∑ i : Fin n, spatialPartial ((γ - μ) + Pi.single i 1) u x s •
                (EuclideanSpace.single i (1 : ℝ) : Euc n) := euc_eq_sum_single _
          rw [hvec]
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
          rw [norm_smul, Real.norm_eq_abs, norm_single_one, mul_one]
          exact hu_bd _ (MultiIndex.mem_degreeLeFinset_iff.mpr
            (by rw [degree_add_eq, degree_single_one (d := n) i]; omega)) x s hs
        rw [smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          ((abs_real_inner_le_norm _ _).trans (mul_le_mul hb_norm hDu_norm (norm_nonneg _) hMb_nn))
          (Nat.cast_nonneg _)
      have hsum_ch : ∑ μ ∈ γ.iicFinset, (γ.choose μ : ℝ) ≤ C_ch :=
        Finset.single_le_sum (f := fun δ : MultiIndex n ↦ ∑ μ ∈ δ.iicFinset, (δ.choose μ : ℝ))
          (fun δ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hγ
      calc
        |∑ μ ∈ γ.iicFinset, _| ≤ ∑ μ ∈ γ.iicFinset, |_| := abs_sum_le_sum_abs _ _
        _ ≤ (∑ μ ∈ γ.iicFinset, (γ.choose μ : ℝ)) * (M_b * (n : ℝ)) *
              (A * Real.exp (lam * s)) := by
            refine (Finset.sum_le_sum hterm).trans_eq ?_; rw [← Finset.sum_mul]; ring
        _ ≤ C_ch * ((M_b + 1) * ((n : ℝ) + 1)) * (A * Real.exp (lam * s)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hsum_ch (by nlinarith)
              (mul_nonneg hMb_nn (Nat.cast_nonneg _)) hC_ch0) (mul_nonneg hA0 (Real.exp_pos _).le)
        _ ≤ C_b * A * Real.exp (lam * s) := by
            have h1 : C_ch * ((M_b + 1) * ((n : ℝ) + 1)) ≤ C_b := by dsimp only [C_b]; nlinarith
            exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg hA0 (Real.exp_pos _).le)).trans_eq
              (by ring)
    refine ⟨hv_cb, fun β hβ x t ht ↦ ?_⟩
    have hK_bd : ∀ {X : ℝ}, X ≤ K_lin →
        X * lam ^ (-1 / 4 : ℝ) * (A * Real.exp (lam * t)) ≤
          (1 / 2 : ℝ) * A * Real.exp (lam * t) := fun {X} hX ↦
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX
        (Real.rpow_nonneg hlam_pos.le _)) (mul_nonneg hA0 (Real.exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_right hK_half (mul_nonneg hA0 (Real.exp_pos _).le))).trans_eq
        (by ring)
    by_cases h0 : β.degree = 0
    · have hβ0 := multiIndex_eq_zero_of_degree_eq_zero h0
      subst hβ0; rw [spatialPartial_zero]
      have h0_g : ∀ y : Euc n, ∀ s ∈ Set.Icc 0 T, |Γ_u y s| ≤ C_b * A * Real.exp (lam * s) :=
        fun y s hs ↦ by
          have hb0 := hΓu_bd 0 (MultiIndex.zero_mem_degreeLeFinset n (k - 1)) y s hs
          rwa [spatialPartial_zero] at hb0
      exact ((abs_heatMildSol_bielecki_le hT hε hlam_pos (mul_nonneg hC_b_pos.le hA0)
        h0_g x ht).trans_eq
        (by ring)).trans (hK_bd (le_max_left _ _))
    · have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
      obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
      let γ : MultiIndex n := β - Pi.single i 1
      have hsplit : γ + Pi.single i 1 = β := sub_single_add_single hi
      have hγ_deg : γ.degree ≤ k - 1 := by
        have hd := congr_arg MultiIndex.degree hsplit
        rw [degree_add_eq, degree_single_one (d := n) i] at hd; omega
      have hγ_mem := MultiIndex.mem_degreeLeFinset_iff.mpr hγ_deg
      have heq_slice : (fun y ↦ spatialPartial γ (heatMildSol ε Γ_u) y t) =
          fun y ↦ heatMildSol ε (spatialPartial γ Γ_u) y t :=
        funext fun y ↦ partialDerivAlpha_heatMildSol hT hε hΓu_cb.bounded hΓu_cb.2 γ hγ_mem y t ht
      have hcoord_eq : spatialPartial β (heatMildSol ε Γ_u) x t =
          (spatialGradVec (heatMildSol ε (spatialPartial γ Γ_u)) x t) i := by
        rw [spatialPartial_def, ← hsplit, MultiIndex.partialDerivAlpha_add_single γ i
          ((bd_contDiff hv_cb.bounded ht).of_le
            (by exact_mod_cast (by omega : γ.degree + 1 ≤ k))).contDiffAt]
        change PaperLib.Analysis.PDE.partialDeriv i
          (fun y ↦ γ.partialDerivAlpha (fun z ↦ heatMildSol ε Γ_u z t) y) x = _
        rw [show (fun y ↦ γ.partialDerivAlpha (fun z ↦ heatMildSol ε Γ_u z t) y) =
          fun y ↦ spatialPartial γ (heatMildSol ε Γ_u) y t from
          funext fun y ↦ (spatialPartial_def γ (heatMildSol ε Γ_u) y t).symm, heq_slice,
          spatialGradVec_apply]
      have hcoord_le : |spatialPartial β (heatMildSol ε Γ_u) x t| ≤
          ‖spatialGradVec (heatMildSol ε (spatialPartial γ Γ_u)) x t‖ := by
        rw [hcoord_eq]
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (spatialGradVec (heatMildSol ε (spatialPartial γ Γ_u)) x t) i
      exact ((hcoord_le.trans (hgrad_biel hT hε hlam_pos (mul_nonneg hC_b_pos.le hA0)
        (hΓu_cb.2 γ hγ_mem) (hΓu_bd γ hγ_mem) x t ht)).trans_eq (by ring)).trans
        (hK_bd (le_max_right _ _))
  let uSeq : ℕ → Euc n → ℝ → ℝ := Nat.rec (fun _ _ ↦ 0) (fun _ prev ↦
    heatMildSol ε (fun x t ↦ f x t - inner ℝ (b x t) (spatialGradVec prev x t)))
  have hu_bd : ∀ m : ℕ, HasContBoundedSpatialDerivs n T k (uSeq m) := fun m ↦ by
    induction m with
    | zero => exact HasContBoundedSpatialDerivs.zero_fun n T k
    | succ m ih =>
      have ih' := ih; rw [show k = k - 1 + 1 by omega] at ih'
      simpa only [show k - 1 + 1 = k by omega] using hasContBoundedSpatialDerivs_heatMildSol hT hε
        (k - 1) (hf.sub (hb.inner_prod ih'.spatialGradVec))
  let D₀ : ℝ := spatialNorm n T k (uSeq 1)
  have hD₀_nn : 0 ≤ D₀ := spatialNorm_nonneg _ _ _ _
  have hdiff_decay : ∀ m : ℕ, ∀ β ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n,
      ∀ t ∈ Set.Icc 0 T,
      |spatialPartial β (uSeq (m + 1)) x t - spatialPartial β (uSeq m) x t| ≤
        D₀ * (1 / 2 : ℝ) ^ m * Real.exp (lam * t) := fun m ↦ by
    induction m with
    | zero =>
      intro β hβ x t ht
      have h0_zero : spatialPartial β (uSeq 0) x t = 0 := by
        dsimp only [uSeq]; rw [spatialPartial_def]
        change β.partialDerivAlpha (0 : Euc n → ℝ) x = 0; rw [MultiIndex.partialDerivAlpha_zero_fun]
      rw [h0_zero, sub_zero, pow_zero, mul_one]
      have hle_D0 := norm_spatialPartial_le (hu_bd 1).bounded hβ x ht
      rw [Real.norm_eq_abs] at hle_D0
      have hexp1 : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam_pos.le ht.1)
      rw [Nat.zero_add]; exact le_trans hle_D0 (le_mul_of_one_le_right hD₀_nn hexp1)
    | succ m ih =>
      let w_m : Euc n → ℝ → ℝ := fun y s ↦ uSeq (m + 1) y s - uSeq m y s
      have hw_m : HasContBoundedSpatialDerivs n T k w_m := (hu_bd (m + 1)).sub (hu_bd m)
      have hbiel := (hstep_biel (by positivity : 0 ≤ D₀ * (1 / 2 : ℝ) ^ m) hw_m
        fun β hβ x s hs ↦ by
          have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
          rw [show spatialPartial β w_m x s =
              spatialPartial β (uSeq (m + 1)) x s - spatialPartial β (uSeq m) x s from
            spatialPartial_sub β
              ((bd_contDiff (hu_bd (m + 1)).bounded hs).of_le
                (by exact_mod_cast hβ_deg)).contDiffAt
              ((bd_contDiff (hu_bd m).bounded hs).of_le (by exact_mod_cast hβ_deg)).contDiffAt]
          exact ih β hβ x s hs).2
      intro β hβ x t ht
      have hβ_deg := MultiIndex.mem_degreeLeFinset_iff.mp hβ
      let Γ₁ : Euc n → ℝ → ℝ :=
        fun y s ↦ f y s - inner ℝ (b y s) (spatialGradVec (uSeq (m + 1)) y s)
      let Γ₂ : Euc n → ℝ → ℝ :=
        fun y s ↦ f y s - inner ℝ (b y s) (spatialGradVec (uSeq m) y s)
      have hΓ₁_cb : HasContBoundedSpatialDerivs n T (k - 1) Γ₁ := by
        have h1 := hu_bd (m + 1); rw [show k = k - 1 + 1 by omega] at h1
        exact hf.sub (hb.inner_prod h1.spatialGradVec)
      have hΓ₂_cb : HasContBoundedSpatialDerivs n T (k - 1) Γ₂ := by
        have h2 := hu_bd m; rw [show k = k - 1 + 1 by omega] at h2
        exact hf.sub (hb.inner_prod h2.spatialGradVec)
      have hdiff_slice : ∀ y : Euc n, uSeq (m + 2) y t - uSeq (m + 1) y t =
          heatMildSol ε (fun z s ↦ -inner ℝ (b z s) (spatialGradVec w_m z s)) y t := by
        intro y; change heatMildSol ε Γ₁ y t - heatMildSol ε Γ₂ y t = _
        rw [heatMildSol_sub hT hε (hΓ₁_cb.bounded.mono (Nat.zero_le _)) hΓ₁_cb.cont_zero
          (hΓ₂_cb.bounded.mono (Nat.zero_le _)) hΓ₂_cb.cont_zero y ht]
        exact heatDuhamelPotential_congr_Ioo (mul_nonneg hε.le ht.1) (fun s hs z ↦ by
          have hcm := rescaled_mem_Icc hε ht hs
          have hD_sub := spatialGradVec_sub_pt
            (((bd_contDiff (hu_bd (m + 1)).bounded hcm).of_le
              (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ k)).differentiable (by norm_num) z)
            (((bd_contDiff (hu_bd m).bounded hcm).of_le
              (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ k)).differentiable (by norm_num) z)
          dsimp only [Γ₁, Γ₂]; rw [show w_m = fun y s ↦ uSeq (m + 1) y s - uSeq m y s from rfl,
            hD_sub, inner_sub_right]; ring) y
      rw [show spatialPartial β (uSeq (m + 2)) x t - spatialPartial β (uSeq (m + 1)) x t =
          spatialPartial β (heatMildSol ε (fun y s ↦
            -inner ℝ (b y s) (spatialGradVec w_m y s))) x t by
        rw [← spatialPartial_sub β
          ((bd_contDiff (hu_bd (m + 2)).bounded ht).of_le (by exact_mod_cast hβ_deg)).contDiffAt
          ((bd_contDiff (hu_bd (m + 1)).bounded ht).of_le (by exact_mod_cast hβ_deg)).contDiffAt,
          spatialPartial_def, spatialPartial_def]
        congr 1; funext y; exact hdiff_slice y]
      exact (hbiel β hβ x t ht).trans_eq (by rw [pow_succ]; ring)
  let M₀ : ℝ := D₀ * Real.exp (lam * T)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let tail : ℕ → ℝ := fun m ↦ 2 * M₀ * (1 / 2 : ℝ) ^ m
  have htail_tend : Tendsto tail atTop (𝓝 0) := by
    simpa only [tail, mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  have hcau_unif : ∀ m j : ℕ, ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n,
      ∀ t ∈ Set.Icc 0 T,
      |spatialPartial α (uSeq (m + j)) x t - spatialPartial α (uSeq m) x t| ≤ tail m := by
    intro m j α hα x t ht
    have hgt := geom_cauchy_tail_le (a := fun r ↦ spatialPartial α (uSeq r) x t) hM₀_nn
      (fun r ↦ by
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam_pos.le)
        exact (hdiff_decay r α hα x t ht).trans ((mul_le_mul_of_nonneg_left hexp
          (by positivity)).trans_eq (by dsimp only [M₀]; ring))) m j
    have hp_nn : 0 ≤ (1 / 2 : ℝ) ^ (m + j) := by positivity
    exact hgt.trans (by dsimp only [tail]; nlinarith)
  obtain ⟨h, hh_cb, hh_rate⟩ :=
    uniform_limit_hasContBoundedSpatialDerivs (by omega) uSeq hu_bd htail_tend hcau_unif
  let Γ_h : Euc n → ℝ → ℝ := fun x t ↦ f x t - inner ℝ (b x t) (spatialGradVec h x t)
  have hDh_cb : HasContBoundedSpatialDerivs n T (k - 1) (spatialGradVec h) := by
    have hh' := hh_cb; rw [show k = k - 1 + 1 by omega] at hh'; exact hh'.spatialGradVec
  have hΓh_cb : HasContBoundedSpatialDerivs n T (k - 1) Γ_h := hf.sub (hb.inner_prod hDh_cb)
  have heq_hm : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, h x t = heatMildSol ε Γ_h x t := fun x t ht ↦ by
    have hbd_step : ∀ m : ℕ, |uSeq (m + 1) x t - heatMildSol ε Γ_h x t| ≤
        (M_b * ((n : ℝ) * (2 * M₀ * (1 / 2 : ℝ) ^ m))) * T := fun m ↦ by
      let Γ_m : Euc n → ℝ → ℝ :=
        fun y s ↦ f y s - inner ℝ (b y s) (spatialGradVec (uSeq m) y s)
      have hDm : HasContBoundedSpatialDerivs n T (k - 1) (spatialGradVec (uSeq m)) := by
        have hm' := hu_bd m; rw [show k = k - 1 + 1 by omega] at hm'; exact hm'.spatialGradVec
      have hΓm_cb := hf.sub (hb.inner_prod hDm)
      let Δ_m : Euc n → ℝ → ℝ := fun y s ↦ Γ_m y s - Γ_h y s
      have hΔm_cb := (hΓm_cb.mono (Nat.zero_le _)).sub (hΓh_cb.mono (Nat.zero_le _))
      have hsp_Δ : spatialNorm n T 0 Δ_m ≤ M_b * ((n : ℝ) * (2 * M₀ * (1 / 2 : ℝ) ^ m)) :=
        spatialNorm_le (by positivity) fun α hα y s hs ↦ by
          have hα0 := multiIndex_eq_zero_of_degree_eq_zero
            (Nat.eq_zero_of_le_zero (MultiIndex.mem_degreeLeFinset_iff.mp hα))
          subst hα0; rw [spatialPartial_zero, Real.norm_eq_abs]
          have hb0 : ‖b y s‖ ≤ M_b := by
            have hn := norm_spatialPartial_le hb.bounded
              (MultiIndex.zero_mem_degreeLeFinset n (k - 1)) y hs
            rwa [spatialPartial_zero] at hn
          have hgrad_err := picard_grad_err_le (fun i z τ hτ ↦ hh_rate (Pi.single i 1)
            (MultiIndex.mem_degreeLeFinset_iff.mpr
              (by rw [degree_single_one (d := n) i]; omega)) z τ hτ m) y hs
          rw [show Δ_m y s = inner ℝ (b y s)
            (spatialGradVec h y s - spatialGradVec (uSeq m) y s) by
            dsimp only [Δ_m, Γ_m, Γ_h]; rw [inner_sub_right]; ring]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hb0 hgrad_err (norm_nonneg _) hMb_nn)
      rw [show uSeq (m + 1) x t - heatMildSol ε Γ_h x t = heatMildSol ε Δ_m x t from
        heatMildSol_sub hT hε (hΓm_cb.bounded.mono (Nat.zero_le _)) hΓm_cb.cont_zero
          (hΓh_cb.bounded.mono (Nat.zero_le _)) hΓh_cb.cont_zero x ht]
      exact (norm_heatMildSol_le hε hΔm_cb.bounded x ht).trans
        (mul_le_mul hsp_Δ ht.2 ht.1 (by positivity))
    by_contra hne
    have hpos : 0 < |h x t - heatMildSol ε Γ_h x t| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let C_err : ℝ := 2 * M₀ + M_b * (n : ℝ) * (2 * M₀) * T + 1
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hpos (by positivity : 0 < C_err))
      (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 := hh_rate 0 (MultiIndex.zero_mem_degreeLeFinset n k) x t ht (m + 1)
    rw [spatialPartial_zero, spatialPartial_zero] at h1
    have h2 := hbd_step m
    have hlt := (lt_div_iff₀' (by positivity : 0 < C_err)).mp hm
    have htri : |h x t - heatMildSol ε Γ_h x t| ≤
        |uSeq (m + 1) x t - h x t| + |uSeq (m + 1) x t - heatMildSol ε Γ_h x t| := by
      rw [show h x t - heatMildSol ε Γ_h x t =
        -(uSeq (m + 1) x t - h x t) + (uSeq (m + 1) x t - heatMildSol ε Γ_h x t) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
    have hp_m : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    have hpow_le : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ m := by rw [pow_succ]; nlinarith
    have hc1 : |uSeq (m + 1) x t - h x t| + |uSeq (m + 1) x t - heatMildSol ε Γ_h x t| ≤
        C_err * (1 / 2 : ℝ) ^ m := by dsimp only [C_err]; nlinarith
    exact lt_irrefl _ ((htri.trans hc1).trans_lt hlt)
  have hΓh_hol : HasFiniteSpatialHolder n T 0 (1 / 2 : ℝ) Γ_h :=
    HasFiniteSpatialHolder.of_bounded_succ (hΓh_cb.bounded.mono (by omega))
      (by norm_num) (by norm_num)
  have hcl := heatMildSol_isClassical_of_holder hT hε (by norm_num) (by norm_num)
    hΓh_cb.cont_zero hΓh_hol
  refine ⟨h, ⟨⟨hh_cb.cont_zero, hh_cb.bounded.mono hk, fun x t ht ↦ ?_⟩,
    fun x ↦ (heq_hm x 0 ⟨le_rfl, hT.le⟩).trans (hcl.init_zero x), fun x t ht ↦ ?_⟩, hh_cb⟩
  · have ht_cc := Set.Ioc_subset_Icc_self ht
    have hdw := (hcl.classical.diff_time x t ht).congr
      (fun s hs ↦ heq_hm x s hs) (heq_hm x t ht_cc)
    rwa [← timeDeriv_eq_of_hasDerivWithinAt hT ht_cc hdw] at hdw
  · have ht_cc := Set.Ioc_subset_Icc_self ht
    have hdw := (hcl.classical.diff_time x t ht).congr
      (fun s hs ↦ heq_hm x s hs) (heq_hm x t ht_cc)
    have htd := timeDeriv_eq_of_hasDerivWithinAt hT ht_cc hdw
    have hslice : (fun y ↦ h y t) = (fun y ↦ heatMildSol ε Γ_h y t) :=
      funext fun y ↦ heq_hm y t ht_cc
    have hgrad_eq : spatialGradVec h x t = spatialGradVec (heatMildSol ε Γ_h) x t := by
      rw [spatialGradVec_def, spatialGradVec_def, hslice]
    have hlapl_eq : Laplacian.laplacian (fun y ↦ h y t) x =
        Laplacian.laplacian (fun y ↦ heatMildSol ε Γ_h y t) x := by rw [hslice]
    have hpde := hcl.eq_pde x t ht
    rw [inner_zero_left, add_zero] at hpde
    have hf_eq : f x t = Γ_h x t + inner ℝ (b x t) (spatialGradVec h x t) := by
      dsimp only [Γ_h]; ring
    rw [htd, hlapl_eq, hf_eq, ← hpde]; ring

/-- At `t = 0`, any `C_b^2`-regular classical solution `h` of `h_t + b · Dh - ε Δh = f`,
`h(·, 0) = 0` with jointly continuous data `(b, f)` is right-differentiable in time with
`timeDeriv T h x 0 = f x 0` and satisfies the linear PDE on the boundary `t = 0`. -/
theorem solvesViscousLin_hasDerivWithinAt_zero {n : ℕ} {T ε : ℝ} (hT : 0 < T)
    {b : Euc n → ℝ → Euc n} {f h : Euc n → ℝ → ℝ}
    (hb_cont : ContinuousOn (Function.uncurry b) (Set.univ ×ˢ Set.Icc 0 T))
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Set.Icc 0 T))
    (hh_cb : HasContBoundedSpatialDerivs n T 2 h)
    (hh : SolvesViscousLin n T ε b f h) (x : Euc n) :
    HasDerivWithinAt (fun t ↦ h x t) (f x 0) (Set.Icc 0 T) 0 ∧
      timeDeriv T h x 0 = f x 0 ∧
      timeDeriv T h x 0 + inner ℝ (b x 0) (spatialGradVec h x 0) -
          ε * Laplacian.laplacian (fun y ↦ h y 0) x = f x 0 := by
  have h0_slice : (fun y ↦ h y 0) = 0 := funext fun y ↦ hh.init_zero y
  have hgrad0 : spatialGradVec h x 0 = 0 := by
    ext i; rw [spatialGradVec_apply, h0_slice, PaperLib.Analysis.PDE.partialDeriv_apply]; simp
  have hlapl0 : Laplacian.laplacian (fun y ↦ h y 0) x = 0 := by
    rw [laplacian_eq_sum_partialDeriv (bd_contDiff hh_cb.bounded ⟨le_rfl, hT.le⟩) x]
    simp [spatialPartial_def, h0_slice, MultiIndex.partialDerivAlpha_zero_fun]
  let ψ : ℝ → ℝ := fun s ↦ f x s - inner ℝ (b x s) (spatialGradVec h x s) +
    ε * Laplacian.laplacian (fun y ↦ h y s) x
  have hψ0 : ψ 0 = f x 0 := by
    dsimp only [ψ]; rw [hgrad0, hlapl0, inner_zero_right, sub_zero, mul_zero, add_zero]
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) := by
    have hmap : ContinuousOn (fun s : ℝ ↦ (x, s)) (Set.Icc 0 T) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hm : ∀ s ∈ Set.Icc 0 T, (x, s) ∈ Set.univ ×ˢ Set.Icc 0 T := fun s hs ↦ ⟨trivial, hs⟩
    have hin : ContinuousOn (fun s ↦ inner ℝ (b x s) (spatialGradVec h x s))
        (Set.Icc 0 T) := by
      rw [show (fun s ↦ inner ℝ (b x s) (spatialGradVec h x s)) = fun s ↦
        (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) (b x s) (spatialGradVec h x s) from
        funext fun s ↦ by simp [innerSL_apply_apply]]
      exact (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ).continuous₂.comp_continuousOn
        ((hb_cont.comp hmap hm).prodMk
          (((hh_cb.mono (by omega : 1 ≤ 2)).spatialGradVec.cont_zero).comp hmap hm))
    have hΔ_s : ContinuousOn (fun s ↦ Laplacian.laplacian (fun y ↦ h y s) x)
        (Set.Icc 0 T) := by
      have hsum : ContinuousOn
          (fun s ↦ ∑ i : Fin n, spatialPartial (Pi.single i 2) h x s) (Set.Icc 0 T) :=
        continuousOn_sum' Finset.univ _ fun i _ ↦
          ((hh_cb.2 (Pi.single i 2) (MultiIndex.mem_degreeLeFinset_iff.mpr (by
            rw [MultiIndex.degree_def, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
              fun j _ hj ↦ Pi.single_eq_of_ne hj 2, Pi.single_eq_same]))).comp
              hmap hm).congr fun s _ ↦ by
            rw [Function.comp_apply, Function.uncurry_apply_pair]
      refine hsum.congr fun s hs ↦ ?_
      rw [laplacian_eq_sum_partialDeriv (bd_contDiff hh_cb.bounded hs) x]
    exact ((hf_cont.comp hmap hm).sub hin).add (continuousOn_const.mul hΔ_s)
  have hderiv0 : HasDerivWithinAt (h x) (f x 0) (Set.Icc 0 T) 0 := by
    rw [← hψ0, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    obtain ⟨η, hη, hη_bd⟩ := Metric.continuousWithinAt_iff.mp
      (hψ_cont 0 ⟨le_rfl, hT.le⟩) δ hδ
    refine ⟨η, hη, fun {t} ht hdist ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm (Set.mem_singleton_iff.not.mp ht.2))
    have hcont_t : ContinuousOn (h x) (Set.Icc 0 t) :=
      (hh.classical.cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨trivial, hs⟩).mono (Set.Icc_subset_Icc_right ht.1.2)
    obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (h x) ψ ht_pos hcont_t fun s hs ↦ by
      have hs_oc : s ∈ Set.Ioc 0 T := ⟨hs.1, hs.2.le.trans ht.1.2⟩
      have hda := (hh.classical.diff_time x s hs_oc).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.1.2))
      have hpde := hh.eq_pde x s hs_oc
      have hts : timeDeriv T h x s = ψ s := by
        dsimp only [ψ]; rw [← hpde]; ring
      rwa [hts] at hda
    have hξ_dist : dist ξ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ_oo.1]
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdist
      exact hξ_oo.2.trans hdist
    rw [slope_def_field, ← hξ_eq]
    exact hη_bd ⟨hξ_oo.1.le, hξ_oo.2.le.trans ht.1.2⟩ hξ_dist
  have htd0 := timeDeriv_eq_of_hasDerivWithinAt hT ⟨le_rfl, hT.le⟩ hderiv0
  refine ⟨hderiv0, htd0, ?_⟩
  rw [htd0, hgrad0, hlapl0, inner_zero_right, add_zero, mul_zero, sub_zero]

end

end

end Papers.arxiv_2611_15678
