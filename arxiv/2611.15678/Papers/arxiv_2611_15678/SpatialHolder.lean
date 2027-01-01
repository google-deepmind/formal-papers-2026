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

public import Papers.arxiv_2611_15678.Notation
public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.Data.Finset.MultiIndexOrder
public import PaperLib.Analysis.Calculus.MultiIndexDeriv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spatial Multi-Index Derivatives and Hölder Norms

This module formalizes spatial multi-index derivatives `spatialPartial` (`D^α w`), spatial
gradients `spatialGradVec`, regularity predicates `HasBoundedSpatialDerivs` and
`HasFiniteSpatialHolder`, and the spatial norms `|w|_s` (`spatialNorm`), `[w]_σ`
(`spatialHolderSemi`), and `|w|_{s, σ}` (`spatialHolderNorm`) from Section 2.1
(`GGKTZ_revised.tex:459-530`).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_15678

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace

/-! ### Helper Combinatorics -/

section Helpers

/-- Unit norm of the `i`-th canonical basis vector in `Euc n`. -/
theorem norm_single_one (n : ℕ) (i : Fin n) :
    ‖(EuclideanSpace.single i (1 : ℝ) : Euc n)‖ = 1 := by
  simp [PiLp.norm_single]

/-- `MultiIndex.degreeLeFinset n 0` is the singleton `{0}`. -/
theorem degreeLeFinset_zero_eq (n : ℕ) :
    MultiIndex.degreeLeFinset n 0 = {(0 : MultiIndex n)} := by
  ext α
  simp only [MultiIndex.mem_degreeLeFinset_iff, Nat.le_zero, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (mem_univ i)).trans h.le)
  · intro h; subst h; simp

/-- Total degree of a coordinatewise difference `α - γ` when `γ ≤ α`. -/
theorem degree_sub_of_le {n : ℕ} {α γ : MultiIndex n} (h : γ ≤ α) :
    (α - γ).degree = α.degree - γ.degree := by
  have hsum : γ.degree + (α - γ).degree = α.degree := by
    simp only [MultiIndex.degree_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (h i)
  omega

/-- A multi-index of positive total degree has a positive coordinate. -/
theorem le_of_exists_pos {n : ℕ} {α : MultiIndex n} (h : 1 ≤ α.degree) :
    ∃ i : Fin n, 1 ≤ α i := by
  by_contra hnone
  push Not at hnone
  have h0 : α.degree = 0 := by
    rw [MultiIndex.degree_def]
    exact Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hnone i)
  omega

/-- Decrementing a positive coordinate `i` of `α` and adding `Pi.single i 1` recovers `α`. -/
theorem sub_single_add_single {n : ℕ} {α : MultiIndex n} {i : Fin n} (hi : 1 ≤ α i) :
    (α - Pi.single i 1) + Pi.single i 1 = α := by
  funext j
  by_cases hj : j = i
  · subst hj; simp; omega
  · simp [hj]

/-- Subtraction and single-coordinate increment commute when `γ ≤ α`. -/
theorem sub_add_single_of_le {n : ℕ} {α γ : MultiIndex n} (i : Fin n) (h : γ ≤ α) :
    (α + Pi.single i 1) - γ = (α - γ) + Pi.single i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj
    have hle := h j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same]
    exact Nat.sub_add_comm (m := 1) hle
  · simp [hj]

/-- Multi-index Pascal identity under coordinate increment `α + Pi.single i 1`. -/
theorem choose_add_single_eq {n : ℕ} (α δ : MultiIndex n) (i : Fin n) :
    ((α + Pi.single i 1).choose δ : ℝ) =
      (α.choose δ : ℝ) + if 1 ≤ δ i then (α.choose (δ - Pi.single i 1) : ℝ) else 0 := by
  have hnat : (α + Pi.single i 1).choose δ =
      α.choose δ + if 1 ≤ δ i then α.choose (δ - Pi.single i 1) else 0 := by
    rw [MultiIndex.choose_eq_mul_prod_erase (α + Pi.single i 1) δ i,
      MultiIndex.choose_eq_mul_prod_erase α δ i,
      MultiIndex.choose_eq_mul_prod_erase α (δ - Pi.single i 1) i]
    have hrest1 :
        ∏ j ∈ Finset.univ.erase i, (((α + Pi.single i 1 : MultiIndex n)) j).choose (δ j) =
        ∏ j ∈ Finset.univ.erase i, (α j).choose (δ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, add_zero]
    have hrest2 :
        ∏ j ∈ Finset.univ.erase i, (α j).choose (((δ - Pi.single i 1 : MultiIndex n)) j) =
        ∏ j ∈ Finset.univ.erase i, (α j).choose (δ j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1, tsub_zero]
    rw [hrest1, hrest2]
    rcases Nat.eq_zero_or_pos (δ i) with h0 | hpos
    · rw [h0, Pi.add_apply, Pi.single_eq_same, Nat.choose_zero_right, one_mul]
      simp only [not_le.mpr Nat.one_pos, ↓reduceIte, Nat.choose_zero_right, add_zero]
      exact (one_mul _).symm
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply, Pi.single_eq_same, hm,
        Nat.succ_sub_one]
      have hp : 1 ≤ m.succ := Nat.succ_pos m
      simp only [hp, ↓reduceIte]
      rw [Nat.choose_succ_succ]; ring
  exact_mod_cast hnat

private lemma partialDerivAlpha_compose_le1 {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α γ : MultiIndex n} (hγ : γ.degree ≤ 1)
    {g : Euc n → F} (hg : ContDiff ℝ ((α.degree + γ.degree : ℕ)) g) (z : Euc n) :
    α.partialDerivAlpha (γ.partialDerivAlpha g) z = (α + γ).partialDerivAlpha g z := by
  suffices h : ∀ k : ℕ, ∀ β : MultiIndex n, β.degree = k → k ≤ 1 →
      ∀ f : Euc n → F, ContDiff ℝ ((α.degree + k : ℕ)) f →
      α.partialDerivAlpha (β.partialDerivAlpha f) z = (α + β).partialDerivAlpha f z from
    h γ.degree γ rfl hγ g hg
  intro k
  cases k with
  | zero =>
    intro β hβ _ f _
    have hmem := MultiIndex.mem_degreeLeFinset_iff.mpr hβ.le
    rw [degreeLeFinset_zero_eq, Finset.mem_singleton] at hmem; subst hmem
    have h0 : MultiIndex.partialDerivAlpha (0 : MultiIndex n) f = f := by
      funext u; exact MultiIndex.partialDerivAlpha_zero f u
    rw [h0, add_zero]
  | succ k =>
    intro β hβ hk1 f hf
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
    have hβ1 : β = Pi.single i 1 := by
      have hd : (β - Pi.single i 1).degree = 0 := by
        rw [degree_sub_of_le (by intro j; by_cases hj : j = i <;> simp [hj, hi]),
          MultiIndex.degree_single]; omega
      have hmem := MultiIndex.mem_degreeLeFinset_iff.mpr hd.le
      rw [degreeLeFinset_zero_eq, Finset.mem_singleton] at hmem
      calc β = (β - Pi.single i 1) + Pi.single i 1 := (sub_single_add_single hi).symm
        _ = Pi.single i 1 := by rw [hmem, zero_add]
    rw [hβ1]
    have hfun : MultiIndex.partialDerivAlpha (Pi.single i 1) f =
        PaperLib.Analysis.PDE.partialDeriv i f := by
      funext u; exact MultiIndex.partialDerivAlpha_single_one i f u
    rw [hfun, MultiIndex.partialDerivAlpha_add_single_inner α i hf.contDiffAt]

private lemma contDiff_finsetSum {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → Euc n → F}
    (hf : ∀ i ∈ s, ContDiff ℝ (k : ℕ) (f i)) :
    ContDiff ℝ (k : ℕ) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact contDiff_const
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end Helpers

/-! ### Spatial Multi-Index Derivatives and Boundedness Predicates -/

section Derivatives

/-- Pointwise continuous linear map composition commutes with `MultiIndex.partialDerivAlpha`. -/
theorem partialDerivAlpha_clm {n : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (α : MultiIndex n) {f : Euc n → F} (hf : ContDiff ℝ (α.degree : ℕ) f)
    (x : Euc n) :
    α.partialDerivAlpha (fun y ↦ L (f y)) x = L (α.partialDerivAlpha f x) := by
  suffices h : ∀ k : ℕ, ∀ β : MultiIndex n, β.degree = k →
      ∀ g : Euc n → F, ContDiff ℝ (k : ℕ) g →
      ∀ z : Euc n, β.partialDerivAlpha (fun y ↦ L (g y)) z = L (β.partialDerivAlpha g z) from
    h α.degree α rfl f hf x
  intro k
  induction k with
  | zero =>
    intro β hβ g _ z
    have hmem := MultiIndex.mem_degreeLeFinset_iff.mpr hβ.le
    rw [degreeLeFinset_zero_eq, Finset.mem_singleton] at hmem; subst hmem; simp
  | succ k ih =>
    intro β hβ g hg z
    obtain ⟨i, hi⟩ := le_of_exists_pos (by omega : 1 ≤ β.degree)
    let γ := β - Pi.single i 1
    have hβeq : γ + Pi.single i 1 = β := sub_single_add_single hi
    have hγdeg : γ.degree = k := by
      have hadd := MultiIndex.degree_add γ (Pi.single i 1)
      rw [hβeq, MultiIndex.degree_single] at hadd; omega
    have hLg : ContDiff ℝ ((γ.degree + 1 : ℕ)) (fun y ↦ L (g y)) := by
      rw [hγdeg]; exact L.contDiff.comp hg
    have hg_cd : ContDiff ℝ ((γ.degree + 1 : ℕ)) g := by rw [hγdeg]; exact hg
    rw [← hβeq, MultiIndex.partialDerivAlpha_add_single γ i hLg.contDiffAt,
      MultiIndex.partialDerivAlpha_add_single γ i hg_cd.contDiffAt]
    have hfun : γ.partialDerivAlpha (fun y ↦ L (g y)) = fun y ↦ L (γ.partialDerivAlpha g y) := by
      funext y; exact ih γ hγdeg g (hg.of_le (by exact_mod_cast Nat.le_succ k)) y
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (γ.partialDerivAlpha g) z :=
      ((MultiIndex.ContDiff.partialDerivAlpha hg_cd γ
        (by norm_cast; omega)).contDiffAt).differentiableAt one_ne_zero
    simp only [PaperLib.Analysis.PDE.partialDeriv_apply]
    change fderiv ℝ (L ∘ γ.partialDerivAlpha g) z (EuclideanSpace.single i 1) =
      L (fderiv ℝ (γ.partialDerivAlpha g) z (EuclideanSpace.single i 1))
    rw [fderiv_comp _ L.differentiableAt hdiff]; simp

/-- Multi-index spatial partial derivative `D^α w(x, t)` of a space-time field `w : ℝ^n → ℝ → F`. -/
def spatialPartial {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex n) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) : F :=
  α.partialDerivAlpha (fun y ↦ w y t) x

/-- Definitional equation for `spatialPartial`. -/
theorem spatialPartial_def {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex n) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) :
    spatialPartial α w x t = α.partialDerivAlpha (fun y ↦ w y t) x := by
  rw [spatialPartial]

@[simp]
theorem spatialPartial_zero {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) :
    spatialPartial 0 w x t = w x t :=
  MultiIndex.partialDerivAlpha_zero (fun y ↦ w y t) x

theorem spatialPartial_single_one {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin n) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) :
    spatialPartial (Pi.single i 1) w x t = PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x :=
  MultiIndex.partialDerivAlpha_single_one i (fun y ↦ w y t) x

theorem spatialPartial_add {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex n) {u v : Euc n → ℝ → F} {x : Euc n} {t : ℝ}
    (hu : ContDiffAt ℝ (α.degree : ℕ) (fun y ↦ u y t) x)
    (hv : ContDiffAt ℝ (α.degree : ℕ) (fun y ↦ v y t) x) :
    spatialPartial α (fun y τ ↦ u y τ + v y τ) x t =
      spatialPartial α u x t + spatialPartial α v x t :=
  MultiIndex.partialDerivAlpha_add α hu hv

theorem spatialPartial_sub {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex n) {u v : Euc n → ℝ → F} {x : Euc n} {t : ℝ}
    (hu : ContDiffAt ℝ (α.degree : ℕ) (fun y ↦ u y t) x)
    (hv : ContDiffAt ℝ (α.degree : ℕ) (fun y ↦ v y t) x) :
    spatialPartial α (fun y τ ↦ u y τ - v y τ) x t =
      spatialPartial α u x t - spatialPartial α v x t :=
  MultiIndex.partialDerivAlpha_sub α hu hv

theorem spatialPartial_const_smul {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex n) (c : ℝ) {w : Euc n → ℝ → F} {x : Euc n} {t : ℝ}
    (hw : ContDiffAt ℝ (α.degree : ℕ) (fun y ↦ w y t) x) :
    spatialPartial α (fun y τ ↦ c • w y τ) x t = c • spatialPartial α w x t :=
  MultiIndex.partialDerivAlpha_const_smul α c hw

theorem spatialPartial_neg {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : MultiIndex n) (w : Euc n → ℝ → F) (x : Euc n) (t : ℝ) :
    spatialPartial α (fun y τ ↦ -w y τ) x t = -spatialPartial α w x t :=
  MultiIndex.partialDerivAlpha_neg α (fun y ↦ w y t) x

theorem spatialPartial_clm {n : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (α : MultiIndex n) {w : Euc n → ℝ → F} {t : ℝ}
    (hw : ContDiff ℝ (α.degree : ℕ) (fun y ↦ w y t)) (x : Euc n) :
    spatialPartial α (fun y τ ↦ L (w y τ)) x t = L (spatialPartial α w x t) :=
  partialDerivAlpha_clm L α hw x

/-- Spatial gradient vector `D_x w(x, t) ∈ ℝⁿ` of a scalar field `w : ℝⁿ → ℝ → ℝ`. -/
def spatialGradVec {n : ℕ} (w : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) : Euc n :=
  WithLp.toLp 2 fun i ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x

/-- Definitional coordinate formula for `spatialGradVec`. -/
theorem spatialGradVec_def {n : ℕ} (w : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    spatialGradVec w x t =
      WithLp.toLp 2 fun i ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x := by
  rw [spatialGradVec]

@[simp]
theorem spatialGradVec_apply {n : ℕ} (w : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) (i : Fin n) :
    spatialGradVec w x t i = PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x := by
  rw [spatialGradVec]

theorem spatialGradVec_eq_sum_single {n : ℕ} (w : Euc n → ℝ → ℝ) (x : Euc n) (t : ℝ) :
    spatialGradVec w x t =
      ∑ i : Fin n,
        PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x •
          (EuclideanSpace.single i (1 : ℝ) : Euc n) :=
  euc_eq_sum_single (spatialGradVec w x t)

theorem norm_spatialGradVec_eq_fderiv {n : ℕ} {w : Euc n → ℝ → ℝ} {x : Euc n} {t : ℝ} :
    ‖spatialGradVec w x t‖ = ‖fderiv ℝ (fun y ↦ w y t) x‖ := by
  have hv_inner : ∀ ξ : Euc n, fderiv ℝ (fun y ↦ w y t) x ξ = ⟪spatialGradVec w x t, ξ⟫_ℝ := by
    intro ξ
    conv_lhs => rw [euc_eq_sum_single ξ, map_sum]
    simp only [map_smul, smul_eq_mul, PiLp.inner_apply, spatialGradVec_apply,
      RCLike.inner_apply, conj_trivial, PaperLib.Analysis.PDE.partialDeriv_apply]
  refine le_antisymm ?_ ?_
  · have hn : ‖spatialGradVec w x t‖ ^ 2 = ‖spatialGradVec w x t‖ * ‖spatialGradVec w x t‖ :=
      sq _
    by_cases hz : spatialGradVec w x t = 0
    · simp [hz]
    · have hpos : 0 < ‖spatialGradVec w x t‖ := norm_pos_iff.mpr hz
      have h1 : ‖spatialGradVec w x t‖ ^ 2 ≤
          ‖fderiv ℝ (fun y ↦ w y t) x‖ * ‖spatialGradVec w x t‖ := by
        calc ‖spatialGradVec w x t‖ ^ 2
            = ⟪spatialGradVec w x t, spatialGradVec w x t⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
          _ = fderiv ℝ (fun y ↦ w y t) x (spatialGradVec w x t) := (hv_inner _).symm
          _ ≤ ‖fderiv ℝ (fun y ↦ w y t) x (spatialGradVec w x t)‖ := Real.le_norm_self _
          _ ≤ ‖fderiv ℝ (fun y ↦ w y t) x‖ * ‖spatialGradVec w x t‖ :=
              ContinuousLinearMap.le_opNorm _ _
      exact le_of_mul_le_mul_right (hn ▸ h1) hpos
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    rw [hv_inner ξ, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _

theorem spatialPartial_spatialGradVec {n : ℕ} (β : MultiIndex n) {w : Euc n → ℝ → ℝ} {t : ℝ}
    (hw : ContDiff ℝ ((β.degree + 1 : ℕ)) (fun y ↦ w y t)) (x : Euc n) :
    spatialPartial β (spatialGradVec w) x t =
      WithLp.toLp 2 fun i ↦ spatialPartial (β + Pi.single i 1) w x t := by
  let L_smul : Fin n → ℝ →L[ℝ] Euc n :=
    fun i ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ) : Euc n)
  have hfun : (fun y ↦ spatialGradVec w y t) =
      ∑ i : Fin n, fun y ↦
        L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y) := by
    funext y; rw [spatialGradVec_eq_sum_single]; simp [L_smul]
  have hsingle_cd : ∀ i : Fin n,
      ContDiff ℝ (β.degree : ℕ) (fun y ↦
        L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y)) := by
    intro i; refine (L_smul i).contDiff.comp ?_
    have h1 : PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) =
        MultiIndex.partialDerivAlpha (Pi.single i 1) (fun z ↦ w z t) := by
      funext y; exact (MultiIndex.partialDerivAlpha_single_one i _ y).symm
    change ContDiff ℝ (β.degree : ℕ) (PaperLib.Analysis.PDE.partialDeriv i fun z ↦ w z t)
    rw [h1]
    exact MultiIndex.ContDiff.partialDerivAlpha hw (Pi.single i 1)
      (by rw [MultiIndex.degree_single]; norm_cast)
  rw [spatialPartial, hfun]
  have hsum : β.partialDerivAlpha
      (∑ i : Fin n, fun y ↦ L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y)) x =
      ∑ i : Fin n, β.partialDerivAlpha
        (fun y ↦ L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y)) x := by
    clear hfun
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [MultiIndex.partialDerivAlpha_zero_fun]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      have ha_cd := (hsingle_cd a).contDiffAt (x := x)
      have hs_cd : ContDiff ℝ (β.degree : ℕ) (∑ i ∈ s, fun y ↦
          L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y)) :=
        contDiff_finsetSum s fun i _ ↦ hsingle_cd i
      have hadd :
          ((fun y ↦ L_smul a (PaperLib.Analysis.PDE.partialDeriv a (fun z ↦ w z t) y)) +
            ∑ i ∈ s, fun y ↦
              L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y)) =
          fun y ↦ L_smul a (PaperLib.Analysis.PDE.partialDeriv a (fun z ↦ w z t) y) +
            (∑ i ∈ s, fun y ↦
              L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y)) y := rfl
      rw [hadd, MultiIndex.partialDerivAlpha_add β ha_cd hs_cd.contDiffAt, ih]
  rw [hsum]
  have hterm : ∀ i : Fin n, β.partialDerivAlpha
      (fun y ↦ L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y)) x =
      spatialPartial (β + Pi.single i 1) w x t • (EuclideanSpace.single i (1 : ℝ) : Euc n) := by
    intro i
    have hi_cd : ContDiff ℝ (β.degree : ℕ)
        (fun y ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) y) := by
      have h1 : PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) =
          MultiIndex.partialDerivAlpha (Pi.single i 1) (fun z ↦ w z t) := by
        funext y; exact (MultiIndex.partialDerivAlpha_single_one i _ y).symm
      change ContDiff ℝ (β.degree : ℕ) (PaperLib.Analysis.PDE.partialDeriv i fun z ↦ w z t)
      rw [h1]
      exact MultiIndex.ContDiff.partialDerivAlpha hw (Pi.single i 1)
        (by rw [MultiIndex.degree_single]; norm_cast)
    rw [partialDerivAlpha_clm (L_smul i) β hi_cd x]
    simp only [L_smul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [spatialPartial, MultiIndex.partialDerivAlpha_add_single_inner β i hw.contDiffAt]
  simp_rw [hterm]
  exact (euc_eq_sum_single (WithLp.toLp 2 fun i ↦
    spatialPartial (β + Pi.single i 1) w x t)).symm

/-- Predicate asserting that `w(·, t)` is `C^s` in space for every `t ∈ [0, T]` with uniformly
bounded spatial derivatives `D^α w` for all `|α| ≤ s`. -/
def HasBoundedSpatialDerivs (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, ContDiff ℝ (s : ℕ) (fun x ↦ w x t)) ∧
    ∃ M, ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖spatialPartial α w x t‖ ≤ M

theorem hasBoundedSpatialDerivs_iff {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    HasBoundedSpatialDerivs n T s w ↔
      (∀ t ∈ Set.Icc (0 : ℝ) T, ContDiff ℝ (s : ℕ) (fun x ↦ w x t)) ∧
        ∃ M, ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
          ‖spatialPartial α w x t‖ ≤ M := Iff.rfl

theorem HasBoundedSpatialDerivs.mono {n : ℕ} {T : ℝ} {s₁ s₂ : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (h : HasBoundedSpatialDerivs n T s₂ w) (hs : s₁ ≤ s₂) :
    HasBoundedSpatialDerivs n T s₁ w := by
  refine ⟨fun t ht ↦ (h.1 t ht).of_le (by exact_mod_cast hs), ?_⟩
  rcases h.2 with ⟨M, hM⟩
  refine ⟨M, fun α hα x t ht ↦ hM α ?_ x t ht⟩
  rw [MultiIndex.mem_degreeLeFinset_iff] at hα ⊢; exact hα.trans hs

theorem HasBoundedSpatialDerivs.of_clm {n : ℕ} {T : ℝ} {s : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {w : Euc n → ℝ → F} (hw : HasBoundedSpatialDerivs n T s w) :
    HasBoundedSpatialDerivs n T s (fun x t ↦ L (w x t)) := by
  refine ⟨fun t ht ↦ L.contDiff.comp (hw.1 t ht), ?_⟩
  rcases hw.2 with ⟨M, hM⟩
  refine ⟨‖L‖ * max M 0, fun α hα x t ht ↦ ?_⟩
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_clm L α ((hw.1 t ht).of_le (by exact_mod_cast hdeg)) x]
  exact (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hM α hα x t ht).trans (le_max_left M 0)) (norm_nonneg L))

theorem HasBoundedSpatialDerivs.add {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasBoundedSpatialDerivs n T s u) (hv : HasBoundedSpatialDerivs n T s v) :
    HasBoundedSpatialDerivs n T s (fun x t ↦ u x t + v x t) := by
  refine ⟨fun t ht ↦ (hu.1 t ht).add (hv.1 t ht), ?_⟩
  rcases hu.2 with ⟨M₁, hM₁⟩; rcases hv.2 with ⟨M₂, hM₂⟩
  refine ⟨M₁ + M₂, fun α hα x t ht ↦ ?_⟩
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_add α ((hu.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt
    ((hv.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hM₁ α hα x t ht) (hM₂ α hα x t ht))

theorem HasBoundedSpatialDerivs.sub {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasBoundedSpatialDerivs n T s u) (hv : HasBoundedSpatialDerivs n T s v) :
    HasBoundedSpatialDerivs n T s (fun x t ↦ u x t - v x t) := by
  refine ⟨fun t ht ↦ (hu.1 t ht).sub (hv.1 t ht), ?_⟩
  rcases hu.2 with ⟨M₁, hM₁⟩; rcases hv.2 with ⟨M₂, hM₂⟩
  refine ⟨M₁ + M₂, fun α hα x t ht ↦ ?_⟩
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_sub α ((hu.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt
    ((hv.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (hM₁ α hα x t ht) (hM₂ α hα x t ht))

theorem HasBoundedSpatialDerivs.const_smul {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T s w) :
    HasBoundedSpatialDerivs n T s (fun x t ↦ c • w x t) := by
  refine ⟨fun t ht ↦ contDiff_const.smul (hw.1 t ht), ?_⟩
  rcases hw.2 with ⟨M, hM⟩
  refine ⟨|c| * max M 0, fun α hα x t ht ↦ ?_⟩
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_const_smul α c ((hw.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hM α hα x t ht).trans (le_max_left M 0)) (abs_nonneg c)

theorem HasBoundedSpatialDerivs.partial {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T (s + 1) w) (β : MultiIndex n) (hβ : β.degree ≤ 1) :
    HasBoundedSpatialDerivs n T s (spatialPartial β w) := by
  refine ⟨fun t ht ↦ MultiIndex.ContDiff.partialDerivAlpha (hw.1 t ht) β
    (by rw [← Nat.cast_add]; exact_mod_cast (by omega : s + β.degree ≤ s + 1)), ?_⟩
  rcases hw.2 with ⟨M, hM⟩
  refine ⟨M, fun α hα x t ht ↦ ?_⟩
  have hαdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  have hcd : ContDiff ℝ ((α.degree + β.degree : ℕ)) (fun y ↦ w y t) :=
    (hw.1 t ht).of_le (by exact_mod_cast (by omega : α.degree + β.degree ≤ s + 1))
  change ‖α.partialDerivAlpha (fun y ↦ β.partialDerivAlpha (fun z ↦ w z t) y) x‖ ≤ M
  rw [partialDerivAlpha_compose_le1 hβ hcd x]
  exact hM (α + β) (MultiIndex.mem_degreeLeFinset_iff.mpr (by rw [MultiIndex.degree_add]; omega))
    x t ht

theorem HasBoundedSpatialDerivs.spatialGradVec {n : ℕ} {T : ℝ} {s : ℕ} {w : Euc n → ℝ → ℝ}
    (hw : HasBoundedSpatialDerivs n T (s + 1) w) :
    HasBoundedSpatialDerivs n T s (spatialGradVec w) := by
  let L_smul : Fin n → ℝ →L[ℝ] Euc n :=
    fun i ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ) : Euc n)
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hcd : ContDiff ℝ (s : ℕ) (∑ i : Fin n, fun x ↦
        L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) x)) := by
      refine contDiff_finsetSum Finset.univ fun i _ ↦ (L_smul i).contDiff.comp ?_
      have h1 : PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) =
          MultiIndex.partialDerivAlpha (Pi.single i 1) (fun z ↦ w z t) := by
        funext x; exact (MultiIndex.partialDerivAlpha_single_one i _ x).symm
      change ContDiff ℝ (s : ℕ) (PaperLib.Analysis.PDE.partialDeriv i fun z ↦ w z t)
      rw [h1]
      exact MultiIndex.ContDiff.partialDerivAlpha (hw.1 t ht) (Pi.single i 1)
        (by rw [MultiIndex.degree_single]; norm_cast)
    have heq : (fun x ↦ Papers.arxiv_2611_15678.spatialGradVec w x t) = ∑ i : Fin n, fun x ↦
        L_smul i (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t) x) := by
      funext x; rw [spatialGradVec_eq_sum_single]; simp [L_smul]
    rw [heq]; exact hcd
  · rcases hw.2 with ⟨M, hM⟩
    refine ⟨(n : ℝ) * max M 0, fun α hα x t ht ↦ ?_⟩
    have hαdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
    rw [spatialPartial_spatialGradVec α
      ((hw.1 t ht).of_le (by exact_mod_cast Nat.add_le_add_right hαdeg 1)) x]
    calc ‖WithLp.toLp 2 (fun i ↦ spatialPartial (α + Pi.single i 1) w x t)‖
        ≤ ∑ i : Fin n, ‖spatialPartial (α + Pi.single i 1) w x t‖ := by
          calc ‖WithLp.toLp 2 (fun i ↦ spatialPartial (α + Pi.single i 1) w x t)‖
              = ‖∑ i : Fin n, spatialPartial (α + Pi.single i 1) w x t •
                  (EuclideanSpace.single i (1 : ℝ) : Euc n)‖ := by
                congr 1; exact euc_eq_sum_single _
            _ ≤ ∑ i : Fin n, ‖spatialPartial (α + Pi.single i 1) w x t •
                  (EuclideanSpace.single i (1 : ℝ) : Euc n)‖ := norm_sum_le _ _
            _ = ∑ i : Fin n, ‖spatialPartial (α + Pi.single i 1) w x t‖ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [norm_smul, norm_single_one, mul_one]
      _ ≤ ∑ _i : Fin n, max M 0 := Finset.sum_le_sum fun i _ ↦ (hM _
          (MultiIndex.mem_degreeLeFinset_iff.mpr
            (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)) x t ht).trans
          (le_max_left M 0)
      _ = (n : ℝ) * max M 0 := by simp

end Derivatives

/-! ### Spatial Norms `|w|_s`, `[w]_σ`, and `|w|_{s, σ}` -/

section Norms

/-- Integer-order spatial norm `|w|_s = sup_{|α| ≤ s, x ∈ ℝⁿ, t ∈ [0, T]} ‖D^α w(x, t)‖`. -/
def spatialNorm (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s, ∃ x : Euc n,
    ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖spatialPartial α w x t‖})

/-- Definitional formula for `spatialNorm`. -/
theorem spatialNorm_def (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    spatialNorm n T s w =
      sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s, ∃ x : Euc n,
        ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖spatialPartial α w x t‖}) := by
  rw [spatialNorm]

private lemma bddAbove_spatialNorm_set {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T s w) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s, ∃ x : Euc n,
      ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖spatialPartial α w x t‖}) := by
  rcases hw.2 with ⟨M, hM⟩
  refine ⟨max M 0, ?_⟩
  rintro r (rfl | ⟨α, hα, x, t, ht, rfl⟩)
  · exact le_max_right M 0
  · exact (hM α hα x t ht).trans (le_max_left M 0)

theorem spatialNorm_nonneg (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    0 ≤ spatialNorm n T s w := by
  by_cases hbdd : BddAbove (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
      ∃ x : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, r = ‖spatialPartial α w x t‖})
  · exact le_csSup hbdd (mem_insert 0 _)
  · rw [spatialNorm, Real.sSup_of_not_bddAbove hbdd]

theorem norm_spatialPartial_le {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T s w) {α : MultiIndex n}
    (hα : α ∈ MultiIndex.degreeLeFinset n s) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖spatialPartial α w x t‖ ≤ spatialNorm n T s w :=
  le_csSup (bddAbove_spatialNorm_set hw) (Or.inr ⟨α, hα, x, t, ht, rfl⟩)

theorem norm_le_spatialNorm {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T s w) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖w x t‖ ≤ spatialNorm n T s w := by
  have h0 : (0 : MultiIndex n) ∈ MultiIndex.degreeLeFinset n s := by
    rw [MultiIndex.mem_degreeLeFinset_iff, MultiIndex.degree_zero]; exact Nat.zero_le s
  simpa using norm_spatialPartial_le hw h0 x ht

theorem spatialNorm_le {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖spatialPartial α w x t‖ ≤ M) :
    spatialNorm n T s w ≤ M := by
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨α, hα, x, t, ht, rfl⟩)
  · exact hM0
  · exact hM α hα x t ht

theorem spatialNorm_mono {n : ℕ} {T : ℝ} {s₁ s₂ : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T s₂ w) (hs : s₁ ≤ s₂) :
    spatialNorm n T s₁ w ≤ spatialNorm n T s₂ w :=
  spatialNorm_le (spatialNorm_nonneg n T s₂ w) fun _ hα x _ ht ↦
    norm_spatialPartial_le hw (MultiIndex.mem_degreeLeFinset_iff.mpr
      ((MultiIndex.mem_degreeLeFinset_iff.mp hα).trans hs)) x ht

theorem spatialNorm_add_le {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasBoundedSpatialDerivs n T s u) (hv : HasBoundedSpatialDerivs n T s v) :
    spatialNorm n T s (fun x t ↦ u x t + v x t) ≤ spatialNorm n T s u + spatialNorm n T s v := by
  refine spatialNorm_le (add_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
    fun α hα x t ht ↦ ?_
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_add α ((hu.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt
    ((hv.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (norm_spatialPartial_le hu hα x ht)
    (norm_spatialPartial_le hv hα x ht))

theorem spatialNorm_sub_le {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasBoundedSpatialDerivs n T s u) (hv : HasBoundedSpatialDerivs n T s v) :
    spatialNorm n T s (fun x t ↦ u x t - v x t) ≤ spatialNorm n T s u + spatialNorm n T s v := by
  refine spatialNorm_le (add_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
    fun α hα x t ht ↦ ?_
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_sub α ((hu.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt
    ((hv.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (norm_spatialPartial_le hu hα x ht)
    (norm_spatialPartial_le hv hα x ht))

theorem spatialNorm_smul_le {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T s w) :
    spatialNorm n T s (fun x t ↦ c • w x t) ≤ |c| * spatialNorm n T s w := by
  refine spatialNorm_le (mul_nonneg (abs_nonneg c) (spatialNorm_nonneg _ _ _ _))
    fun α hα x t ht ↦ ?_
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_const_smul α c ((hw.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_spatialPartial_le hw hα x ht) (abs_nonneg c)

theorem spatialNorm_clm_le {n : ℕ} {T : ℝ} {s : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {w : Euc n → ℝ → F} (hw : HasBoundedSpatialDerivs n T s w) :
    spatialNorm n T s (fun x t ↦ L (w x t)) ≤ ‖L‖ * spatialNorm n T s w := by
  refine spatialNorm_le (mul_nonneg (norm_nonneg L) (spatialNorm_nonneg _ _ _ _))
    fun α hα x t ht ↦ ?_
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_clm L α ((hw.1 t ht).of_le (by exact_mod_cast hdeg)) x]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_spatialPartial_le hw hα x ht)
    (norm_nonneg L))

theorem spatialNorm_spatialGradVec_le {n : ℕ} {T : ℝ} {s : ℕ} {w : Euc n → ℝ → ℝ}
    (hw : HasBoundedSpatialDerivs n T (s + 1) w) :
    spatialNorm n T s (spatialGradVec w) ≤ (n : ℝ) * spatialNorm n T (s + 1) w := by
  refine spatialNorm_le (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _))
    fun α hα x t ht ↦ ?_
  have hαdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_spatialGradVec α
    ((hw.1 t ht).of_le (by exact_mod_cast Nat.add_le_add_right hαdeg 1)) x]
  calc ‖WithLp.toLp 2 (fun i ↦ spatialPartial (α + Pi.single i 1) w x t)‖
      ≤ ∑ i : Fin n, ‖spatialPartial (α + Pi.single i 1) w x t‖ := by
        calc ‖WithLp.toLp 2 (fun i ↦ spatialPartial (α + Pi.single i 1) w x t)‖
            = ‖∑ i : Fin n, spatialPartial (α + Pi.single i 1) w x t •
                (EuclideanSpace.single i (1 : ℝ) : Euc n)‖ := by
              congr 1; exact euc_eq_sum_single _
          _ ≤ ∑ i : Fin n, ‖spatialPartial (α + Pi.single i 1) w x t •
                (EuclideanSpace.single i (1 : ℝ) : Euc n)‖ := norm_sum_le _ _
          _ = ∑ i : Fin n, ‖spatialPartial (α + Pi.single i 1) w x t‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [norm_smul, norm_single_one, mul_one]
    _ ≤ ∑ _i : Fin n, spatialNorm n T (s + 1) w := Finset.sum_le_sum fun i _ ↦
        norm_spatialPartial_le hw (MultiIndex.mem_degreeLeFinset_iff.mpr
          (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)) x ht
    _ = (n : ℝ) * spatialNorm n T (s + 1) w := by simp

theorem spatialNorm_le_of_partials {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T (s + 1) w) :
    spatialNorm n T (s + 1) w ≤
      spatialNorm n T 0 w +
        ∑ i : Fin n, spatialNorm n T s (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i
          (fun y ↦ w y t) x) := by
  have hnonneg : 0 ≤ spatialNorm n T 0 w +
      ∑ i : Fin n, spatialNorm n T s (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i
        (fun y ↦ w y t) x) :=
    add_nonneg (spatialNorm_nonneg _ _ _ _)
      (Finset.sum_nonneg fun i _ ↦ spatialNorm_nonneg _ _ _ _)
  refine spatialNorm_le hnonneg fun α hα x t ht ↦ ?_
  have hαdeg : α.degree ≤ s + 1 := MultiIndex.mem_degreeLeFinset_iff.mp hα
  by_cases h0 : α.degree = 0
  · exact (norm_spatialPartial_le (hw.mono (Nat.zero_le _))
      (MultiIndex.mem_degreeLeFinset_iff.mpr h0.le) x ht).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ spatialNorm_nonneg _ _ _ _))
  · obtain ⟨i, hi⟩ := le_of_exists_pos (Nat.pos_of_ne_zero h0)
    let γ := α - Pi.single i 1
    have hαeq : γ + Pi.single i 1 = α := sub_single_add_single hi
    have hγdeg : γ.degree ≤ s := by
      have hadd := MultiIndex.degree_add γ (Pi.single i 1)
      rw [hαeq, MultiIndex.degree_single] at hadd; omega
    have hγ_cd : ContDiffAt ℝ (γ.degree + 1 : ℕ) (fun y ↦ w y t) x :=
      ((hw.1 t ht).of_le (by exact_mod_cast (by omega : γ.degree + 1 ≤ s + 1))).contDiffAt
    rw [spatialPartial, ← hαeq, MultiIndex.partialDerivAlpha_add_single_inner γ i hγ_cd]
    have heq_i : (fun y τ ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z τ) y) =
        spatialPartial (Pi.single i 1) w := by
      funext y τ; exact (spatialPartial_single_one i w y τ).symm
    have hpi : HasBoundedSpatialDerivs n T s
        (fun y τ ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z τ) y) := by
      rw [heq_i]; exact hw.partial (Pi.single i 1) (by rw [MultiIndex.degree_single])
    have hle := norm_spatialPartial_le hpi (MultiIndex.mem_degreeLeFinset_iff.mpr hγdeg) x ht
    have hsum_le : spatialNorm n T s (fun y τ ↦ PaperLib.Analysis.PDE.partialDeriv i
        (fun z ↦ w z τ) y) ≤ ∑ j : Fin n, spatialNorm n T s
        (fun y τ ↦ PaperLib.Analysis.PDE.partialDeriv j (fun z ↦ w z τ) y) :=
      Finset.single_le_sum
        (f := fun j : Fin n ↦ spatialNorm n T s
          (fun y τ ↦ PaperLib.Analysis.PDE.partialDeriv j (fun z ↦ w z τ) y))
        (fun j _ ↦ spatialNorm_nonneg n T s _) (mem_univ i)
    exact (hle.trans hsum_le).trans (le_add_of_nonneg_left (spatialNorm_nonneg _ _ _ _))

/-- Shared MVT Lipschitz estimate: `(s + 1)` spatial derivatives yield Lipschitz control on
all order `≤ s` partials with constant `n * |w|_{s + 1}`. -/
theorem HasBoundedSpatialDerivs.norm_partial_sub_le_mul_norm {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T (s + 1) w) {α : MultiIndex n}
    (hα : α ∈ MultiIndex.degreeLeFinset n s) (x y : Euc n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {M : ℝ} (hM : spatialNorm n T (s + 1) w ≤ M) :
    ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤ (n : ℝ) * M * ‖x - y‖ := by
  have hαdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  have hM0 : 0 ≤ M := (spatialNorm_nonneg _ _ _ _).trans hM
  let f : Euc n → F := fun z ↦ spatialPartial α w z t
  have hf_cd : ContDiff ℝ 1 f := MultiIndex.ContDiff.partialDerivAlpha (hw.1 t ht) α
    (by norm_cast; omega)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf_cd.contDiffAt.differentiableAt one_ne_zero)
    (fun z _ ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (Nat.cast_nonneg n) hM0) fun ξ ↦ by
        conv_lhs => rw [euc_eq_sum_single ξ, map_sum]
        calc ‖∑ i : Fin n, fderiv ℝ f z (ξ i • (EuclideanSpace.single i (1 : ℝ) : Euc n))‖
            ≤ ∑ i : Fin n, ‖ξ i • fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ) : Euc n)‖ := by
              simpa [map_smul] using norm_sum_le Finset.univ
                (fun i : Fin n ↦ ξ i • fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ) : Euc n))
          _ = ∑ i : Fin n, |ξ i| * ‖spatialPartial (α + Pi.single i 1) w z t‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              have hcomm : fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ) : Euc n) =
                  spatialPartial (α + Pi.single i 1) w z t :=
                (MultiIndex.partialDerivAlpha_add_single α i ((hw.1 t ht).of_le
                  (by exact_mod_cast (by omega : α.degree + 1 ≤ s + 1))).contDiffAt).symm
              rw [hcomm]
          _ ≤ ∑ _i : Fin n, ‖ξ‖ * M := Finset.sum_le_sum fun i _ ↦ mul_le_mul
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i)
              ((norm_spatialPartial_le hw (MultiIndex.mem_degreeLeFinset_iff.mpr
                (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega)) z ht).trans hM)
              (norm_nonneg _) (norm_nonneg ξ)
          _ = (n : ℝ) * M * ‖ξ‖ := by simp; ring)
    trivial trivial (x := y) (y := x)

/-- Unit-step spatial Hölder seminorm `[w]_σ` (`GGKTZ_revised.tex:492`). -/
def spatialHolderSemi (n : ℕ) (T σ : ℝ) {F : Type*} [NormedAddCommGroup F]
    (w : Euc n → ℝ → F) : ℝ :=
  sSup (insert (0 : ℝ) {r : ℝ | ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T,
    x ≠ y ∧ ‖x - y‖ ≤ 1 ∧ r = ‖w x t - w y t‖ / ‖x - y‖ ^ σ})

/-- Definitional formula for `spatialHolderSemi`. -/
theorem spatialHolderSemi_def (n : ℕ) (T σ : ℝ) {F : Type*} [NormedAddCommGroup F]
    (w : Euc n → ℝ → F) :
    spatialHolderSemi n T σ w =
      sSup (insert (0 : ℝ) {r : ℝ | ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T,
        x ≠ y ∧ ‖x - y‖ ≤ 1 ∧ r = ‖w x t - w y t‖ / ‖x - y‖ ^ σ}) := by
  rw [spatialHolderSemi]

theorem spatialHolderSemi_nonneg (n : ℕ) (T σ : ℝ) {F : Type*} [NormedAddCommGroup F]
    (w : Euc n → ℝ → F) : 0 ≤ spatialHolderSemi n T σ w := by
  by_cases hbdd : BddAbove (insert (0 : ℝ) {r : ℝ | ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T,
      x ≠ y ∧ ‖x - y‖ ≤ 1 ∧ r = ‖w x t - w y t‖ / ‖x - y‖ ^ σ})
  · exact le_csSup hbdd (mem_insert 0 _)
  · rw [spatialHolderSemi, Real.sSup_of_not_bddAbove hbdd]

theorem spatialHolderSemi_le {n : ℕ} {T σ H : ℝ} {F : Type*} [NormedAddCommGroup F]
    {w : Euc n → ℝ → F} (hH0 : 0 ≤ H)
    (hH : ∀ x y : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T, x ≠ y → ‖x - y‖ ≤ 1 →
      ‖w x t - w y t‖ ≤ H * ‖x - y‖ ^ σ) :
    spatialHolderSemi n T σ w ≤ H := by
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨x, y, t, ht, hxy, hle, rfl⟩)
  · exact hH0
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _)).mpr
      (hH x y t ht hxy hle)

/-- Full spatial Hölder norm `|w|_{s, σ}` from Section 2.1 (`GGKTZ_revised.tex:492-502`). -/
def spatialHolderNorm (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : ℝ :=
  if σ = 0 then spatialNorm n T s w
  else spatialNorm n T s w +
    sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
      ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
        r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ})

/-- Definitional formula for `spatialHolderNorm`. -/
theorem spatialHolderNorm_def (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    spatialHolderNorm n T s σ w =
      if σ = 0 then spatialNorm n T s w
      else spatialNorm n T s w +
        sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
          ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
            r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) := by
  rw [spatialHolderNorm]

@[simp]
theorem spatialHolderNorm_zero_exp (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    spatialHolderNorm n T s 0 w = spatialNorm n T s w := by
  simp [spatialHolderNorm]

theorem spatialHolderNorm_pos_exp {n : ℕ} {T : ℝ} {s : ℕ} {σ : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hσ : σ ≠ 0) (w : Euc n → ℝ → F) :
    spatialHolderNorm n T s σ w = spatialNorm n T s w +
      sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
        ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
          r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) := by
  rw [spatialHolderNorm]
  split_ifs with h
  · exact absurd h hσ
  · rfl

private lemma sSup_holder_nonneg (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    0 ≤ sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
      ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
        r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) := by
  by_cases hbdd : BddAbove (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
      ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
        r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ})
  · exact le_csSup hbdd (mem_insert 0 _)
  · rw [Real.sSup_of_not_bddAbove hbdd]

theorem spatialHolderNorm_nonneg (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    0 ≤ spatialHolderNorm n T s σ w := by
  rw [spatialHolderNorm]
  split_ifs
  · exact spatialNorm_nonneg _ _ _ _
  · exact add_nonneg (spatialNorm_nonneg _ _ _ _) (sSup_holder_nonneg _ _ _ _ _)

theorem spatialNorm_le_spatialHolderNorm (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    spatialNorm n T s w ≤ spatialHolderNorm n T s σ w := by
  rw [spatialHolderNorm]
  split_ifs
  · exact le_rfl
  · exact le_add_of_nonneg_right (sSup_holder_nonneg _ _ _ _ _)

/-- Predicate asserting `w` has finite spatial `C^{s, σ}` norm on `ℝⁿ × [0, T]`. -/
def HasFiniteSpatialHolder (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) : Prop :=
  HasBoundedSpatialDerivs n T s w ∧
    (σ ≠ 0 → ∃ H, ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤ H * ‖x - y‖ ^ σ)

theorem hasFiniteSpatialHolder_iff {n : ℕ} {T : ℝ} {s : ℕ} {σ : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (w : Euc n → ℝ → F) :
    HasFiniteSpatialHolder n T s σ w ↔
      HasBoundedSpatialDerivs n T s w ∧
        (σ ≠ 0 → ∃ H, ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n,
          ∀ t ∈ Set.Icc (0 : ℝ) T, x ≠ y → ‖x - y‖ ≤ 1 →
            ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤ H * ‖x - y‖ ^ σ) := Iff.rfl

theorem HasFiniteSpatialHolder.mono {n : ℕ} {T : ℝ} {s₁ s₂ : ℕ} {σ : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s₂ σ w) (hs : s₁ ≤ s₂) :
    HasFiniteSpatialHolder n T s₁ σ w := by
  refine ⟨hw.1.mono hs, fun hσ ↦ ?_⟩
  rcases hw.2 hσ with ⟨H, hH⟩
  refine ⟨H, fun α hα x y t ht hxy hle ↦ hH α ?_ x y t ht hxy hle⟩
  rw [MultiIndex.mem_degreeLeFinset_iff] at hα ⊢; exact hα.trans hs

theorem HasFiniteSpatialHolder.mono_exp {n : ℕ} {T σ₁ σ₂ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ₂ w) (hσ1 : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    HasFiniteSpatialHolder n T s σ₁ w := by
  refine ⟨hw.1, fun hσ1z ↦ ?_⟩
  have hσ2z : σ₂ ≠ 0 := fun h ↦ hσ1z (le_antisymm (hσ.trans h.le) hσ1)
  rcases hw.2 hσ2z with ⟨H, hH⟩
  refine ⟨max H 0, fun α hα x y t ht hxy hle ↦ ?_⟩
  have hstep := (hH α hα x y t ht hxy hle).trans
    (mul_le_mul_of_nonneg_right (le_max_left H 0) (Real.rpow_nonneg (norm_nonneg _) _))
  exact hstep.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr hxy) hle hσ) (le_max_right H 0))

private lemma bddAbove_holder_set {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) (hσ : σ ≠ 0) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
      ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
        r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) := by
  rcases hw.2 hσ with ⟨H, hH⟩
  refine ⟨max H 0, ?_⟩
  rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
  · exact le_max_right H 0
  · have hpos : 0 < ‖x - y‖ ^ σ := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _
    exact (div_le_iff₀ hpos).mpr ((hH α hα x y t ht hxy hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left H 0) hpos.le))

theorem spatialHolderNorm_le {n : ℕ} {T : ℝ} {s : ℕ} {σ M H : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F} (hσ : σ ≠ 0)
    (hM0 : 0 ≤ M) (hH0 : 0 ≤ H)
    (hM : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖spatialPartial α w x t‖ ≤ M)
    (hH : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n, ∀ t ∈ Set.Icc (0 : ℝ) T,
      x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤ H * ‖x - y‖ ^ σ) :
    spatialHolderNorm n T s σ w ≤ M + H := by
  rw [spatialHolderNorm_pos_exp hσ]
  refine add_le_add (spatialNorm_le hM0 hM) (csSup_le (insert_nonempty 0 _) ?_)
  rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
  · exact hH0
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _)).mpr
      (hH α hα x y t ht hxy hle)

theorem norm_partial_sub_le_of_pos {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) (hσ : 0 < σ) {α : MultiIndex n}
    (hα : α ∈ MultiIndex.degreeLeFinset n s) {x y : Euc n} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hle : ‖x - y‖ ≤ 1) :
    ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤
      spatialHolderNorm n T s σ w * ‖x - y‖ ^ σ := by
  by_cases hxy : x = y
  · simp only [hxy, sub_self, norm_zero]
    exact mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (Real.rpow_nonneg le_rfl σ)
  · have hpos : 0 < ‖x - y‖ ^ σ := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _
    have hmem := le_csSup (bddAbove_holder_set hw hσ.ne')
      (Or.inr ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
    have h1 := (div_le_iff₀ hpos).mp hmem
    have h2 : sSup (insert (0 : ℝ) {r : ℝ | ∃ β ∈ MultiIndex.degreeLeFinset n s,
        ∃ x' y' : Euc n, ∃ t' ∈ Set.Icc (0 : ℝ) T, x' ≠ y' ∧ ‖x' - y'‖ ≤ 1 ∧
          r = ‖spatialPartial β w x' t' - spatialPartial β w y' t'‖ / ‖x' - y'‖ ^ σ}) ≤
        spatialHolderNorm n T s σ w := by
      rw [spatialHolderNorm_pos_exp hσ.ne']
      exact le_add_of_nonneg_left (spatialNorm_nonneg _ _ _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos.le)

theorem norm_partial_sub_le_mul_rpow {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) (hσ0 : 0 ≤ σ) {α : MultiIndex n}
    (hα : α ∈ MultiIndex.degreeLeFinset n s) (x y : Euc n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤
      2 * spatialHolderNorm n T s σ w * ‖x - y‖ ^ σ := by
  by_cases hle : ‖x - y‖ ≤ 1
  · by_cases hσ : σ = 0
    · subst hσ; simp only [spatialHolderNorm_zero_exp, Real.rpow_zero, mul_one]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_spatialPartial_le hw.1 hα x ht, norm_spatialPartial_le hw.1 hα y ht])
    · have h1 := norm_partial_sub_le_of_pos hw (lt_of_le_of_ne hσ0 (Ne.symm hσ)) hα ht hle
      have hn : 0 ≤ spatialHolderNorm n T s σ w * ‖x - y‖ ^ σ :=
        mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      linarith
  · have hrpow : (1 : ℝ) ≤ ‖x - y‖ ^ σ := Real.one_le_rpow (not_le.mp hle).le hσ0
    have hsup : ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤ 2 * spatialNorm n T s w :=
      (norm_sub_le _ _).trans (by
        linarith [norm_spatialPartial_le hw.1 hα x ht, norm_spatialPartial_le hw.1 hα y ht])
    calc ‖spatialPartial α w x t - spatialPartial α w y t‖ ≤ 2 * spatialNorm n T s w := hsup
      _ ≤ 2 * spatialHolderNorm n T s σ w * 1 := by
          rw [mul_one]; linarith [spatialNorm_le_spatialHolderNorm n T s σ w]
      _ ≤ 2 * spatialHolderNorm n T s σ w * ‖x - y‖ ^ σ :=
          mul_le_mul_of_nonneg_left hrpow (by linarith [spatialHolderNorm_nonneg n T s σ w])

theorem spatialHolderNorm_mono {n : ℕ} {T σ : ℝ} {s₁ s₂ : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s₂ σ w) (hs : s₁ ≤ s₂) :
    spatialHolderNorm n T s₁ σ w ≤ spatialHolderNorm n T s₂ σ w := by
  by_cases hσ : σ = 0
  · subst hσ; simpa using spatialNorm_mono hw.1 hs
  · have hsemi : sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s₁,
        ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
          r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) ≤
        sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s₂,
          ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
            r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) := by
      refine csSup_le (insert_nonempty 0 _) ?_
      rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
      · exact sSup_holder_nonneg _ _ _ _ _
      · exact le_csSup (bddAbove_holder_set hw hσ) (Or.inr ⟨α, MultiIndex.mem_degreeLeFinset_iff.mpr
          ((MultiIndex.mem_degreeLeFinset_iff.mp hα).trans hs), x, y, t, ht, hxy, hle, rfl⟩)
    rw [spatialHolderNorm_pos_exp hσ, spatialHolderNorm_pos_exp hσ]
    exact add_le_add (spatialNorm_mono hw.1 hs) hsemi

theorem spatialHolderNorm_mono_exp {n : ℕ} {T σ₁ σ₂ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ₂ w) (hσ1 : 0 ≤ σ₁) (hσ : σ₁ ≤ σ₂) :
    spatialHolderNorm n T s σ₁ w ≤ spatialHolderNorm n T s σ₂ w := by
  by_cases hσ1z : σ₁ = 0
  · subst hσ1z; simpa using spatialNorm_le_spatialHolderNorm n T s σ₂ w
  · have hσ2z : σ₂ ≠ 0 := fun h ↦ hσ1z (le_antisymm (hσ.trans h.le) hσ1)
    rw [spatialHolderNorm_pos_exp hσ1z, spatialHolderNorm_pos_exp hσ2z]
    refine add_le_add le_rfl (csSup_le (insert_nonempty 0 _) ?_)
    rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
    · exact sSup_holder_nonneg _ _ _ _ _
    · have hpos2 : 0 < ‖x - y‖ ^ σ₂ := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _
      have hdiv : ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ₁ ≤
          ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ₂ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hpos2
          (Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr hxy) hle hσ)
      exact hdiv.trans (le_csSup (bddAbove_holder_set hw hσ2z)
        (Or.inr ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩))

theorem HasFiniteSpatialHolder.of_clm {n : ℕ} {T σ : ℝ} {s : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {w : Euc n → ℝ → F} (hw : HasFiniteSpatialHolder n T s σ w) :
    HasFiniteSpatialHolder n T s σ (fun x t ↦ L (w x t)) := by
  refine ⟨hw.1.of_clm L, fun hσ ↦ ?_⟩
  rcases hw.2 hσ with ⟨H, hH⟩
  refine ⟨‖L‖ * max H 0, fun α hα x y t ht hxy hle ↦ ?_⟩
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_clm L α ((hw.1.1 t ht).of_le (by exact_mod_cast hdeg)) x,
    spatialPartial_clm L α ((hw.1.1 t ht).of_le (by exact_mod_cast hdeg)) y, ← map_sub]
  exact (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((hH α hα x y t ht hxy hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left H 0) (Real.rpow_nonneg (norm_nonneg _) _)))
      (norm_nonneg L)) |>.trans_eq (by ring)

theorem HasFiniteSpatialHolder.add {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasFiniteSpatialHolder n T s σ u) (hv : HasFiniteSpatialHolder n T s σ v) :
    HasFiniteSpatialHolder n T s σ (fun x t ↦ u x t + v x t) := by
  refine ⟨hu.1.add hv.1, fun hσ ↦ ?_⟩
  rcases hu.2 hσ with ⟨H₁, hH₁⟩; rcases hv.2 hσ with ⟨H₂, hH₂⟩
  refine ⟨H₁ + H₂, fun α hα x y t ht hxy hle ↦ ?_⟩
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_add α ((hu.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt
    ((hv.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
    spatialPartial_add α ((hu.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt
    ((hv.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt]
  calc ‖(spatialPartial α u x t + spatialPartial α v x t) -
          (spatialPartial α u y t + spatialPartial α v y t)‖
      = ‖(spatialPartial α u x t - spatialPartial α u y t) +
          (spatialPartial α v x t - spatialPartial α v y t)‖ := by congr 1; abel
    _ ≤ H₁ * ‖x - y‖ ^ σ + H₂ * ‖x - y‖ ^ σ :=
        (norm_add_le _ _).trans (add_le_add (hH₁ α hα x y t ht hxy hle) (hH₂ α hα x y t ht hxy hle))
    _ = (H₁ + H₂) * ‖x - y‖ ^ σ := by ring

theorem HasFiniteSpatialHolder.const_smul {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) :
    HasFiniteSpatialHolder n T s σ (fun x t ↦ c • w x t) := by
  refine ⟨hw.1.const_smul c, fun hσ ↦ ?_⟩
  rcases hw.2 hσ with ⟨H, hH⟩
  refine ⟨|c| * max H 0, fun α hα x y t ht hxy hle ↦ ?_⟩
  have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  rw [spatialPartial_const_smul α c ((hw.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
    spatialPartial_const_smul α c ((hw.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
    ← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hH α hα x y t ht hxy hle).trans
    (mul_le_mul_of_nonneg_right (le_max_left H 0) (Real.rpow_nonneg (norm_nonneg _) _)))
    (abs_nonneg c) |>.trans_eq (by ring)

theorem HasFiniteSpatialHolder.sub {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasFiniteSpatialHolder n T s σ u) (hv : HasFiniteSpatialHolder n T s σ v) :
    HasFiniteSpatialHolder n T s σ (fun x t ↦ u x t - v x t) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hu.add (hv.const_smul (-1))

theorem spatialHolderNorm_add_le {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasFiniteSpatialHolder n T s σ u) (hv : HasFiniteSpatialHolder n T s σ v) :
    spatialHolderNorm n T s σ (fun x t ↦ u x t + v x t) ≤
      spatialHolderNorm n T s σ u + spatialHolderNorm n T s σ v := by
  by_cases hσ : σ = 0
  · subst hσ; simpa using spatialNorm_add_le hu.1 hv.1
  · rw [spatialHolderNorm_pos_exp hσ, spatialHolderNorm_pos_exp hσ, spatialHolderNorm_pos_exp hσ]
    have hsemi : sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
        ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
          r = ‖spatialPartial α (fun x' t' ↦ u x' t' + v x' t') x t -
              spatialPartial α (fun x' t' ↦ u x' t' + v x' t') y t‖ / ‖x - y‖ ^ σ}) ≤
        sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
          ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
            r = ‖spatialPartial α u x t - spatialPartial α u y t‖ / ‖x - y‖ ^ σ}) +
        sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n s,
          ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
            r = ‖spatialPartial α v x t - spatialPartial α v y t‖ / ‖x - y‖ ^ σ}) := by
      refine csSup_le (insert_nonempty 0 _) ?_
      rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
      · exact add_nonneg (sSup_holder_nonneg _ _ _ _ _) (sSup_holder_nonneg _ _ _ _ _)
      · have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
        have hpos : 0 < ‖x - y‖ ^ σ := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _
        rw [spatialPartial_add α ((hu.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt
          ((hv.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
          spatialPartial_add α ((hu.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt
          ((hv.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt]
        have htri : ‖(spatialPartial α u x t + spatialPartial α v x t) -
            (spatialPartial α u y t + spatialPartial α v y t)‖ ≤
            ‖spatialPartial α u x t - spatialPartial α u y t‖ +
            ‖spatialPartial α v x t - spatialPartial α v y t‖ := by
          calc ‖(spatialPartial α u x t + spatialPartial α v x t) -
                  (spatialPartial α u y t + spatialPartial α v y t)‖
              = ‖(spatialPartial α u x t - spatialPartial α u y t) +
                  (spatialPartial α v x t - spatialPartial α v y t)‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        calc ‖(spatialPartial α u x t + spatialPartial α v x t) -
                (spatialPartial α u y t + spatialPartial α v y t)‖ / ‖x - y‖ ^ σ
            ≤ (‖spatialPartial α u x t - spatialPartial α u y t‖ +
                ‖spatialPartial α v x t - spatialPartial α v y t‖) / ‖x - y‖ ^ σ :=
              div_le_div_of_nonneg_right htri hpos.le
          _ = ‖spatialPartial α u x t - spatialPartial α u y t‖ / ‖x - y‖ ^ σ +
                ‖spatialPartial α v x t - spatialPartial α v y t‖ / ‖x - y‖ ^ σ := by ring
          _ ≤ _ := add_le_add
              (le_csSup (bddAbove_holder_set hu hσ) (Or.inr ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩))
              (le_csSup (bddAbove_holder_set hv hσ) (Or.inr ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩))
    linarith [spatialNorm_add_le hu.1 hv.1]

theorem spatialHolderNorm_smul_le_const {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T s σ w) :
    spatialHolderNorm n T s σ (fun x t ↦ c • w x t) ≤ |c| * spatialHolderNorm n T s σ w := by
  by_cases hσ : σ = 0
  · subst hσ; simpa using spatialNorm_smul_le c hw.1
  · rw [spatialHolderNorm_pos_exp hσ, spatialHolderNorm_pos_exp hσ, mul_add]
    refine add_le_add (spatialNorm_smul_le c hw.1) (csSup_le (insert_nonempty 0 _) ?_)
    rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
    · exact mul_nonneg (abs_nonneg c) (sSup_holder_nonneg _ _ _ _ _)
    · have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
      rw [spatialPartial_const_smul α c ((hw.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
        spatialPartial_const_smul α c ((hw.1.1 t ht).of_le (by exact_mod_cast hdeg)).contDiffAt,
        ← smul_sub, norm_smul, Real.norm_eq_abs, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_holder_set hw hσ) (Or.inr ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩))
        (abs_nonneg c)

theorem spatialHolderNorm_sub_le {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u v : Euc n → ℝ → F}
    (hu : HasFiniteSpatialHolder n T s σ u) (hv : HasFiniteSpatialHolder n T s σ v) :
    spatialHolderNorm n T s σ (fun x t ↦ u x t - v x t) ≤
      spatialHolderNorm n T s σ u + spatialHolderNorm n T s σ v := by
  have heq : (fun x t ↦ u x t - v x t) = fun x t ↦ u x t + (-1 : ℝ) • v x t := by
    ext x t; simp [sub_eq_add_neg]
  rw [heq]
  exact (spatialHolderNorm_add_le hu (hv.const_smul (-1))).trans
    (add_le_add le_rfl (by simpa using spatialHolderNorm_smul_le_const (-1) hv))

theorem spatialHolderNorm_clm_le {n : ℕ} {T σ : ℝ} {s : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {w : Euc n → ℝ → F} (hw : HasFiniteSpatialHolder n T s σ w) :
    spatialHolderNorm n T s σ (fun x t ↦ L (w x t)) ≤ ‖L‖ * spatialHolderNorm n T s σ w := by
  by_cases hσ : σ = 0
  · subst hσ; simpa using spatialNorm_clm_le L hw.1
  · rw [spatialHolderNorm_pos_exp hσ, spatialHolderNorm_pos_exp hσ, mul_add]
    refine add_le_add (spatialNorm_clm_le L hw.1) (csSup_le (insert_nonempty 0 _) ?_)
    rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
    · exact mul_nonneg (norm_nonneg L) (sSup_holder_nonneg _ _ _ _ _)
    · have hdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
      rw [spatialPartial_clm L α ((hw.1.1 t ht).of_le (by exact_mod_cast hdeg)) x,
        spatialPartial_clm L α ((hw.1.1 t ht).of_le (by exact_mod_cast hdeg)) y, ← map_sub]
      have hpos : 0 < ‖x - y‖ ^ σ := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hxy) _
      calc ‖L (spatialPartial α w x t - spatialPartial α w y t)‖ / ‖x - y‖ ^ σ
          ≤ (‖L‖ * ‖spatialPartial α w x t - spatialPartial α w y t‖) / ‖x - y‖ ^ σ :=
            div_le_div_of_nonneg_right (L.le_opNorm _) hpos.le
        _ = ‖L‖ * (‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (le_csSup (bddAbove_holder_set hw hσ) (Or.inr ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩))
            (norm_nonneg L)

theorem HasFiniteSpatialHolder.of_bounded_succ {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T (s + 1) w) (_hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    HasFiniteSpatialHolder n T s σ w := by
  refine ⟨hw.mono (Nat.le_succ s), fun _ ↦ ?_⟩
  refine ⟨(n : ℝ) * spatialNorm n T (s + 1) w, fun α hα x y t ht hxy hle ↦ ?_⟩
  have hmvt := hw.norm_partial_sub_le_mul_norm hα x y ht le_rfl
  have hrpow : ‖x - y‖ ≤ ‖x - y‖ ^ σ := by
    calc ‖x - y‖ = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ‖x - y‖ ^ σ := Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr hxy) hle hσ1
  exact hmvt.trans (mul_le_mul_of_nonneg_left hrpow
    (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _)))

theorem spatialHolderNorm_le_of_bounded_succ {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasBoundedSpatialDerivs n T (s + 1) w) (_hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    spatialHolderNorm n T s σ w ≤ (1 + (n : ℝ)) * spatialNorm n T (s + 1) w := by
  by_cases hσ : σ = 0
  · subst hσ; rw [spatialHolderNorm_zero_exp]
    have h1 := spatialNorm_mono hw (Nat.le_succ s)
    have hn : 0 ≤ (n : ℝ) * spatialNorm n T (s + 1) w :=
      mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _)
    linarith
  · calc spatialHolderNorm n T s σ w
        ≤ spatialNorm n T (s + 1) w + (n : ℝ) * spatialNorm n T (s + 1) w :=
          spatialHolderNorm_le hσ (spatialNorm_nonneg _ _ _ _)
            (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _))
            (fun α hα x t ht ↦ norm_spatialPartial_le hw
              (MultiIndex.mem_degreeLeFinset_iff.mpr
                ((MultiIndex.mem_degreeLeFinset_iff.mp hα).trans (Nat.le_succ s))) x ht)
            fun α hα x y t ht hxy hle ↦ by
              have hmvt := hw.norm_partial_sub_le_mul_norm hα x y ht le_rfl
              have hrpow : ‖x - y‖ ≤ ‖x - y‖ ^ σ := by
                calc ‖x - y‖ = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
                  _ ≤ ‖x - y‖ ^ σ :=
                      Real.rpow_le_rpow_of_exponent_ge (norm_sub_pos_iff.mpr hxy) hle hσ1
              exact hmvt.trans (mul_le_mul_of_nonneg_left hrpow
                (mul_nonneg (Nat.cast_nonneg n) (spatialNorm_nonneg _ _ _ _)))
      _ = (1 + (n : ℝ)) * spatialNorm n T (s + 1) w := by ring

theorem HasFiniteSpatialHolder.partial {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T (s + 1) σ w) (β : MultiIndex n) (hβ : β.degree ≤ 1) :
    HasFiniteSpatialHolder n T s σ (spatialPartial β w) := by
  refine ⟨hw.1.partial β hβ, fun hσ ↦ ?_⟩
  rcases hw.2 hσ with ⟨H, hH⟩
  refine ⟨H, fun α hα x y t ht hxy hle ↦ ?_⟩
  have hαdeg : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
  have hcd : ContDiff ℝ ((α.degree + β.degree : ℕ)) (fun z ↦ w z t) :=
    (hw.1.1 t ht).of_le (by exact_mod_cast (by omega : α.degree + β.degree ≤ s + 1))
  change ‖α.partialDerivAlpha (fun z ↦ β.partialDerivAlpha (fun u ↦ w u t) z) x -
      α.partialDerivAlpha (fun z ↦ β.partialDerivAlpha (fun u ↦ w u t) z) y‖ ≤ _
  rw [partialDerivAlpha_compose_le1 hβ hcd x, partialDerivAlpha_compose_le1 hβ hcd y]
  exact hH (α + β) (MultiIndex.mem_degreeLeFinset_iff.mpr
    (by rw [MultiIndex.degree_add]; omega)) x y t ht hxy hle

theorem HasFiniteSpatialHolder.sum {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (S : Finset ι)
    {f : ι → Euc n → ℝ → F}
    (hf : ∀ i ∈ S, HasFiniteSpatialHolder n T s σ (f i)) :
    HasFiniteSpatialHolder n T s σ (fun x t ↦ ∑ i ∈ S, f i x t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun _ _ ↦ by simp [contDiff_const], ⟨0, fun α _ x _ _ ↦ by
      change ‖α.partialDerivAlpha 0 x‖ ≤ 0
      rw [MultiIndex.partialDerivAlpha_zero_fun, norm_zero]⟩⟩,
      fun _ ↦ ⟨0, fun α _ x y _ _ _ _ ↦ by
        change ‖α.partialDerivAlpha 0 x - α.partialDerivAlpha 0 y‖ ≤ _
        simp only [MultiIndex.partialDerivAlpha_zero_fun, sub_self, norm_zero]
        exact mul_nonneg le_rfl (Real.rpow_nonneg (norm_nonneg _) _)⟩⟩
  | @insert i S_set hi ih =>
    have hsum : (fun x t ↦ ∑ j ∈ insert i S_set, f j x t) =
        fun x t ↦ f i x t + ∑ j ∈ S_set, f j x t := by
      funext x t; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i S_set)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem HasFiniteSpatialHolder.spatialGradVec {n : ℕ} {T σ : ℝ} {s : ℕ} {w : Euc n → ℝ → ℝ}
    (hw : HasFiniteSpatialHolder n T (s + 1) σ w) :
    HasFiniteSpatialHolder n T s σ (spatialGradVec w) := by
  let L_smul : Fin n → ℝ →L[ℝ] Euc n :=
    fun i ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ) : Euc n)
  have heq : Papers.arxiv_2611_15678.spatialGradVec w =
      fun x t ↦ ∑ i : Fin n, L_smul i (spatialPartial (Pi.single i 1) w x t) := by
    funext x t
    rw [spatialGradVec_eq_sum_single]
    simp only [L_smul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      spatialPartial_single_one]
  rw [heq]
  exact HasFiniteSpatialHolder.sum Finset.univ fun i _ ↦
    (hw.partial (Pi.single i 1) (by rw [MultiIndex.degree_single])).of_clm (L_smul i)

theorem spatialHolderNorm_le_of_partials {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hw : HasFiniteSpatialHolder n T (s + 1) σ w) :
    spatialHolderNorm n T (s + 1) σ w ≤
      spatialHolderNorm n T 0 σ w +
        ∑ i : Fin n, spatialHolderNorm n T s σ (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i
          (fun y ↦ w y t) x) := by
  by_cases hσ : σ = 0
  · subst hσ; simpa using spatialNorm_le_of_partials hw.1
  · have heq_i : ∀ i : Fin n, (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x) =
        spatialPartial (Pi.single i 1) w := fun i ↦ by
      funext x t; exact (spatialPartial_single_one i w x t).symm
    have hpi : ∀ i : Fin n, HasFiniteSpatialHolder n T s σ
        (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x) := fun i ↦ by
      rw [heq_i i]; exact hw.partial (Pi.single i 1) (by rw [MultiIndex.degree_single])
    have hnorm := spatialNorm_le_of_partials hw.1
    have h0 : HasFiniteSpatialHolder n T 0 σ w := hw.mono (Nat.zero_le _)
    have hsemi : sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n (s + 1),
        ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
          r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) ≤
        sSup (insert (0 : ℝ) {r : ℝ | ∃ α ∈ MultiIndex.degreeLeFinset n 0,
          ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
            r = ‖spatialPartial α w x t - spatialPartial α w y t‖ / ‖x - y‖ ^ σ}) +
        ∑ i : Fin n, sSup (insert (0 : ℝ) {r : ℝ | ∃ γ ∈ MultiIndex.degreeLeFinset n s,
          ∃ x y : Euc n, ∃ t ∈ Set.Icc (0 : ℝ) T, x ≠ y ∧ ‖x - y‖ ≤ 1 ∧
            r = ‖spatialPartial γ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv i
                (fun z ↦ w z τ) y') x t -
              spatialPartial γ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv i
                (fun z ↦ w z τ) y') y t‖ / ‖x - y‖ ^ σ}) := by
      refine csSup_le (insert_nonempty 0 _) ?_
      rintro r (rfl | ⟨α, hα, x, y, t, ht, hxy, hle, rfl⟩)
      · exact add_nonneg (sSup_holder_nonneg _ _ _ _ _)
          (Finset.sum_nonneg fun i _ ↦ sSup_holder_nonneg _ _ _ _ _)
      · have hαdeg : α.degree ≤ s + 1 := MultiIndex.mem_degreeLeFinset_iff.mp hα
        by_cases hα0 : α.degree = 0
        · exact (le_csSup (bddAbove_holder_set h0 hσ) (Or.inr
              ⟨α, MultiIndex.mem_degreeLeFinset_iff.mpr hα0.le, x, y, t, ht, hxy, hle, rfl⟩)).trans
            (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sSup_holder_nonneg _ _ _ _ _))
        · obtain ⟨i, hi⟩ := le_of_exists_pos (Nat.pos_of_ne_zero hα0)
          let γ := α - Pi.single i 1
          have hαeq : γ + Pi.single i 1 = α := sub_single_add_single hi
          have hγdeg : γ.degree ≤ s := by
            have hadd := MultiIndex.degree_add γ (Pi.single i 1)
            rw [hαeq, MultiIndex.degree_single] at hadd; omega
          have hcd_x : ContDiffAt ℝ (γ.degree + 1 : ℕ) (fun z ↦ w z t) x :=
            ((hw.1.1 t ht).of_le (by exact_mod_cast (by omega : γ.degree + 1 ≤ s + 1))).contDiffAt
          have hcd_y : ContDiffAt ℝ (γ.degree + 1 : ℕ) (fun z ↦ w z t) y :=
            ((hw.1.1 t ht).of_le (by exact_mod_cast (by omega : γ.degree + 1 ≤ s + 1))).contDiffAt
          simp_rw [spatialPartial_def, ← hαeq]
          rw [MultiIndex.partialDerivAlpha_add_single_inner γ i hcd_x,
            MultiIndex.partialDerivAlpha_add_single_inner γ i hcd_y]
          have hle_i :
              ‖γ.partialDerivAlpha (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t)) x -
              γ.partialDerivAlpha (PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z t)) y‖ /
              ‖x - y‖ ^ σ ≤
              sSup (insert (0 : ℝ) {r : ℝ | ∃ δ ∈ MultiIndex.degreeLeFinset n s,
                ∃ x' y' : Euc n, ∃ t' ∈ Set.Icc (0 : ℝ) T, x' ≠ y' ∧ ‖x' - y'‖ ≤ 1 ∧
                  r = ‖spatialPartial δ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv i
                      (fun z ↦ w z τ) y') x' t' -
                    spatialPartial δ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv i
                      (fun z ↦ w z τ) y') y' t'‖ / ‖x' - y'‖ ^ σ}) := by
            simpa only [spatialPartial_def] using le_csSup (bddAbove_holder_set (hpi i) hσ)
              (Or.inr ⟨γ, MultiIndex.mem_degreeLeFinset_iff.mpr hγdeg, x, y, t, ht, hxy, hle, rfl⟩)
          have hsum_le : sSup (insert (0 : ℝ) {r : ℝ | ∃ δ ∈ MultiIndex.degreeLeFinset n s,
              ∃ x' y' : Euc n, ∃ t' ∈ Set.Icc (0 : ℝ) T, x' ≠ y' ∧ ‖x' - y'‖ ≤ 1 ∧
                r = ‖spatialPartial δ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv i
                    (fun z ↦ w z τ) y') x' t' -
                  spatialPartial δ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv i
                    (fun z ↦ w z τ) y') y' t'‖ / ‖x' - y'‖ ^ σ}) ≤
              ∑ j : Fin n, sSup (insert (0 : ℝ) {r : ℝ | ∃ δ ∈ MultiIndex.degreeLeFinset n s,
                ∃ x' y' : Euc n, ∃ t' ∈ Set.Icc (0 : ℝ) T, x' ≠ y' ∧ ‖x' - y'‖ ≤ 1 ∧
                  r = ‖spatialPartial δ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv j
                      (fun z ↦ w z τ) y') x' t' -
                    spatialPartial δ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv j
                      (fun z ↦ w z τ) y') y' t'‖ / ‖x' - y'‖ ^ σ}) :=
            Finset.single_le_sum
              (f := fun j : Fin n ↦ sSup (insert (0 : ℝ)
                {r : ℝ | ∃ δ ∈ MultiIndex.degreeLeFinset n s,
                  ∃ x' y' : Euc n, ∃ t' ∈ Set.Icc (0 : ℝ) T, x' ≠ y' ∧ ‖x' - y'‖ ≤ 1 ∧
                    r = ‖spatialPartial δ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv j
                        (fun z ↦ w z τ) y') x' t' -
                      spatialPartial δ (fun y' τ ↦ PaperLib.Analysis.PDE.partialDeriv j
                        (fun z ↦ w z τ) y') y' t'‖ / ‖x' - y'‖ ^ σ}))
              (fun j _ ↦ sSup_holder_nonneg _ _ _ _ _) (mem_univ i)
          exact (hle_i.trans hsum_le).trans (le_add_of_nonneg_left (sSup_holder_nonneg _ _ _ _ _))
    rw [spatialHolderNorm_pos_exp hσ, spatialHolderNorm_pos_exp hσ]
    simp_rw [spatialHolderNorm_pos_exp hσ]
    rw [Finset.sum_add_distrib]
    linarith

end Norms

end Papers.arxiv_2611_15678
