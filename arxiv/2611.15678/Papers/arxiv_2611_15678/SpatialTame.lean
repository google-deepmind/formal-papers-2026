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

public import Papers.arxiv_2611_15678.BilinearLeibniz
public import Papers.arxiv_2611_15678.SpatialInterpolation

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spatial Tame Product and Commutator Estimates for Section 6

This module proves congruence and coordinate-partial characterizations of spatial Hölder
regularity, spatial Hölder tame product bounds for bilinear maps (`mul`, `lsmul`, `innerSL`),
and Moser-type commutator estimates for `⟨b, D w⟩`.
-/

namespace Papers.arxiv_2611_15678

public section

/-! ### Congruence, zero, finite sums, and coordinate partials -/

lemma HasBoundedSpatialDerivs.congr {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w₁ w₂ : Euc n → ℝ → F}
    (hw₁ : HasBoundedSpatialDerivs n T s w₁)
    (hxy : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, w₁ x t = w₂ x t) :
    HasBoundedSpatialDerivs n T s w₂ := by
  have hfun : ∀ t ∈ Set.Icc 0 T, (fun y ↦ w₁ y t) = (fun y ↦ w₂ y t) := fun t ht ↦
    funext fun y ↦ hxy y t ht
  rw [hasBoundedSpatialDerivs_iff] at hw₁ ⊢
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simpa only [← hfun t ht] using hw₁.1 t ht
  · rcases hw₁.2 with ⟨M, hM⟩
    refine ⟨M, fun α hα x t ht ↦ ?_⟩
    simpa only [spatialPartial_def, ← hfun t ht] using hM α hα x t ht

lemma spatialNorm_congr {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w₁ w₂ : Euc n → ℝ → F}
    (hxy : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, w₁ x t = w₂ x t) :
    spatialNorm n T s w₁ = spatialNorm n T s w₂ := by
  have hfun : ∀ t ∈ Set.Icc 0 T, (fun y ↦ w₁ y t) = (fun y ↦ w₂ y t) := fun t ht ↦
    funext fun y ↦ hxy y t ht
  rw [spatialNorm_def, spatialNorm_def]
  refine congrArg sSup ?_
  ext r
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine or_congr_right ?_
  constructor <;> rintro ⟨α, hα, x, t, ht, rfl⟩ <;> refine ⟨α, hα, x, t, ht, ?_⟩ <;>
    simp only [spatialPartial_def, hfun t ht]

lemma HasFiniteSpatialHolder.congr {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w₁ w₂ : Euc n → ℝ → F}
    (hw₁ : HasFiniteSpatialHolder n T s σ w₁)
    (hxy : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, w₁ x t = w₂ x t) :
    HasFiniteSpatialHolder n T s σ w₂ := by
  have hfun : ∀ t ∈ Set.Icc 0 T, (fun y ↦ w₁ y t) = (fun y ↦ w₂ y t) := fun t ht ↦
    funext fun y ↦ hxy y t ht
  rw [hasFiniteSpatialHolder_iff] at hw₁ ⊢
  refine ⟨hw₁.1.congr hxy, fun hσ ↦ ?_⟩
  rcases hw₁.2 hσ with ⟨H, hH⟩
  refine ⟨H, fun α hα x y t ht hne hle ↦ ?_⟩
  simpa only [spatialPartial_def, ← hfun t ht] using hH α hα x y t ht hne hle

lemma spatialHolderNorm_congr {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w₁ w₂ : Euc n → ℝ → F}
    (hxy : ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T, w₁ x t = w₂ x t) :
    spatialHolderNorm n T s σ w₁ = spatialHolderNorm n T s σ w₂ := by
  have hfun : ∀ t ∈ Set.Icc 0 T, (fun y ↦ w₁ y t) = (fun y ↦ w₂ y t) := fun t ht ↦
    funext fun y ↦ hxy y t ht
  rw [spatialHolderNorm_def, spatialHolderNorm_def, spatialNorm_congr hxy]
  split_ifs with hσ
  · rfl
  · refine congrArg (spatialNorm n T s w₂ + sSup ·) ?_
    ext r
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    refine or_congr_right ?_
    constructor <;> rintro ⟨α, hα, x, y, t, ht, hne, hle, rfl⟩ <;>
      refine ⟨α, hα, x, y, t, ht, hne, hle, ?_⟩ <;>
      simp only [spatialPartial_def, hfun t ht]

private lemma spatialPartial_zero_fun {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (α : MultiIndex n) (x : Euc n) (t : ℝ) :
    spatialPartial α (fun _ _ ↦ (0 : F)) x t = 0 := by
  have h := spatialPartial_clm (0 : F →L[ℝ] F) α (w := fun _ _ ↦ (0 : F))
    (t := t) contDiff_const x
  simpa using h

lemma HasBoundedSpatialDerivs.zero_fun (n : ℕ) (T : ℝ) (s : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HasBoundedSpatialDerivs n T s (fun _ _ ↦ (0 : F)) := by
  rw [hasBoundedSpatialDerivs_iff]
  refine ⟨fun _ _ ↦ contDiff_const, 0, fun α _ x t _ ↦ ?_⟩
  simp [spatialPartial_zero_fun]

lemma HasFiniteSpatialHolder.zero_fun (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HasFiniteSpatialHolder n T s σ (fun _ _ ↦ (0 : F)) := by
  rw [hasFiniteSpatialHolder_iff]
  refine ⟨HasBoundedSpatialDerivs.zero_fun n T s, fun _ ↦ ⟨0, fun α _ x y t _ _ _ ↦ ?_⟩⟩
  simp [spatialPartial_zero_fun]

lemma spatialHolderNorm_zero_fun (n : ℕ) (T : ℝ) (s : ℕ) (σ : ℝ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    spatialHolderNorm n T s σ (fun _ _ ↦ (0 : F)) = 0 := by
  refine le_antisymm ?_ (spatialHolderNorm_nonneg n T s σ _)
  by_cases hσ : σ = 0
  · subst hσ
    rw [spatialHolderNorm_zero_exp]
    exact spatialNorm_le le_rfl fun α _ x t _ ↦ by simp [spatialPartial_zero_fun]
  · simpa using spatialHolderNorm_le hσ (M := (0 : ℝ)) (H := (0 : ℝ)) le_rfl le_rfl
      (fun α _ x t _ ↦ by simp [spatialPartial_zero_fun])
      (fun α _ x y t _ _ _ ↦ by simp [spatialPartial_zero_fun])

lemma spatialHolderNorm_sum_le {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (S : Finset ι)
    {f : ι → Euc n → ℝ → F} (hf : ∀ i ∈ S, HasFiniteSpatialHolder n T s σ (f i)) :
    spatialHolderNorm n T s σ (fun x t ↦ ∑ i ∈ S, f i x t) ≤
      ∑ i ∈ S, spatialHolderNorm n T s σ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [spatialHolderNorm_zero_fun]
  | @insert a S ha ih =>
    have hfa : HasFiniteSpatialHolder n T s σ (f a) := hf a (Finset.mem_insert_self a S)
    have hfS : ∀ i ∈ S, HasFiniteSpatialHolder n T s σ (f i) := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hsumS : HasFiniteSpatialHolder n T s σ (fun x t ↦ ∑ i ∈ S, f i x t) :=
      HasFiniteSpatialHolder.sum S hfS
    have hcongr :
        spatialHolderNorm n T s σ (fun x t ↦ ∑ i ∈ insert a S, f i x t) =
          spatialHolderNorm n T s σ (fun x t ↦ f a x t + ∑ i ∈ S, f i x t) :=
      spatialHolderNorm_congr fun x t _ ↦ Finset.sum_insert ha
    rw [hcongr, Finset.sum_insert ha]
    exact (spatialHolderNorm_add_le hfa hsumS).trans (add_le_add le_rfl (ih hfS))

private lemma spatialPartial_decompose_succ {n : ℕ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    {α : MultiIndex n} (hα : α.degree ≤ s + 1) (hdeg1 : 1 ≤ α.degree)
    {t : ℝ} (ht_cd : ContDiff ℝ ((s + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ w y t)) :
    ∃ (i : Fin n) (α' : MultiIndex n), α' ∈ MultiIndex.degreeLeFinset n s ∧
      ∀ x : Euc n, spatialPartial α w x t =
        spatialPartial α'
          (fun y τ ↦ PaperLib.Analysis.PDE.partialDeriv i (fun z ↦ w z τ) y) x t := by
  rcases le_of_exists_pos hdeg1 with ⟨i, hi⟩
  let α' : MultiIndex n := α - Pi.single i 1
  have hα'_add : α' + Pi.single i 1 = α := sub_single_add_single hi
  have hle : Pi.single i 1 ≤ α := fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hi
    · simp [Pi.single_eq_of_ne hj]
  have hα'_deg : α'.degree ≤ s := by
    have hsing : MultiIndex.degree (Pi.single i 1) = 1 := by
      change ∑ j : Fin n, (Pi.single i 1 : Fin n → ℕ) j = 1
      simp
    have hsub : α'.degree = α.degree - MultiIndex.degree (Pi.single i 1) :=
      degree_sub_of_le hle
    omega
  refine ⟨i, α', MultiIndex.mem_degreeLeFinset_iff.mpr hα'_deg, fun x ↦ ?_⟩
  have hcdAt : ContDiffAt ℝ ((α'.degree + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ w y t) x :=
    (ht_cd.of_le (Nat.cast_le.mpr (by omega))).contDiffAt
  rw [spatialPartial_def, spatialPartial_def, ← hα'_add]
  exact MultiIndex.partialDerivAlpha_add_single_inner α' i hcdAt

private lemma multiIndex_eq_zero_of_degree_zero {n : ℕ} {α : MultiIndex n} (h : α.degree = 0) :
    α = 0 := by
  ext i
  exact Nat.eq_zero_of_le_zero <|
    (Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq h

lemma hasBoundedSpatialDerivs_succ_of_partials {n : ℕ} {T : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ ((s + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ w y t))
    (hw0 : HasBoundedSpatialDerivs n T 0 w)
    (hp : ∀ i : Fin n, HasBoundedSpatialDerivs n T s
      (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x)) :
    HasBoundedSpatialDerivs n T (s + 1) w := by
  let M : ℝ := spatialNorm n T 0 w +
    ∑ i : Fin n, spatialNorm n T s
      (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x)
  rw [hasBoundedSpatialDerivs_iff]
  refine ⟨hcd, M, fun α hα x t ht ↦ ?_⟩
  rw [MultiIndex.mem_degreeLeFinset_iff] at hα
  by_cases hdeg : α.degree = 0
  · have hα0 : α = 0 := multiIndex_eq_zero_of_degree_zero hdeg
    subst hα0
    exact (norm_spatialPartial_le hw0 (MultiIndex.zero_mem_degreeLeFinset n 0) x ht).trans
      (le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ ↦ spatialNorm_nonneg n T s _)
  · rcases spatialPartial_decompose_succ hα (Nat.pos_of_ne_zero hdeg) (hcd t ht) with
      ⟨i, α', hα', hrew⟩
    rw [hrew x]
    refine (norm_spatialPartial_le (hp i) hα' x ht).trans ?_
    exact le_add_of_nonneg_of_le (spatialNorm_nonneg n T 0 w)
      (Finset.single_le_sum
        (f := fun j : Fin n ↦
          spatialNorm n T s (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ w y t) x))
        (fun j _ ↦ spatialNorm_nonneg n T s _) (Finset.mem_univ i))

lemma hasFiniteSpatialHolder_succ_of_partials {n : ℕ} {T σ : ℝ} {s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : Euc n → ℝ → F}
    (hcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ ((s + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ w y t))
    (hw0 : HasFiniteSpatialHolder n T 0 σ w)
    (hp : ∀ i : Fin n, HasFiniteSpatialHolder n T s σ
      (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ w y t) x)) :
    HasFiniteSpatialHolder n T (s + 1) σ w := by
  have hbnd : HasBoundedSpatialDerivs n T (s + 1) w :=
    hasBoundedSpatialDerivs_succ_of_partials hcd ((hasFiniteSpatialHolder_iff _).mp hw0).1
      fun i ↦ ((hasFiniteSpatialHolder_iff _).mp (hp i)).1
  rw [hasFiniteSpatialHolder_iff]
  refine ⟨hbnd, fun hσ ↦ ?_⟩
  let H0 : ℝ := max 0 (Classical.choose (((hasFiniteSpatialHolder_iff _).mp hw0).2 hσ))
  let Hp : Fin n → ℝ := fun i ↦
    max 0 (Classical.choose (((hasFiniteSpatialHolder_iff _).mp (hp i)).2 hσ))
  refine ⟨H0 + ∑ i : Fin n, Hp i, fun α hα x y t ht hne hle ↦ ?_⟩
  rw [MultiIndex.mem_degreeLeFinset_iff] at hα
  by_cases hdeg : α.degree = 0
  · have hα0 : α = 0 := multiIndex_eq_zero_of_degree_zero hdeg
    subst hα0
    have hH0 := Classical.choose_spec (((hasFiniteSpatialHolder_iff _).mp hw0).2 hσ)
      0 (MultiIndex.zero_mem_degreeLeFinset n 0) x y t ht hne hle
    have hcoeff : Classical.choose (((hasFiniteSpatialHolder_iff _).mp hw0).2 hσ) ≤
        H0 + ∑ i : Fin n, Hp i :=
      (le_max_right _ _).trans
        (le_add_of_nonneg_right <| Finset.sum_nonneg fun i _ ↦ le_max_left _ _)
    exact hH0.trans <| mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (norm_nonneg _) _)
  · rcases spatialPartial_decompose_succ hα (Nat.pos_of_ne_zero hdeg) (hcd t ht) with
      ⟨i, α', hα', hrew⟩
    rw [hrew x, hrew y]
    have hHp := Classical.choose_spec (((hasFiniteSpatialHolder_iff _).mp (hp i)).2 hσ)
      α' hα' x y t ht hne hle
    have hcoeff : Classical.choose (((hasFiniteSpatialHolder_iff _).mp (hp i)).2 hσ) ≤
        H0 + ∑ j : Fin n, Hp j :=
      (le_max_right _ _).trans <|
        le_add_of_nonneg_of_le (le_max_left _ _)
          (Finset.single_le_sum (f := Hp) (fun j _ ↦ le_max_left _ _) (Finset.mem_univ i))
    exact hHp.trans <| mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (norm_nonneg _) _)

private lemma opNorm_piLpProj_le_one (m : ℕ) (j : Fin m) :
    ‖PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  simpa only [one_mul, PiLp.proj_apply] using PiLp.norm_apply_le v j

private lemma degree_add_single_one {n : ℕ} (α : MultiIndex n) (i : Fin n) :
    (α + Pi.single i 1).degree = α.degree + 1 := by
  change (∑ l : Fin n, (α l + (Pi.single i 1 : Fin n → ℕ) l)) = (∑ l : Fin n, α l) + 1
  simp [Finset.sum_add_distrib]

private lemma partial_coord_eq_spatialPartial {n m : ℕ} (u : Euc n → ℝ → Euc m)
    (i : Fin n) (j : Fin m) :
    (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) =
      spatialPartial (Pi.single i 1)
        (fun x t ↦ (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) j) (u x t)) := by
  ext x t
  simp only [spatialPartial_single_one, PiLp.proj_apply]

lemma HasFiniteSpatialHolder.partial_coord {n m k : ℕ} {T σ : ℝ}
    {u : Euc n → ℝ → Euc m} (hu : HasFiniteSpatialHolder n T (k + 1) σ u)
    (i : Fin n) (j : Fin m) :
    HasFiniteSpatialHolder n T k σ
      (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) := by
  rw [partial_coord_eq_spatialPartial u i j]
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) j
  have huj : HasFiniteSpatialHolder n T (k + 1) σ (fun x t ↦ L (u x t)) := hu.of_clm L
  have hsing : MultiIndex.degree (Pi.single i 1) = 1 := by
    change ∑ l : Fin n, (Pi.single i 1 : Fin n → ℕ) l = 1
    simp
  have hcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ L (u y t)) :=
    ((hasBoundedSpatialDerivs_iff _).mp ((hasFiniteSpatialHolder_iff _).mp huj).1).1
  rw [hasFiniteSpatialHolder_iff]
  refine ⟨?_, fun hσ ↦ ?_⟩
  · rw [hasBoundedSpatialDerivs_iff]
    refine ⟨fun t ht ↦ ?_, spatialNorm n T (k + 1) (fun x t ↦ L (u x t)),
      fun α hα x t ht ↦ ?_⟩
    · have hcd1 : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ L (u y t)) := hcd t ht
      have hcdα := MultiIndex.ContDiff.partialDerivAlpha (m := (k : ℕ)) hcd1 (Pi.single i 1)
        (by rw [hsing]; norm_cast)
      have hfun : (fun x ↦ spatialPartial (Pi.single i 1) (fun x t ↦ L (u x t)) x t) =
          MultiIndex.partialDerivAlpha (Pi.single i 1) (fun y ↦ L (u y t)) := by
        ext x; rw [spatialPartial_def]
      rw [hfun]
      exact hcdα
    · rw [MultiIndex.mem_degreeLeFinset_iff] at hα
      have hdeg_add : (α + Pi.single i 1).degree ≤ k + 1 := by
        rw [degree_add_single_one]
        omega
      have hcdAt : ContDiffAt ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ L (u y t)) x :=
        ((hcd t ht).of_le (Nat.cast_le.mpr (by omega))).contDiffAt
      have hrew : spatialPartial α (spatialPartial (Pi.single i 1) (fun x t ↦ L (u x t))) x t =
          spatialPartial (α + Pi.single i 1) (fun x t ↦ L (u x t)) x t := by
        rw [spatialPartial_def, spatialPartial_def]
        have hsingle : (fun y ↦ spatialPartial (Pi.single i 1) (fun z τ ↦ L (u z τ)) y t) =
            PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ L (u y t)) := by
          ext y; exact spatialPartial_single_one i _ y t
        rw [hsingle]
        exact (MultiIndex.partialDerivAlpha_add_single_inner α i hcdAt).symm
      rw [hrew]
      exact norm_spatialPartial_le ((hasFiniteSpatialHolder_iff _).mp huj).1
        (MultiIndex.mem_degreeLeFinset_iff.mpr hdeg_add) x ht
  · rcases ((hasFiniteSpatialHolder_iff _).mp huj).2 hσ with ⟨H, hH⟩
    refine ⟨H, fun α hα x y t ht hne hle ↦ ?_⟩
    rw [MultiIndex.mem_degreeLeFinset_iff] at hα
    have hdeg_add : (α + Pi.single i 1).degree ≤ k + 1 := by
      rw [degree_add_single_one]
      omega
    have hcdAt : ∀ z, ContDiffAt ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞) (fun q ↦ L (u q t)) z :=
      fun z ↦ ((hcd t ht).of_le (Nat.cast_le.mpr (by omega))).contDiffAt
    have hrew : ∀ z, spatialPartial α (spatialPartial (Pi.single i 1) (fun q τ ↦ L (u q τ))) z t =
        spatialPartial (α + Pi.single i 1) (fun q τ ↦ L (u q τ)) z t := fun z ↦ by
      rw [spatialPartial_def, spatialPartial_def]
      have hsingle : (fun q ↦ spatialPartial (Pi.single i 1) (fun r τ ↦ L (u r τ)) q t) =
          PaperLib.Analysis.PDE.partialDeriv i (fun q ↦ L (u q t)) := by
        ext q; exact spatialPartial_single_one i _ q t
      rw [hsingle]
      exact (MultiIndex.partialDerivAlpha_add_single_inner α i (hcdAt z)).symm
    rw [hrew x, hrew y]
    exact hH (α + Pi.single i 1) (MultiIndex.mem_degreeLeFinset_iff.mpr hdeg_add) x y t ht hne hle

lemma spatialHolderNorm_partial_coord_le {n m k : ℕ} {T σ : ℝ} (hσ0 : 0 ≤ σ)
    {u : Euc n → ℝ → Euc m} (hu : HasFiniteSpatialHolder n T (k + 1) σ u)
    (i : Fin n) (j : Fin m) :
    spatialHolderNorm n T k σ
        (fun x t ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y t).ofLp j) x) ≤
      2 * spatialHolderNorm n T (k + 1) σ u := by
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin m ↦ ℝ) j
  let uj : Euc n → ℝ → ℝ := fun x t ↦ L (u x t)
  have huj : HasFiniteSpatialHolder n T (k + 1) σ uj := hu.of_clm L
  have huj_le : spatialHolderNorm n T (k + 1) σ uj ≤ spatialHolderNorm n T (k + 1) σ u := by
    calc
      spatialHolderNorm n T (k + 1) σ uj ≤ ‖L‖ * spatialHolderNorm n T (k + 1) σ u :=
        spatialHolderNorm_clm_le L hu
      _ ≤ 1 * spatialHolderNorm n T (k + 1) σ u :=
        mul_le_mul_of_nonneg_right (opNorm_piLpProj_le_one m j) (spatialHolderNorm_nonneg _ _ _ _ _)
      _ = spatialHolderNorm n T (k + 1) σ u := one_mul _
  have hcd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ uj y t) :=
    ((hasBoundedSpatialDerivs_iff _).mp ((hasFiniteSpatialHolder_iff _).mp huj).1).1
  have hrew : ∀ (α : MultiIndex n) (hα : α ∈ MultiIndex.degreeLeFinset n k)
      (z : Euc n) (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      spatialPartial α
        (fun x τ ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y τ).ofLp j) x) z t =
        spatialPartial (α + Pi.single i 1) uj z t := fun α hα z t ht ↦ by
    rw [MultiIndex.mem_degreeLeFinset_iff] at hα
    have hcdAt : ContDiffAt ℝ ((α.degree + 1 : ℕ) : WithTop ℕ∞) (fun y ↦ uj y t) z :=
      ((hcd t ht).of_le (Nat.cast_le.mpr (by omega))).contDiffAt
    rw [spatialPartial_def, spatialPartial_def]
    exact (MultiIndex.partialDerivAlpha_add_single_inner α i hcdAt).symm
  have hdeg_add : ∀ {α : MultiIndex n}, α ∈ MultiIndex.degreeLeFinset n k →
      α + Pi.single i 1 ∈ MultiIndex.degreeLeFinset n (k + 1) := fun {α} hα ↦ by
    rw [MultiIndex.mem_degreeLeFinset_iff] at hα ⊢
    rw [degree_add_single_one]
    omega
  have hM : ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialPartial α
        (fun x τ ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y τ).ofLp j) x) x t‖ ≤
        spatialHolderNorm n T (k + 1) σ u := fun α hα x t ht ↦ by
    rw [hrew α hα x t ht]
    exact (norm_spatialPartial_le ((hasFiniteSpatialHolder_iff _).mp huj).1
      (hdeg_add hα) x ht).trans
      ((spatialNorm_le_spatialHolderNorm n T (k + 1) σ uj).trans huj_le)
  by_cases hσ : σ = 0
  · subst hσ
    rw [spatialHolderNorm_zero_exp]
    have hnorm := spatialNorm_le (spatialHolderNorm_nonneg n T (k + 1) 0 u) hM
    exact hnorm.trans (le_mul_of_one_le_left (spatialHolderNorm_nonneg _ _ _ _ _) (by norm_num))
  · have hσpos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ)
    have hH : ∀ α ∈ MultiIndex.degreeLeFinset n k, ∀ x y : Euc n, ∀ t ∈ Set.Icc 0 T,
        x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α
          (fun x τ ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y τ).ofLp j) x) x t -
          spatialPartial α
            (fun x τ ↦ PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (u y τ).ofLp j) x) y t‖ ≤
          spatialHolderNorm n T (k + 1) σ u * ‖x - y‖ ^ σ := fun α hα x y t ht _ hle ↦ by
      rw [hrew α hα x t ht, hrew α hα y t ht]
      exact (norm_partial_sub_le_of_pos huj hσpos (hdeg_add hα) ht hle).trans
        (mul_le_mul_of_nonneg_right huj_le (Real.rpow_nonneg (norm_nonneg _) _))
    have hle := spatialHolderNorm_le hσ (M := spatialHolderNorm n T (k + 1) σ u)
      (H := spatialHolderNorm n T (k + 1) σ u)
      (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _) hM hH
    linarith

/-! ### Tame product estimates -/

lemma rpow_mul_rpow_eq_self {a x y : ℝ} (ha : 0 ≤ a) (_hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hxy : x + y = 1) :
    a ^ x * a ^ y = a := by
  by_cases ha0 : a = 0
  · subst ha0
    have hne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      push Not at h
      linarith
    rcases hne with hx0 | hy0
    · rw [Real.zero_rpow hx0, zero_mul]
    · rw [Real.zero_rpow hy0, mul_zero]
  · rw [← Real.rpow_add (lt_of_le_of_ne ha (Ne.symm ha0)), hxy, Real.rpow_one]

lemma rpow_mul_rpow_le_add {a b c d θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    a ^ (1 - θ) * b ^ θ * (c ^ θ * d ^ (1 - θ)) ≤ a * d + b * c := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  calc
    a ^ (1 - θ) * b ^ θ * (c ^ θ * d ^ (1 - θ))
      = (a ^ (1 - θ) * d ^ (1 - θ)) * (b ^ θ * c ^ θ) := by ring
    _ = (a * d) ^ (1 - θ) * (b * c) ^ θ := by
      rw [Real.mul_rpow ha hd, Real.mul_rpow hb hc]
    _ ≤ (1 - θ) * (a * d) + θ * (b * c) :=
      Real.geom_mean_le_arith_mean2_weighted h1θ hθ0 (mul_nonneg ha hd) (mul_nonneg hb hc)
        (sub_add_cancel 1 θ)
    _ ≤ a * d + b * c :=
      add_le_add
        (mul_le_of_le_one_left (mul_nonneg ha hd) (sub_le_self 1 hθ0))
        (mul_le_of_le_one_left (mul_nonneg hb hc) hθ1)

lemma interp_product_pair_le {n k s : ℕ} {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hk : k ≤ s) :
    ∃ C > 0, ∀ (T : ℝ) {E₁ : Type*} {E₂ : Type*}
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      {u₁ : Euc n → ℝ → E₁} {u₂ : Euc n → ℝ → E₂},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      spatialHolderNorm n T k σ u₁ * spatialHolderNorm n T (s - k) σ u₂ ≤
        C * (spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T s σ u₂ +
          spatialHolderNorm n T s σ u₁ * spatialHolderNorm n T 0 σ u₂) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    refine ⟨1, zero_lt_one, fun T E₁ E₂ _ _ _ _ u₁ u₂ _ _ ↦ ?_⟩
    have hnonneg : 0 ≤ spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T 0 σ u₂ :=
      mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _)
    linarith
  · rcases spatialHolderNorm_le_interp_endpoints n k s hσ0 hσ1 hk hs with ⟨C₁, hC₁, hI₁⟩
    rcases spatialHolderNorm_le_interp_endpoints n (s - k) s hσ0 hσ1 (Nat.sub_le s k) hs with
      ⟨C₂, hC₂, hI₂⟩
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun T E₁ E₂ _ _ _ _ u₁ u₂ hu₁ hu₂ ↦ ?_⟩
    have hb₁ := hI₁ T u₁ hu₁
    have hb₂ := hI₂ T u₂ hu₂
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have h1sk : 1 - ((s - k : ℕ) : ℝ) / (s : ℝ) = (k : ℝ) / (s : ℝ) := by
      rw [Nat.cast_sub hk]
      field_simp [hs0]
      ring
    have hsk : ((s - k : ℕ) : ℝ) / (s : ℝ) = 1 - (k : ℝ) / (s : ℝ) := by
      rw [Nat.cast_sub hk]
      field_simp [hs0]
    dsimp only at hb₁ hb₂
    rw [h1sk, hsk] at hb₂
    have hθ0 : 0 ≤ (k : ℝ) / (s : ℝ) := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg s)
    have hθ1 : (k : ℝ) / (s : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg s)
    have hmul :
        spatialHolderNorm n T k σ u₁ * spatialHolderNorm n T (s - k) σ u₂ ≤
          (C₁ * C₂) *
            (spatialHolderNorm n T 0 σ u₁ ^ (1 - (k : ℝ) / s) *
              spatialHolderNorm n T s σ u₁ ^ ((k : ℝ) / s) *
              (spatialHolderNorm n T 0 σ u₂ ^ ((k : ℝ) / s) *
                spatialHolderNorm n T s σ u₂ ^ (1 - (k : ℝ) / s))) := by
      have h0₁ : 0 ≤ spatialHolderNorm n T k σ u₁ := spatialHolderNorm_nonneg _ _ _ _ _
      have h0₂ : 0 ≤ spatialHolderNorm n T (s - k) σ u₂ := spatialHolderNorm_nonneg _ _ _ _ _
      calc
        spatialHolderNorm n T k σ u₁ * spatialHolderNorm n T (s - k) σ u₂
          ≤ (C₁ * spatialHolderNorm n T 0 σ u₁ ^ (1 - (k : ℝ) / s) *
              spatialHolderNorm n T s σ u₁ ^ ((k : ℝ) / s)) *
            (C₂ * spatialHolderNorm n T 0 σ u₂ ^ ((k : ℝ) / s) *
              spatialHolderNorm n T s σ u₂ ^ (1 - (k : ℝ) / s)) := by
          exact mul_le_mul hb₁ hb₂ h0₂ (mul_nonneg
            (mul_nonneg hC₁.le (Real.rpow_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) _))
            (Real.rpow_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) _))
        _ = (C₁ * C₂) * _ := by ring
    exact hmul.trans <| mul_le_mul_of_nonneg_left
      (rpow_mul_rpow_le_add (spatialHolderNorm_nonneg _ _ _ _ _)
        (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _)
        (spatialHolderNorm_nonneg _ _ _ _ _) hθ0 hθ1)
      (mul_pos hC₁ hC₂).le

theorem spatialHolderNorm_bilinear_le (n s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T : ℝ) {E₁ : Type*} {E₂ : Type*} {E₃ : Type*}
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
      (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {u₁ : Euc n → ℝ → E₁} {u₂ : Euc n → ℝ → E₂},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      spatialHolderNorm n T s σ (fun x t ↦ B (u₁ x t) (u₂ x t)) ≤
        C * ‖B‖ * (spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T s σ u₂ +
          spatialHolderNorm n T s σ u₁ * spatialHolderNorm n T 0 σ u₂) := by
  let Cfun : ℕ → ℝ := fun k ↦
    if hk : k ≤ s then Classical.choose (interp_product_pair_le (n := n) hσ0 hσ1 hk) else 0
  let C_pair : ℝ := ∑ k ∈ Finset.range (s + 1), Cfun k
  have hCfun_nonneg : ∀ k, 0 ≤ Cfun k := fun k ↦ by
    by_cases hk : k ≤ s
    · simp only [Cfun, hk]
      exact (Classical.choose_spec (interp_product_pair_le (n := n) hσ0 hσ1 hk)).1.le
    · simp [Cfun, hk]
  have hC_pair_pos : 0 < C_pair := by
    have h0 : 0 < Cfun 0 := by
      have hk0 : 0 ≤ s := Nat.zero_le s
      simp only [Cfun, hk0, ↓reduceDIte]
      exact (Classical.choose_spec (interp_product_pair_le (n := n) hσ0 hσ1 hk0)).1
    exact lt_of_lt_of_le h0 <| Finset.single_le_sum (fun k _ ↦ hCfun_nonneg k)
      (Finset.mem_range.mpr (Nat.zero_lt_succ s))
  refine ⟨3 * (2 : ℝ) ^ s * C_pair, by positivity,
    fun T E₁ E₂ E₃ _ _ _ _ _ _ B u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  let P : ℝ := spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T s σ u₂ +
    spatialHolderNorm n T s σ u₁ * spatialHolderNorm n T 0 σ u₂
  have hP0 : 0 ≤ P := add_nonneg
    (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
    (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
  have hpair : ∀ {k : ℕ}, k ≤ s →
      spatialHolderNorm n T k σ u₁ * spatialHolderNorm n T (s - k) σ u₂ ≤ C_pair * P :=
    fun {k} hks ↦ by
      have hspec :=
        (Classical.choose_spec (interp_product_pair_le (n := n) hσ0 hσ1 hks)).2 T hu₁ hu₂
      have hCk : Classical.choose (interp_product_pair_le (n := n) hσ0 hσ1 hks) ≤ C_pair := by
        have hmem : k ∈ Finset.range (s + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hks)
        have hle := Finset.single_le_sum (fun m _ ↦ hCfun_nonneg m) hmem
        simpa only [Cfun, hks, ↓reduceDIte] using hle
      exact hspec.trans (mul_le_mul_of_nonneg_right hCk hP0)
  have hcd₁ : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (s : ℕ) (fun y ↦ u₁ y t) :=
    ((hasBoundedSpatialDerivs_iff _).mp ((hasFiniteSpatialHolder_iff _).mp hu₁).1).1
  have hcd₂ : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ (s : ℕ) (fun y ↦ u₂ y t) :=
    ((hasBoundedSpatialDerivs_iff _).mp ((hasFiniteSpatialHolder_iff _).mp hu₂).1).1
  have hchoose_sum : ∀ {α : MultiIndex n}, α ∈ MultiIndex.degreeLeFinset n s →
      ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) ≤ (2 : ℝ) ^ s := fun {α} hα ↦ by
    rw [MultiIndex.mem_degreeLeFinset_iff] at hα
    have hnat : ∑ γ ∈ α.iicFinset, α.choose γ = 2 ^ α.degree := MultiIndex.sum_iicFinset_choose α
    have hpow : (2 : ℝ) ^ α.degree ≤ (2 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hα
    simpa only [← Nat.cast_sum, hnat, Nat.cast_pow, Nat.cast_ofNat] using hpow
  have hterm_pt : ∀ {α : MultiIndex n} (hα : α ∈ MultiIndex.degreeLeFinset n s)
      {γ : MultiIndex n} (hγ : γ ∈ α.iicFinset) (x : Euc n) {t : ℝ} (ht : t ∈ Set.Icc 0 T),
      ‖B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t)‖ ≤
        ‖B‖ * C_pair * P := fun {α} hα {γ} hγ x {t} ht ↦ by
    rw [MultiIndex.mem_degreeLeFinset_iff] at hα
    rw [MultiIndex.mem_iicFinset_iff] at hγ
    have hγdeg : γ.degree ≤ α.degree :=
      Finset.sum_le_sum fun i _ ↦ hγ i
    have hγs : γ.degree ≤ s := hγdeg.trans hα
    have hsks : s - γ.degree ≤ s := Nat.sub_le s γ.degree
    have hsub_deg : (α - γ).degree ≤ s - γ.degree := by
      rw [degree_sub_of_le hγ]
      omega
    have h1 : ‖spatialPartial γ u₁ x t‖ ≤ spatialHolderNorm n T γ.degree σ u₁ :=
      (norm_spatialPartial_le ((hasFiniteSpatialHolder_iff _).mp (hu₁.mono hγs)).1
        (MultiIndex.mem_degreeLeFinset_iff.mpr le_rfl) x ht).trans
        (spatialNorm_le_spatialHolderNorm n T γ.degree σ u₁)
    have h2 : ‖spatialPartial (α - γ) u₂ x t‖ ≤ spatialHolderNorm n T (s - γ.degree) σ u₂ :=
      (norm_spatialPartial_le ((hasFiniteSpatialHolder_iff _).mp (hu₂.mono hsks)).1
        (MultiIndex.mem_degreeLeFinset_iff.mpr hsub_deg) x ht).trans
        (spatialNorm_le_spatialHolderNorm n T (s - γ.degree) σ u₂)
    calc
      ‖B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t)‖
        ≤ ‖B (spatialPartial γ u₁ x t)‖ * ‖spatialPartial (α - γ) u₂ x t‖ :=
        (B _).le_opNorm _
      _ ≤ (‖B‖ * ‖spatialPartial γ u₁ x t‖) * ‖spatialPartial (α - γ) u₂ x t‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖B‖ * spatialHolderNorm n T γ.degree σ u₁ *
          spatialHolderNorm n T (s - γ.degree) σ u₂ := by
        rw [mul_assoc, mul_assoc]
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (norm_nonneg _) (spatialHolderNorm_nonneg _ _ _ _ _))
          (norm_nonneg B)
      _ = ‖B‖ * (spatialHolderNorm n T γ.degree σ u₁ *
          spatialHolderNorm n T (s - γ.degree) σ u₂) := mul_assoc _ _ _
      _ ≤ ‖B‖ * (C_pair * P) := mul_le_mul_of_nonneg_left (hpair hγs) (norm_nonneg B)
      _ = ‖B‖ * C_pair * P := (mul_assoc _ _ _).symm
  let M : ℝ := (2 : ℝ) ^ s * (‖B‖ * C_pair * P)
  have hM0 : 0 ≤ M := by positivity
  have hM : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialPartial α (fun y τ ↦ B (u₁ y τ) (u₂ y τ)) x t‖ ≤ M := fun α hα x t ht ↦ by
    have hαdeg : (α.degree : WithTop ℕ∞) ≤ s :=
      Nat.cast_le.mpr (MultiIndex.mem_degreeLeFinset_iff.mp hα)
    rw [spatialPartial_bilinear B α ((hcd₁ t ht).of_le hαdeg) ((hcd₂ t ht).of_le hαdeg) x]
    calc
      ‖∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) •
          B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t)‖
        ≤ ∑ γ ∈ α.iicFinset, ‖(α.choose γ : ℝ) •
            B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t)‖ := norm_sum_le _ _
      _ = ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) *
            ‖B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t)‖ := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [norm_smul, Real.norm_natCast]
      _ ≤ ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) * (‖B‖ * C_pair * P) := by
          refine Finset.sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_left
            (hterm_pt hα hγ x ht) (Nat.cast_nonneg _)
      _ = (∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)) * (‖B‖ * C_pair * P) := (Finset.sum_mul _ _ _).symm
      _ ≤ M := mul_le_mul_of_nonneg_right (hchoose_sum hα) (by positivity)
  by_cases hσ : σ = 0
  · subst hσ
    rw [spatialHolderNorm_zero_exp]
    calc
      spatialNorm n T s (fun x t ↦ B (u₁ x t) (u₂ x t)) ≤ M := spatialNorm_le hM0 hM
      _ ≤ 3 * (2 : ℝ) ^ s * C_pair * ‖B‖ * P := by
        have hM' : M = (2 : ℝ) ^ s * C_pair * ‖B‖ * P := by dsimp [M]; ring
        rw [hM']
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ s * C_pair * ‖B‖ * P by positivity]
  · have hσpos : 0 < σ := lt_of_le_of_ne hσ0 (Ne.symm hσ)
    let H : ℝ := 2 * M
    have hH0 : 0 ≤ H := by positivity
    have hH : ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x y : Euc n, ∀ t ∈ Set.Icc 0 T,
        x ≠ y → ‖x - y‖ ≤ 1 →
        ‖spatialPartial α (fun z τ ↦ B (u₁ z τ) (u₂ z τ)) x t -
          spatialPartial α (fun z τ ↦ B (u₁ z τ) (u₂ z τ)) y t‖ ≤ H * ‖x - y‖ ^ σ :=
      fun α hα x y t ht _ hle ↦ by
        have hαdeg : (α.degree : WithTop ℕ∞) ≤ s :=
          Nat.cast_le.mpr (MultiIndex.mem_degreeLeFinset_iff.mp hα)
        rw [spatialPartial_bilinear B α ((hcd₁ t ht).of_le hαdeg) ((hcd₂ t ht).of_le hαdeg) x,
          spatialPartial_bilinear B α ((hcd₁ t ht).of_le hαdeg) ((hcd₂ t ht).of_le hαdeg) y,
          ← Finset.sum_sub_distrib]
        have hterm_diff : ∀ {γ : MultiIndex n}, γ ∈ α.iicFinset →
            ‖B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t) -
              B (spatialPartial γ u₁ y t) (spatialPartial (α - γ) u₂ y t)‖ ≤
              2 * (‖B‖ * C_pair * P) * ‖x - y‖ ^ σ := fun {γ} hγ ↦ by
          have hαd : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
          have hγle : γ ≤ α := MultiIndex.mem_iicFinset_iff.mp hγ
          have hγdeg : γ.degree ≤ α.degree := Finset.sum_le_sum fun i _ ↦ hγle i
          have hγs : γ.degree ≤ s := hγdeg.trans hαd
          have hsks : s - γ.degree ≤ s := Nat.sub_le s γ.degree
          have hsub_deg : (α - γ).degree ≤ s - γ.degree := by rw [degree_sub_of_le hγle]; omega
          have hd1 : ‖spatialPartial γ u₁ x t - spatialPartial γ u₁ y t‖ ≤
              spatialHolderNorm n T γ.degree σ u₁ * ‖x - y‖ ^ σ :=
            norm_partial_sub_le_of_pos (hu₁.mono hγs) hσpos
              (MultiIndex.mem_degreeLeFinset_iff.mpr le_rfl) ht hle
          have hm2 : ‖spatialPartial (α - γ) u₂ x t‖ ≤
              spatialHolderNorm n T (s - γ.degree) σ u₂ :=
            (norm_spatialPartial_le ((hasFiniteSpatialHolder_iff _).mp (hu₂.mono hsks)).1
              (MultiIndex.mem_degreeLeFinset_iff.mpr hsub_deg) x ht).trans
              (spatialNorm_le_spatialHolderNorm n T (s - γ.degree) σ u₂)
          have hm1 : ‖spatialPartial γ u₁ y t‖ ≤ spatialHolderNorm n T γ.degree σ u₁ :=
            (norm_spatialPartial_le ((hasFiniteSpatialHolder_iff _).mp (hu₁.mono hγs)).1
              (MultiIndex.mem_degreeLeFinset_iff.mpr le_rfl) y ht).trans
              (spatialNorm_le_spatialHolderNorm n T γ.degree σ u₁)
          have hd2 : ‖spatialPartial (α - γ) u₂ x t - spatialPartial (α - γ) u₂ y t‖ ≤
              spatialHolderNorm n T (s - γ.degree) σ u₂ * ‖x - y‖ ^ σ :=
            norm_partial_sub_le_of_pos (hu₂.mono hsks) hσpos
              (MultiIndex.mem_degreeLeFinset_iff.mpr hsub_deg) ht hle
          have hsplit :
              B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t) -
                B (spatialPartial γ u₁ y t) (spatialPartial (α - γ) u₂ y t) =
                B (spatialPartial γ u₁ x t - spatialPartial γ u₁ y t)
                  (spatialPartial (α - γ) u₂ x t) +
                  B (spatialPartial γ u₁ y t)
                    (spatialPartial (α - γ) u₂ x t - spatialPartial (α - γ) u₂ y t) := by
            simp only [map_sub, sub_apply]
            abel
          rw [hsplit]
          have ha : ‖B (spatialPartial γ u₁ x t - spatialPartial γ u₁ y t)
              (spatialPartial (α - γ) u₂ x t)‖ ≤ (‖B‖ * C_pair * P) * ‖x - y‖ ^ σ := by
            calc
              ‖B (spatialPartial γ u₁ x t - spatialPartial γ u₁ y t)
                  (spatialPartial (α - γ) u₂ x t)‖
                ≤ ‖B‖ * ‖spatialPartial γ u₁ x t - spatialPartial γ u₁ y t‖ *
                    ‖spatialPartial (α - γ) u₂ x t‖ :=
                  ((B _).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
              _ ≤ ‖B‖ * (spatialHolderNorm n T γ.degree σ u₁ * ‖x - y‖ ^ σ) *
                    spatialHolderNorm n T (s - γ.degree) σ u₂ := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hd1 (norm_nonneg B)) hm2
                    (norm_nonneg _)
                    (mul_nonneg (norm_nonneg B)
                      (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _)
                        (Real.rpow_nonneg (norm_nonneg _) _)))
              _ = ‖B‖ * (spatialHolderNorm n T γ.degree σ u₁ *
                    spatialHolderNorm n T (s - γ.degree) σ u₂) * ‖x - y‖ ^ σ := by ring
              _ ≤ ‖B‖ * (C_pair * P) * ‖x - y‖ ^ σ := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hpair hγs) (norm_nonneg B))
                    (Real.rpow_nonneg (norm_nonneg _) _)
              _ = (‖B‖ * C_pair * P) * ‖x - y‖ ^ σ := by ring
          have hb : ‖B (spatialPartial γ u₁ y t)
              (spatialPartial (α - γ) u₂ x t - spatialPartial (α - γ) u₂ y t)‖ ≤
              (‖B‖ * C_pair * P) * ‖x - y‖ ^ σ := by
            calc
              ‖B (spatialPartial γ u₁ y t)
                  (spatialPartial (α - γ) u₂ x t - spatialPartial (α - γ) u₂ y t)‖
                ≤ ‖B‖ * ‖spatialPartial γ u₁ y t‖ *
                    ‖spatialPartial (α - γ) u₂ x t - spatialPartial (α - γ) u₂ y t‖ :=
                  ((B _).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
              _ ≤ ‖B‖ * spatialHolderNorm n T γ.degree σ u₁ *
                    (spatialHolderNorm n T (s - γ.degree) σ u₂ * ‖x - y‖ ^ σ) := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left hm1 (norm_nonneg B)) hd2
                    (norm_nonneg _)
                    (mul_nonneg (norm_nonneg B) (spatialHolderNorm_nonneg _ _ _ _ _))
              _ = ‖B‖ * (spatialHolderNorm n T γ.degree σ u₁ *
                    spatialHolderNorm n T (s - γ.degree) σ u₂) * ‖x - y‖ ^ σ := by ring
              _ ≤ ‖B‖ * (C_pair * P) * ‖x - y‖ ^ σ := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hpair hγs) (norm_nonneg B))
                    (Real.rpow_nonneg (norm_nonneg _) _)
              _ = (‖B‖ * C_pair * P) * ‖x - y‖ ^ σ := by ring
          exact (norm_add_le _ _).trans (by linarith)
        calc
          ‖∑ γ ∈ α.iicFinset,
              ((α.choose γ : ℝ) • B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t) -
               (α.choose γ : ℝ) • B (spatialPartial γ u₁ y t) (spatialPartial (α - γ) u₂ y t))‖
            ≤ ∑ γ ∈ α.iicFinset,
                ‖(α.choose γ : ℝ) •
                  (B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t) -
                   B (spatialPartial γ u₁ y t) (spatialPartial (α - γ) u₂ y t))‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
              rw [smul_sub]
          _ = ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) *
                ‖B (spatialPartial γ u₁ x t) (spatialPartial (α - γ) u₂ x t) -
                  B (spatialPartial γ u₁ y t) (spatialPartial (α - γ) u₂ y t)‖ := by
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              rw [norm_smul, Real.norm_natCast]
          _ ≤ ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) * (2 * (‖B‖ * C_pair * P) * ‖x - y‖ ^ σ) :=
              Finset.sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_left
                (hterm_diff hγ) (Nat.cast_nonneg _)
          _ = (∑ γ ∈ α.iicFinset, (α.choose γ : ℝ)) * (2 * (‖B‖ * C_pair * P) * ‖x - y‖ ^ σ) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (2 : ℝ) ^ s * (2 * (‖B‖ * C_pair * P) * ‖x - y‖ ^ σ) :=
              mul_le_mul_of_nonneg_right (hchoose_sum hα) (by positivity)
          _ = H * ‖x - y‖ ^ σ := by dsimp [H, M]; ring
    have hholder := spatialHolderNorm_le hσ hM0 hH0 hM hH
    calc
      spatialHolderNorm n T s σ (fun x t ↦ B (u₁ x t) (u₂ x t)) ≤ M + H := hholder
      _ = 3 * (2 : ℝ) ^ s * C_pair * ‖B‖ * P := by dsimp [H, M]; ring

theorem spatialHolderNorm_mul_le (n s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T : ℝ) {u₁ u₂ : Euc n → ℝ → ℝ},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      spatialHolderNorm n T s σ (fun x t ↦ u₁ x t * u₂ x t) ≤
        C * (spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T s σ u₂ +
          spatialHolderNorm n T s σ u₁ * spatialHolderNorm n T 0 σ u₂) := by
  rcases spatialHolderNorm_bilinear_le n s hσ0 hσ1 with ⟨C, hC, hbil⟩
  refine ⟨C, hC, fun T u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  have h1 := hbil T (ContinuousLinearMap.mul ℝ ℝ) hu₁ hu₂
  have hP0 : 0 ≤ spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T s σ u₂ +
      spatialHolderNorm n T s σ u₁ * spatialHolderNorm n T 0 σ u₂ :=
    add_nonneg
      (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
      (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
  calc
    spatialHolderNorm n T s σ (fun x t ↦ u₁ x t * u₂ x t)
      = spatialHolderNorm n T s σ (fun x t ↦ (ContinuousLinearMap.mul ℝ ℝ) (u₁ x t) (u₂ x t)) :=
      rfl
    _ ≤ C * ‖ContinuousLinearMap.mul ℝ ℝ‖ * _ := h1
    _ ≤ C * 1 * _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_mul_le ℝ ℝ) hC.le) hP0
    _ = C * _ := by ring

theorem spatialHolderNorm_smul_le (n s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {u₁ : Euc n → ℝ → ℝ} {u₂ : Euc n → ℝ → E},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      spatialHolderNorm n T s σ (fun x t ↦ u₁ x t • u₂ x t) ≤
        C * (spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T s σ u₂ +
          spatialHolderNorm n T s σ u₁ * spatialHolderNorm n T 0 σ u₂) := by
  rcases spatialHolderNorm_bilinear_le n s hσ0 hσ1 with ⟨C, hC, hbil⟩
  refine ⟨C, hC, fun T E _ _ u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  have h1 := hbil T (ContinuousLinearMap.lsmul ℝ ℝ (E := E)) hu₁ hu₂
  have hP0 : 0 ≤ spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T s σ u₂ +
      spatialHolderNorm n T s σ u₁ * spatialHolderNorm n T 0 σ u₂ :=
    add_nonneg
      (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
      (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
  calc
    spatialHolderNorm n T s σ (fun x t ↦ u₁ x t • u₂ x t)
      = spatialHolderNorm n T s σ
          (fun x t ↦ (ContinuousLinearMap.lsmul ℝ ℝ (E := E)) (u₁ x t) (u₂ x t)) := rfl
    _ ≤ C * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := E)‖ * _ := h1
    _ ≤ C * 1 * _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℝ) (E := E) (R := ℝ)) hC.le) hP0
    _ = C * _ := by ring

private lemma opNorm_innerSL_le_one (n : ℕ) :
    ‖(innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  rw [innerSL_apply_apply ℝ x y, one_mul]
  exact norm_inner_le_norm x y

theorem spatialHolderNorm_inner_le (n s : ℕ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    ∃ C > 0, ∀ (T : ℝ) {u₁ u₂ : Euc n → ℝ → Euc n},
      HasFiniteSpatialHolder n T s σ u₁ →
      HasFiniteSpatialHolder n T s σ u₂ →
      spatialHolderNorm n T s σ (fun x t ↦ inner ℝ (u₁ x t) (u₂ x t)) ≤
        C * (spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T s σ u₂ +
          spatialHolderNorm n T s σ u₁ * spatialHolderNorm n T 0 σ u₂) := by
  rcases spatialHolderNorm_bilinear_le n s hσ0 hσ1 with ⟨C, hC, hbil⟩
  refine ⟨C, hC, fun T u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  have h1 := hbil T (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) hu₁ hu₂
  have hP0 : 0 ≤ spatialHolderNorm n T 0 σ u₁ * spatialHolderNorm n T s σ u₂ +
      spatialHolderNorm n T s σ u₁ * spatialHolderNorm n T 0 σ u₂ :=
    add_nonneg
      (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
      (mul_nonneg (spatialHolderNorm_nonneg _ _ _ _ _) (spatialHolderNorm_nonneg _ _ _ _ _))
  calc
    spatialHolderNorm n T s σ (fun x t ↦ inner ℝ (u₁ x t) (u₂ x t))
      = spatialHolderNorm n T s σ
          (fun x t ↦ (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) (u₁ x t) (u₂ x t)) := by
      simp only [innerSL_apply_apply]
    _ ≤ C * ‖(innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)‖ * _ := h1
    _ ≤ C * 1 * _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (opNorm_innerSL_le_one n) hC.le) hP0
    _ = C * _ := by ring

/-! ### Moser-type commutator estimates -/

/-- The spatial derivative commutator `D^α (B u v) - B u (D^α v)`. -/
@[expose] noncomputable def spatialCommutator {n : ℕ} {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) (α : MultiIndex n)
    (u : Euc n → ℝ → E₁) (v : Euc n → ℝ → E₂) (x : Euc n) (t : ℝ) : E₃ :=
  spatialPartial α (fun y τ ↦ B (u y τ) (v y τ)) x t - B (u x t) (spatialPartial α v x t)

lemma spatialCommutator_def {n : ℕ} {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) (α : MultiIndex n)
    (u : Euc n → ℝ → E₁) (v : Euc n → ℝ → E₂) (x : Euc n) (t : ℝ) :
    spatialCommutator B α u v x t =
      spatialPartial α (fun y τ ↦ B (u y τ) (v y τ)) x t - B (u x t) (spatialPartial α v x t) :=
  rfl

lemma spatialCommutator_eq_sum {n : ℕ} {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) (α : MultiIndex n)
    {u : Euc n → ℝ → E₁} {v : Euc n → ℝ → E₂} {t : ℝ}
    (hu : ContDiff ℝ ↑α.degree (fun y ↦ u y t))
    (hv : ContDiff ℝ ↑α.degree (fun y ↦ v y t))
    (x : Euc n) :
    spatialCommutator B α u v x t =
      ∑ γ ∈ α.iicFinset.erase 0, (α.choose γ : ℝ) •
        B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t) := by
  rw [spatialCommutator_def, spatialPartial_bilinear B α hu hv x,
    ← Finset.add_sum_erase α.iicFinset _ (MultiIndex.zero_mem_iicFinset α)]
  have hsub0 : α - 0 = α := by
    ext j
    exact Nat.sub_zero (α j)
  simp only [MultiIndex.choose_zero_right, Nat.cast_one, one_smul, hsub0,
    spatialPartial_zero, add_sub_cancel_left]

private lemma interp_commutator_pair_le {n k s : ℕ} (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hks : k ≤ s) :
    ∃ C > 0, ∀ (T : ℝ) {E₁ : Type*} {E₂ : Type*}
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      {u : Euc n → ℝ → E₁} {v : Euc n → ℝ → E₂},
      HasBoundedSpatialDerivs n T s u →
      HasBoundedSpatialDerivs n T s v →
      spatialNorm n T k u * spatialNorm n T (s - k) v ≤
        C * (spatialNorm n T 1 u * spatialNorm n T (s - 1) v +
          spatialNorm n T s u * spatialNorm n T 0 v) := by
  by_cases hk_eq_1 : k = 1
  · subst hk_eq_1
    refine ⟨1, zero_lt_one, fun T E₁ E₂ _ _ _ _ u v _ _ ↦ ?_⟩
    have hnonneg : 0 ≤ spatialNorm n T s u * spatialNorm n T 0 v :=
      mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)
    linarith
  · by_cases hk_eq_s : k = s
    · rcases hk_eq_s with rfl
      rw [Nat.sub_self]
      refine ⟨1, zero_lt_one, fun T E₁ E₂ _ _ _ _ u v _ _ ↦ ?_⟩
      have hnonneg : 0 ≤ spatialNorm n T 1 u * spatialNorm n T (k - 1) v :=
        mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)
      linarith
    · have hk1_lt : 1 < k := lt_of_le_of_ne hk1 (Ne.symm hk_eq_1)
      have hks_lt : k < s := lt_of_le_of_ne hks hk_eq_s
      have h1s_lt : 1 < s := lt_trans hk1_lt hks_lt
      rcases spatialNorm_interp n 1 k s hk1 hks h1s_lt with ⟨C₁, hC₁, hI₁⟩
      rcases spatialNorm_interp n 0 (s - k) (s - 1) (Nat.zero_le _) (by omega) (by omega) with
        ⟨C₂, hC₂, hI₂⟩
      refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun T E₁ E₂ _ _ _ _ u v hu hv ↦ ?_⟩
      have hb₁ := hI₁ T u hu
      have hb₂ := hI₂ T v (hv.mono (Nat.sub_le s 1))
      have hs1_ne : ((s : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) < s := Nat.one_lt_cast.mpr h1s_lt
        linarith
      have hsub_rew : ((↑(s - k) : ℝ) - ↑(0 : ℕ)) / ((↑(s - 1) : ℝ) - ↑(0 : ℕ)) =
          1 - ((k : ℝ) - 1) / ((s : ℝ) - 1) := by
        rw [Nat.cast_sub hks, Nat.cast_sub hs, Nat.cast_zero, Nat.cast_one]
        field_simp [hs1_ne]
        ring
      have h1sub_rew : 1 - ((↑(s - k) : ℝ) - ↑(0 : ℕ)) / ((↑(s - 1) : ℝ) - ↑(0 : ℕ)) =
          ((k : ℝ) - 1) / ((s : ℝ) - 1) := by
        rw [hsub_rew]
        ring
      dsimp only at hb₁ hb₂
      rw [h1sub_rew, hsub_rew] at hb₂
      simp only [Nat.cast_one] at hb₁
      have hθ0 : 0 ≤ ((k : ℝ) - 1) / ((s : ℝ) - 1) := by
        refine div_nonneg ?_ ?_ <;> linarith [show (1 : ℝ) ≤ k from Nat.one_le_cast.mpr hk1,
          show (1 : ℝ) < s from Nat.one_lt_cast.mpr h1s_lt]
      have hθ1 : ((k : ℝ) - 1) / ((s : ℝ) - 1) ≤ 1 := by
        refine div_le_one_of_le₀ ?_ ?_
        · linarith [show (k : ℝ) ≤ s from Nat.cast_le.mpr hks]
        · linarith [show (1 : ℝ) < s from Nat.one_lt_cast.mpr h1s_lt]
      have hmul :
          spatialNorm n T k u * spatialNorm n T (s - k) v ≤
            (C₁ * C₂) *
              (spatialNorm n T 1 u ^ (1 - ((k : ℝ) - 1) / ((s : ℝ) - 1)) *
                spatialNorm n T s u ^ (((k : ℝ) - 1) / ((s : ℝ) - 1)) *
                (spatialNorm n T 0 v ^ (((k : ℝ) - 1) / ((s : ℝ) - 1)) *
                  spatialNorm n T (s - 1) v ^ (1 - ((k : ℝ) - 1) / ((s : ℝ) - 1)))) := by
        calc
          spatialNorm n T k u * spatialNorm n T (s - k) v
            ≤ (C₁ * spatialNorm n T 1 u ^ (1 - ((k : ℝ) - 1) / ((s : ℝ) - 1)) *
                spatialNorm n T s u ^ (((k : ℝ) - 1) / ((s : ℝ) - 1))) *
              (C₂ * spatialNorm n T 0 v ^ (((k : ℝ) - 1) / ((s : ℝ) - 1)) *
                spatialNorm n T (s - 1) v ^ (1 - ((k : ℝ) - 1) / ((s : ℝ) - 1))) :=
            mul_le_mul hb₁ hb₂ (spatialNorm_nonneg _ _ _ _) (mul_nonneg
              (mul_nonneg hC₁.le (Real.rpow_nonneg (spatialNorm_nonneg _ _ _ _) _))
              (Real.rpow_nonneg (spatialNorm_nonneg _ _ _ _) _))
          _ = (C₁ * C₂) * _ := by ring
      exact hmul.trans <| mul_le_mul_of_nonneg_left
        (rpow_mul_rpow_le_add (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _)
          (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _) hθ0 hθ1)
        (mul_pos hC₁ hC₂).le

theorem spatialNorm_commutator_le (n s : ℕ) (hs : 1 ≤ s) :
    ∃ C > 0, ∀ (T : ℝ) {E₁ : Type*} {E₂ : Type*} {E₃ : Type*}
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
      (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {u : Euc n → ℝ → E₁} {v : Euc n → ℝ → E₂},
      HasBoundedSpatialDerivs n T s u →
      HasBoundedSpatialDerivs n T s v →
      ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialCommutator B α u v x t‖ ≤
        C * ‖B‖ * (spatialNorm n T 1 u * spatialNorm n T (s - 1) v +
          spatialNorm n T s u * spatialNorm n T 0 v) := by
  let Cfun : ℕ → ℝ := fun k ↦
    if hk : 1 ≤ k ∧ k ≤ s then
      Classical.choose (interp_commutator_pair_le (n := n) hs hk.1 hk.2)
    else 0
  let C_pair : ℝ := ∑ k ∈ Finset.range (s + 1), Cfun k
  have hCfun_nonneg : ∀ k, 0 ≤ Cfun k := fun k ↦ by
    by_cases hk : 1 ≤ k ∧ k ≤ s
    · simp only [Cfun, hk]
      exact (Classical.choose_spec (interp_commutator_pair_le (n := n) hs hk.1 hk.2)).1.le
    · simp [Cfun, hk]
  have hC_pair_pos : 0 < C_pair := by
    have hk1 : 1 ≤ 1 ∧ 1 ≤ s := ⟨le_rfl, hs⟩
    have h1 : 0 < Cfun 1 := by
      simp only [Cfun, hk1]
      exact (Classical.choose_spec (interp_commutator_pair_le (n := n) hs hk1.1 hk1.2)).1
    exact lt_of_lt_of_le h1 <| Finset.single_le_sum (fun k _ ↦ hCfun_nonneg k)
      (Finset.mem_range.mpr (by omega))
  refine ⟨(2 : ℝ) ^ s * C_pair, by positivity,
    fun T E₁ E₂ E₃ _ _ _ _ _ _ B u v hu hv α hα x t ht ↦ ?_⟩
  let P : ℝ := spatialNorm n T 1 u * spatialNorm n T (s - 1) v +
    spatialNorm n T s u * spatialNorm n T 0 v
  have hP0 : 0 ≤ P := add_nonneg
    (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
    (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
  have hcd_u : ContDiff ℝ ↑α.degree (fun y ↦ u y t) :=
    (((hasBoundedSpatialDerivs_iff _).mp hu).1 t ht).of_le
      (Nat.cast_le.mpr (MultiIndex.mem_degreeLeFinset_iff.mp hα))
  have hcd_v : ContDiff ℝ ↑α.degree (fun y ↦ v y t) :=
    (((hasBoundedSpatialDerivs_iff _).mp hv).1 t ht).of_le
      (Nat.cast_le.mpr (MultiIndex.mem_degreeLeFinset_iff.mp hα))
  rw [spatialCommutator_eq_sum B α hcd_u hcd_v x]
  have hterm : ∀ {γ : MultiIndex n}, γ ∈ α.iicFinset.erase 0 →
      ‖B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t)‖ ≤ ‖B‖ * C_pair * P :=
    fun {γ} hγ ↦ by
      have hne : γ ≠ 0 := (Finset.mem_erase.mp hγ).1
      have hγle : γ ≤ α := MultiIndex.mem_iicFinset_iff.mp (Finset.mem_erase.mp hγ).2
      have hγpos : 1 ≤ γ.degree := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        have hpos : 0 < γ i := Nat.pos_of_ne_zero hi
        exact hpos.trans_le (Finset.single_le_sum (f := γ) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
      have hαd : α.degree ≤ s := MultiIndex.mem_degreeLeFinset_iff.mp hα
      have hγd : γ.degree ≤ α.degree := Finset.sum_le_sum fun i _ ↦ hγle i
      have hγs : γ.degree ≤ s := hγd.trans hαd
      have hsks : s - γ.degree ≤ s := Nat.sub_le s γ.degree
      have hsub_deg : (α - γ).degree ≤ s - γ.degree := by
        rw [degree_sub_of_le hγle]
        omega
      have h1 : ‖spatialPartial γ u x t‖ ≤ spatialNorm n T γ.degree u :=
        norm_spatialPartial_le (hu.mono hγs) (MultiIndex.mem_degreeLeFinset_iff.mpr le_rfl) x ht
      have h2 : ‖spatialPartial (α - γ) v x t‖ ≤ spatialNorm n T (s - γ.degree) v :=
        norm_spatialPartial_le (hv.mono hsks) (MultiIndex.mem_degreeLeFinset_iff.mpr hsub_deg) x ht
      have hspec :=
        (Classical.choose_spec (interp_commutator_pair_le (n := n) hs hγpos hγs)).2 T hu hv
      have hCk : Classical.choose (interp_commutator_pair_le (n := n) hs hγpos hγs) ≤ C_pair := by
        have hk : 1 ≤ γ.degree ∧ γ.degree ≤ s := ⟨hγpos, hγs⟩
        have hmem : γ.degree ∈ Finset.range (s + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hγs)
        have hle := Finset.single_le_sum (fun m _ ↦ hCfun_nonneg m) hmem
        dsimp only [Cfun] at hle
        rw [dite_eq_left hk] at hle
        exact hle
      calc
        ‖B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t)‖
          ≤ ‖B‖ * ‖spatialPartial γ u x t‖ * ‖spatialPartial (α - γ) v x t‖ :=
            ((B _).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))
        _ ≤ ‖B‖ * spatialNorm n T γ.degree u * spatialNorm n T (s - γ.degree) v :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg B)) h2 (norm_nonneg _)
              (mul_nonneg (norm_nonneg B) (spatialNorm_nonneg _ _ _ _))
        _ = ‖B‖ * (spatialNorm n T γ.degree u * spatialNorm n T (s - γ.degree) v) :=
            mul_assoc _ _ _
        _ ≤ ‖B‖ * (C_pair * P) :=
            mul_le_mul_of_nonneg_left (hspec.trans (mul_le_mul_of_nonneg_right hCk hP0))
              (norm_nonneg B)
        _ = ‖B‖ * C_pair * P := (mul_assoc _ _ _).symm
  have hchoose_sum : ∑ γ ∈ α.iicFinset.erase 0, (α.choose γ : ℝ) ≤ (2 : ℝ) ^ s := by
    have hsub : ∑ γ ∈ α.iicFinset.erase 0, (α.choose γ : ℝ) ≤
        ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 α.iicFinset)
        fun _ _ _ ↦ Nat.cast_nonneg _
    have hnat : ∑ γ ∈ α.iicFinset, α.choose γ = 2 ^ α.degree := MultiIndex.sum_iicFinset_choose α
    have hpow : (2 : ℝ) ^ α.degree ≤ (2 : ℝ) ^ s :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (MultiIndex.mem_degreeLeFinset_iff.mp hα)
    calc
      ∑ γ ∈ α.iicFinset.erase 0, (α.choose γ : ℝ) ≤ ∑ γ ∈ α.iicFinset, (α.choose γ : ℝ) := hsub
      _ = (2 : ℝ) ^ α.degree := by
          simp only [← Nat.cast_sum, hnat, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ s := hpow
  calc
    ‖∑ γ ∈ α.iicFinset.erase 0, (α.choose γ : ℝ) •
        B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t)‖
      ≤ ∑ γ ∈ α.iicFinset.erase 0, ‖(α.choose γ : ℝ) •
          B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t)‖ := norm_sum_le _ _
    _ = ∑ γ ∈ α.iicFinset.erase 0, (α.choose γ : ℝ) *
          ‖B (spatialPartial γ u x t) (spatialPartial (α - γ) v x t)‖ := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [norm_smul, Real.norm_natCast]
    _ ≤ ∑ γ ∈ α.iicFinset.erase 0, (α.choose γ : ℝ) * (‖B‖ * C_pair * P) :=
        Finset.sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_left (hterm hγ) (Nat.cast_nonneg _)
    _ = (∑ γ ∈ α.iicFinset.erase 0, (α.choose γ : ℝ)) * (‖B‖ * C_pair * P) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ s * (‖B‖ * C_pair * P) := mul_le_mul_of_nonneg_right hchoose_sum (by positivity)
    _ = (2 : ℝ) ^ s * C_pair * ‖B‖ * P := by ring

theorem spatialNorm_commutator_inner_le (n s : ℕ) (hs : 1 ≤ s) :
    ∃ C > 0, ∀ (T : ℝ) {b : Euc n → ℝ → Euc n} {w : Euc n → ℝ → ℝ},
      HasBoundedSpatialDerivs n T s b →
      HasBoundedSpatialDerivs n T (s + 1) w →
      ∀ α ∈ MultiIndex.degreeLeFinset n s, ∀ x : Euc n, ∀ t ∈ Set.Icc 0 T,
      ‖spatialCommutator (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
        α b (spatialGradVec w) x t‖ ≤
        C * (spatialNorm n T 1 b * spatialNorm n T s w +
          spatialNorm n T s b * spatialNorm n T 1 w) := by
  rcases spatialNorm_commutator_le n s hs with ⟨C, hC, hcomm⟩
  refine ⟨C * max n 1, by positivity, fun T b w hb hw α hα x t ht ↦ ?_⟩
  have hdw : HasBoundedSpatialDerivs n T s (spatialGradVec w) := hw.spatialGradVec
  have h1 := hcomm T (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) hb hdw α hα x t ht
  have hdw0 : spatialNorm n T 0 (spatialGradVec w) ≤ (n : ℝ) * spatialNorm n T 1 w :=
    spatialNorm_spatialGradVec_le (hw.mono (by omega))
  have hdws1 : spatialNorm n T (s - 1) (spatialGradVec w) ≤ (n : ℝ) * spatialNorm n T s w := by
    have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs
    have hw_s : HasBoundedSpatialDerivs n T (s - 1 + 1) w := by
      rw [hs1]; exact hw.mono (by omega)
    simpa only [hs1] using spatialNorm_spatialGradVec_le hw_s
  have hle_max : (n : ℝ) ≤ (max n 1 : ℕ) := Nat.cast_le.mpr (le_max_left n 1)
  have hB1 : ‖(innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)‖ ≤ 1 := opNorm_innerSL_le_one n
  have hsum_nn : 0 ≤ spatialNorm n T 1 b * spatialNorm n T s w +
      spatialNorm n T s b * spatialNorm n T 1 w :=
    add_nonneg (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
      (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
  have hgrad_nn : 0 ≤ spatialNorm n T 1 b * spatialNorm n T (s - 1) (spatialGradVec w) +
      spatialNorm n T s b * spatialNorm n T 0 (spatialGradVec w) :=
    add_nonneg (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
      (mul_nonneg (spatialNorm_nonneg _ _ _ _) (spatialNorm_nonneg _ _ _ _))
  calc
    ‖spatialCommutator (innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) α b (spatialGradVec w) x t‖
      ≤ C * ‖(innerSL ℝ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ)‖ *
          (spatialNorm n T 1 b * spatialNorm n T (s - 1) (spatialGradVec w) +
            spatialNorm n T s b * spatialNorm n T 0 (spatialGradVec w)) := h1
    _ ≤ C * 1 *
          (spatialNorm n T 1 b * ((n : ℝ) * spatialNorm n T s w) +
            spatialNorm n T s b * ((n : ℝ) * spatialNorm n T 1 w)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hB1 hC.le) ?_ hgrad_nn (by positivity)
        exact add_le_add
          (mul_le_mul_of_nonneg_left hdws1 (spatialNorm_nonneg _ _ _ _))
          (mul_le_mul_of_nonneg_left hdw0 (spatialNorm_nonneg _ _ _ _))
    _ ≤ C * (max n 1 : ℕ) *
          (spatialNorm n T 1 b * spatialNorm n T s w +
            spatialNorm n T s b * spatialNorm n T 1 w) := by
        have hrew :
            C * 1 * (spatialNorm n T 1 b * ((n : ℝ) * spatialNorm n T s w) +
                spatialNorm n T s b * ((n : ℝ) * spatialNorm n T 1 w)) =
              C * (n : ℝ) * (spatialNorm n T 1 b * spatialNorm n T s w +
                spatialNorm n T s b * spatialNorm n T 1 w) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_max hC.le) hsum_nn

end

end Papers.arxiv_2611_15678
