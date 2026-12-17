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

public import Papers.arxiv_2604_00681.QuadraticRegularization
public import Papers.arxiv_2604_00681.AdaptedMollifiers

import Papers.arxiv_2604_00681.StationaryComparison
import Papers.arxiv_2604_00681.StationaryUniqueness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Quadratic Extended Weak Inequality and Uniform Coupling Bounds (`Section 5`, Theorem 5.9 Part 1a)

This module proves compact-interval uniform/Lipschitz/Taylor bounds for `(P.F, P.derivM)`,
`L^2 × L^2` bilinear integral convergence, and the extended weak variational inequality
`\eqref{EQ:WeakQ}` for `(η, v) ∈ W^{1,∞}(𝕋^d) × W^{2,∞}(𝕋^d)` with `essinf η > 0` from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `F_abs_le_and_lipschitz_of_Icc`, `derivM_abs_le_and_quadratic_taylor_of_Icc`: uniform bounds,
  Lipschitz continuity, and quadratic Taylor remainder for `P.F` and `P.derivM` on `[c₀, M]`.
* `tendsto_integral_bilin_of_L2`: `L^2 × L^2` convergence of bilinear pairings on `𝕋^d`.
* `quad_weak_ineq_ext` (`\eqref{EQ:WeakQ}`): extended weak variational inequality.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Compact-Interval Bounds and Quadratic Taylor Remainder for `P.F` and `P.derivM` -/

section UniformBoundsAndTaylor

private def closedUnitCube (d : ℕ) : Set (Euc d) :=
  {x | ∀ i : Fin d, x i ∈ Icc (0 : ℝ) 1}

private lemma isCompact_closedUnitCube (d : ℕ) : IsCompact (closedUnitCube d) := by
  let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have he : closedUnitCube d = e '' (Set.pi Set.univ fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
    ext x
    simp only [closedUnitCube, mem_ofPred_eq, mem_image, mem_univ_pi]
    constructor
    · intro hx
      refine ⟨fun i ↦ x i, fun i ↦ hx i, ?_⟩
      ext i; simp [e]
    · rintro ⟨f, hf, rfl⟩ i
      simpa [e] using hf i
  rw [he]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

private lemma exists_shift_mem_closedUnitCube {d : ℕ} (x : Euc d) :
    ∃ k : Fin d → ℤ, x + intVec k ∈ closedUnitCube d := by
  refine ⟨fun i ↦ -⌊x i⌋, fun i ↦ ?_⟩
  simp only [PiLp.add_apply, intVec_apply, Int.cast_neg, mem_Icc]
  exact ⟨by linarith [Int.floor_le (x i)], by linarith [Int.lt_floor_add_one (x i)]⟩

private lemma mem_E_of_pos (E : DensityDomain) {s : ℝ} (hs : 0 < s) : s ∈ E.set := by
  cases E
  · exact hs
  · exact hs.le

private def posDensityDomain (d : ℕ) : Set (Euc d × ℝ) :=
  (Set.univ : Set (Euc d)) ×ˢ Ioi 0

private lemma isOpen_posDensityDomain (d : ℕ) : IsOpen (posDensityDomain d) :=
  isOpen_univ.prod isOpen_Ioi

private lemma contDiffOn_F_pos {d : ℕ} (P : QuadraticProblem d) :
    ContDiffOn ℝ ∞ (fun q : Euc d × ℝ ↦ P.F q.1 q.2) (posDensityDomain d) := by
  refine P.hF_cd.mono fun q hq ↦ ?_
  exact ⟨trivial, mem_E_of_pos P.E hq.2⟩

private lemma derivM_eq_fderiv_F {d : ℕ} (P : QuadraticProblem d) {x : Euc d} {s : ℝ}
    (hs : 0 < s) :
    P.derivM x s = fderiv ℝ (fun q : Euc d × ℝ ↦ P.F q.1 q.2) (x, s) (0, 1) := by
  let G : Euc d × ℝ → ℝ := fun q ↦ P.F q.1 q.2
  have hG : ContDiffAt ℝ ∞ G (x, s) :=
    (contDiffOn_F_pos P).contDiffAt ((isOpen_posDensityDomain d).mem_nhds ⟨trivial, hs⟩)
  have hdf := (hG.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ ((x, t) : Euc d × ℝ)) ((0 : Euc d), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  exact (hdf.comp_hasDerivAt s hline).deriv

private lemma derivM_periodic {d : ℕ} (P : QuadraticProblem d) (x : Euc d) (s : ℝ)
    (k : Fin d → ℤ) : P.derivM (x + intVec k) s = P.derivM x s := by
  have heq : P.F (x + intVec k) = P.F x := funext fun t ↦ P.hF_per x t k
  change deriv (P.F (x + intVec k)) s = deriv (P.F x) s
  rw [heq]

private lemma deriv2M_periodic {d : ℕ} (P : QuadraticProblem d) (x : Euc d) (s : ℝ)
    (k : Fin d → ℤ) :
    deriv (fun t ↦ P.derivM (x + intVec k) t) s = deriv (fun t ↦ P.derivM x t) s := by
  have heq : (fun t ↦ P.derivM (x + intVec k) t) = fun t ↦ P.derivM x t :=
    funext fun t ↦ derivM_periodic P x t k
  rw [heq]

private lemma contDiffOn_derivM_pos {d : ℕ} (P : QuadraticProblem d) :
    ContDiffOn ℝ 2 (fun q : Euc d × ℝ ↦ P.derivM q.1 q.2) (posDensityDomain d) := by
  let G : Euc d × ℝ → ℝ := fun q ↦ P.F q.1 q.2
  have hU := isOpen_posDensityDomain d
  have hcd := contDiffOn_F_pos P
  have hfd : ContDiffOn ℝ 2 (fderiv ℝ G) (posDensityDomain d) :=
    (hcd.fderivWithin hU.uniqueDiffOn (m := (2 : ℕ∞)) (by simp)).congr fun q hq ↦
      (fderivWithin_of_isOpen hU hq).symm
  have happ : ContDiffOn ℝ 2 (fun q : Euc d × ℝ ↦ fderiv ℝ G q (0, 1)) (posDensityDomain d) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Euc d), (1 : ℝ))).contDiff.comp_contDiffOn hfd
  refine happ.congr fun ⟨x, s⟩ hq ↦ ?_
  exact derivM_eq_fderiv_F P hq.2

private lemma continuousOn_deriv2M_pos {d : ℕ} (P : QuadraticProblem d) :
    ContinuousOn (fun q : Euc d × ℝ ↦ deriv (fun t ↦ P.derivM q.1 t) q.2)
      (posDensityDomain d) := by
  let G1 : Euc d × ℝ → ℝ := fun q ↦ P.derivM q.1 q.2
  have hU := isOpen_posDensityDomain d
  have hcd := contDiffOn_derivM_pos P
  have hfd : ContinuousOn (fderiv ℝ G1) (posDensityDomain d) :=
    ((hcd.fderivWithin hU.uniqueDiffOn (m := (0 : ℕ∞)) (by simp)).continuousOn).congr
      fun q hq ↦ (fderivWithin_of_isOpen hU hq).symm
  refine ((ContinuousLinearMap.apply ℝ ℝ ((0 : Euc d), (1 : ℝ))).continuous.comp_continuousOn
    hfd).congr fun ⟨x, s⟩ hq ↦ ?_
  have hG1 : ContDiffAt ℝ 2 G1 (x, s) := hcd.contDiffAt (hU.mem_nhds hq)
  have hdf := (hG1.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ ((x, t) : Euc d × ℝ)) ((0 : Euc d), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  exact (hdf.comp_hasDerivAt s hline).deriv

private lemma hasDerivAt_derivM_of_pos {d : ℕ} (P : QuadraticProblem d) (x : Euc d) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (fun t ↦ P.derivM x t) (deriv (fun t ↦ P.derivM x t) s) s := by
  have hU := isOpen_posDensityDomain d
  have hcd : ContDiffAt ℝ 2 (fun q : Euc d × ℝ ↦ P.derivM q.1 q.2) (x, s) :=
    (contDiffOn_derivM_pos P).contDiffAt (hU.mem_nhds ⟨trivial, hs⟩)
  have hdf := (hcd.differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ ((x, t) : Euc d × ℝ)) ((0 : Euc d), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  have hd := hdf.comp_hasDerivAt s hline
  rwa [← hd.deriv] at hd

private lemma exists_bound_periodic_on_Icc {d : ℕ} {f : Euc d → ℝ → ℝ}
    (hf_per : ∀ x s k, f (x + intVec k) s = f x s)
    (hf_cont : ContinuousOn (fun q : Euc d × ℝ ↦ f q.1 q.2) (posDensityDomain d))
    {c₀ M : ℝ} (hc₀ : 0 < c₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : Euc d) (s : ℝ), s ∈ Icc c₀ M → |f x s| ≤ B := by
  let K : Set (Euc d × ℝ) := closedUnitCube d ×ˢ Icc c₀ M
  have hK : IsCompact K := (isCompact_closedUnitCube d).prod isCompact_Icc
  have hK_sub : K ⊆ posDensityDomain d := fun ⟨_, s⟩ hq ↦ ⟨trivial, hc₀.trans_le hq.2.1⟩
  have hbdd : BddAbove ((fun q : Euc d × ℝ ↦ |f q.1 q.2|) '' K) :=
    hK.bddAbove_image ((hf_cont.mono hK_sub).norm.congr fun _ _ ↦ Real.norm_eq_abs _)
  obtain ⟨B₀, hB₀⟩ := hbdd
  refine ⟨max B₀ 0, le_max_right _ _, fun x s hs ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_closedUnitCube x
  have hmem : (x + intVec k, s) ∈ K := ⟨hk, hs⟩
  calc |f x s| = |f (x + intVec k) s| := by rw [hf_per]
    _ ≤ B₀ := hB₀ ⟨(x + intVec k, s), hmem, rfl⟩
    _ ≤ max B₀ 0 := le_max_left _ _

private lemma abs_sub_le_of_hasDerivAt_Icc {φ φ' : ℝ → ℝ} {c₀ M K : ℝ}
    (hd : ∀ ξ ∈ Icc c₀ M, HasDerivAt φ (φ' ξ) ξ)
    (hbd : ∀ ξ ∈ Icc c₀ M, |φ' ξ| ≤ K)
    {s t : ℝ} (hs : s ∈ Icc c₀ M) (ht : t ∈ Icc c₀ M) :
    |φ t - φ s| ≤ K * |t - s| := by
  have helper : ∀ {a b : ℝ}, a ∈ Icc c₀ M → b ∈ Icc c₀ M → a < b →
      |φ b - φ a| ≤ K * (b - a) := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Icc c₀ M := fun ξ hξ ↦ ⟨ha.1.trans hξ.1, hξ.2.trans hb.2⟩
    have hcont : ContinuousOn φ (Icc a b) := fun ξ hξ ↦
      (hd ξ (hsub hξ)).continuousAt.continuousWithinAt
    have hder : ∀ ξ ∈ Ioo a b, HasDerivAt φ (φ' ξ) ξ := fun ξ hξ ↦
      hd ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab hcont hder
    have hdiff : φ b - φ a = φ' ξ * (b - a) := by
      have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      rw [hslope]; field_simp
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right (hbd ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)) (sub_pos.mpr hab).le
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]
    exact helper hs ht hlt
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · rw [abs_sub_comm (φ t) (φ s), abs_sub_comm t s, abs_of_pos (sub_pos.mpr hgt)]
    exact helper ht hs hgt

theorem F_abs_le_and_lipschitz_of_Icc {d : ℕ} (P : QuadraticProblem d)
    {c₀ M : ℝ} (hc₀ : 0 < c₀) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ x : Euc d, ∀ s ∈ Icc c₀ M, |P.F x s| ≤ M₀) ∧
      (∀ x : Euc d, ∀ s ∈ Icc c₀ M, |P.derivM x s| ≤ M₁) ∧
      (∀ x : Euc d, ∀ s ∈ Icc c₀ M, ∀ t ∈ Icc c₀ M,
        |P.F x t - P.F x s| ≤ M₁ * |t - s|) := by
  obtain ⟨M₀, hM₀, hF_bd⟩ := exists_bound_periodic_on_Icc P.hF_per (contDiffOn_F_pos P).continuousOn
    hc₀ (M := M)
  obtain ⟨M₁, hM₁, hD_bd⟩ := exists_bound_periodic_on_Icc (derivM_periodic P)
    (contDiffOn_derivM_pos P).continuousOn hc₀ (M := M)
  refine ⟨M₀, M₁, hM₀, hM₁, hF_bd, hD_bd, fun x s hs t ht ↦ ?_⟩
  refine abs_sub_le_of_hasDerivAt_Icc (fun ξ hξ ↦ ?_) (fun ξ hξ ↦ hD_bd x ξ hξ) hs ht
  exact (P.differentiableAt_F_of_pos x (hc₀.trans_le hξ.1)).hasDerivAt

theorem derivM_abs_le_and_quadratic_taylor_of_Icc {d : ℕ} (P : QuadraticProblem d)
    {c₀ M : ℝ} (hc₀ : 0 < c₀) :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ x : Euc d, ∀ s ∈ Icc c₀ M, |P.derivM x s| ≤ M₁) ∧
      (∀ x : Euc d, ∀ s ∈ Icc c₀ M, ∀ t ∈ Icc c₀ M,
        |P.F x t - P.F x s - (t - s) * P.derivM x s| ≤ M₂ * (t - s) ^ 2) := by
  obtain ⟨M₁, hM₁, hD_bd⟩ := exists_bound_periodic_on_Icc (derivM_periodic P)
    (contDiffOn_derivM_pos P).continuousOn hc₀ (M := M)
  obtain ⟨M₂, hM₂, hD2_bd⟩ := exists_bound_periodic_on_Icc
    (f := fun x s ↦ deriv (fun t ↦ P.derivM x t) s) (deriv2M_periodic P)
    (continuousOn_deriv2M_pos P) hc₀ (M := M)
  refine ⟨M₁, M₂, hM₁, hM₂, hD_bd, fun x s hs t ht ↦ ?_⟩
  let φ : ℝ → ℝ := fun ξ ↦ P.F x ξ - P.F x s - (ξ - s) * P.derivM x s
  let φ' : ℝ → ℝ := fun ξ ↦ P.derivM x ξ - P.derivM x s
  have hlip : ∀ ξ ∈ Icc c₀ M, |φ' ξ| ≤ M₂ * |ξ - s| := fun ξ hξ ↦
    abs_sub_le_of_hasDerivAt_Icc
      (fun ζ hζ ↦ hasDerivAt_derivM_of_pos P x (hc₀.trans_le hζ.1))
      (fun ζ hζ ↦ hD2_bd x ζ hζ) hs hξ
  have hhd : ∀ ξ ∈ Icc c₀ M, HasDerivAt φ (φ' ξ) ξ := fun ξ hξ ↦ by
    have hdF := (P.differentiableAt_F_of_pos x (hc₀.trans_le hξ.1)).hasDerivAt
    have hdlin : HasDerivAt (fun ξ ↦ (ξ - s) * P.derivM x s) (P.derivM x s) ξ := by
      convert ((hasDerivAt_id ξ).sub_const s).mul_const (P.derivM x s) using 1 <;> simp
    exact (hdF.sub_const (P.F x s)).sub hdlin
  have hφs : φ s = 0 := by simp [φ]
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · have hsub : Icc s t ⊆ Icc c₀ M := fun ξ hξ ↦ ⟨hs.1.trans hξ.1, hξ.2.trans ht.2⟩
    have hbd : ∀ ξ ∈ Icc s t, |φ' ξ| ≤ M₂ * |t - s| := fun ξ hξ ↦ by
      refine (hlip ξ (hsub hξ)).trans (mul_le_mul_of_nonneg_left ?_ hM₂)
      rw [abs_of_nonneg (sub_nonneg.mpr hξ.1), abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      exact sub_le_sub_right hξ.2 s
    have hmvt := abs_sub_le_of_hasDerivAt_Icc
      (fun ξ hξ ↦ hhd ξ (hsub hξ)) hbd (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
    rw [hφs, sub_zero, mul_assoc, ← sq, sq_abs] at hmvt
    exact hmvt
  · simp [sub_self]
  · have hsub : Icc t s ⊆ Icc c₀ M := fun ξ hξ ↦ ⟨ht.1.trans hξ.1, hξ.2.trans hs.2⟩
    have hbd : ∀ ξ ∈ Icc t s, |φ' ξ| ≤ M₂ * |t - s| := fun ξ hξ ↦ by
      refine (hlip ξ (hsub hξ)).trans (mul_le_mul_of_nonneg_left ?_ hM₂)
      rw [abs_sub_comm ξ s, abs_sub_comm t s,
        abs_of_nonneg (sub_nonneg.mpr hξ.2), abs_of_nonneg (sub_nonneg.mpr hgt.le)]
      exact sub_le_sub_left hξ.1 s
    have hmvt := abs_sub_le_of_hasDerivAt_Icc
      (fun ξ hξ ↦ hhd ξ (hsub hξ)) hbd (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le)
    rw [abs_sub_comm (φ s) (φ t), hφs, sub_zero, abs_sub_comm s t, mul_assoc, ← sq, sq_abs] at hmvt
    exact hmvt

theorem memLp_F_of_mem_Icc {d : ℕ} (P : QuadraticProblem d) {c₀ M : ℝ} (hc₀ : 0 < c₀)
    {f : Euc d → ℝ} (hf : AEMeasurable f (torusMeasure d))
    (hf_mem : ∀ᵐ x ∂torusMeasure d, f x ∈ Icc c₀ M) :
    MemLp (fun x ↦ P.F x (f x)) ∞ (torusMeasure d) := by
  obtain ⟨M₀, _, hM₀, _, hF_bd, _, _⟩ := F_abs_le_and_lipschitz_of_Icc P hc₀ (M := M)
  have hsm : AEStronglyMeasurable (fun x ↦ P.F x (f x)) (torusMeasure d) :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posDensityDomain d)
      (contDiffOn_F_pos P).continuousOn (measurable_id.aemeasurable.prodMk hf)
      (hf_mem.mono fun x hx ↦ ⟨trivial, hc₀.trans_le hx.1⟩)
  refine MemLp.of_bound hsm M₀ ?_
  filter_upwards [hf_mem] with x hx
  rw [Real.norm_eq_abs]
  exact hF_bd x _ hx

theorem memLp_derivM_of_mem_Icc {d : ℕ} (P : QuadraticProblem d) {c₀ M : ℝ} (hc₀ : 0 < c₀)
    {f : Euc d → ℝ} (hf : AEMeasurable f (torusMeasure d))
    (hf_mem : ∀ᵐ x ∂torusMeasure d, f x ∈ Icc c₀ M) :
    MemLp (fun x ↦ P.derivM x (f x)) ∞ (torusMeasure d) := by
  obtain ⟨_, M₁, _, hM₁, _, hD_bd, _⟩ := F_abs_le_and_lipschitz_of_Icc P hc₀ (M := M)
  have hsm : AEStronglyMeasurable (fun x ↦ P.derivM x (f x)) (torusMeasure d) :=
    aestronglyMeasurable_comp_continuousOn_open (isOpen_posDensityDomain d)
      (contDiffOn_derivM_pos P).continuousOn (measurable_id.aemeasurable.prodMk hf)
      (hf_mem.mono fun x hx ↦ ⟨trivial, hc₀.trans_le hx.1⟩)
  refine MemLp.of_bound hsm M₁ ?_
  filter_upwards [hf_mem] with x hx
  rw [Real.norm_eq_abs]
  exact hD_bd x _ hx

end UniformBoundsAndTaylor

/-! ### 2. `L^∞` / `L^2` Helpers, Bilinear Convergence, and `\eqref{EQ:WeakQ}` -/

section MollifierAndWeakIneqExt

theorem ae_norm_le_eLpNorm_top {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : Euc d → F} (hf : MemLp f ∞ (torusMeasure d)) :
    ∀ᵐ x ∂torusMeasure d, ‖f x‖ ≤ (eLpNorm f ∞ (torusMeasure d)).toReal := by
  have hlt : eLpNorm f ∞ (torusMeasure d) ≠ ⊤ := hf.eLpNorm_lt_top.ne
  have heq : eLpNorm f ∞ (torusMeasure d) = eLpNormEssSup f (torusMeasure d) := by
    rw [eLpNorm_exponent_top]
    exact hf.aestronglyMeasurable
  rw [heq] at hlt ⊢
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := torusMeasure d)] with x hx
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_iff_le_toReal hlt).mp hx

theorem memPeriodicW2p_mono_exponent {d : ℕ} {p₁ p₂ : ℝ≥0∞} (hp : p₂ ≤ p₁)
    {u : Euc d → ℝ} (hu : MemPeriodicW2p p₁ u) : MemPeriodicW2p p₂ u :=
  memPeriodicW2p_mk (hu.memPeriodicW1p.mono_exponent hp) (hu.memLp_grad.mono_exponent hp)
    (hu.memLp_hessian.mono_exponent hp) hu.hasPeriodicWeakHessian

theorem memLp_of_le_top {d : ℕ} {F : Type*} [NormedAddCommGroup F] {f : Euc d → F}
    {p : ℝ≥0∞} (hf : MemLp f ∞ (torusMeasure d)) : MemLp f p (torusMeasure d) :=
  hf.mono_exponent le_top

/-- `L^2 × L^2` continuity of bilinear pairings on `𝕋^d`. -/
theorem tendsto_integral_bilin_of_L2 {d : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ)
    {f : ℕ → Euc d → E₁} {f₀ : Euc d → E₁} {g : ℕ → Euc d → E₂} {g₀ : Euc d → E₂}
    (hf : ∀ k, MemLp (f k) 2 (torusMeasure d)) (hf₀ : MemLp f₀ 2 (torusMeasure d))
    (hg : ∀ k, MemLp (g k) 2 (torusMeasure d)) (hg₀ : MemLp g₀ 2 (torusMeasure d))
    (htf : Tendsto (fun k ↦ (eLpNorm (fun x ↦ f k x - f₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0))
    (htg : Tendsto (fun k ↦ (eLpNorm (fun x ↦ g k x - g₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in unitCube d, B (f k x) (g k x)) atTop
      (𝓝 (∫ x in unitCube d, B (f₀ x) (g₀ x))) := by
  have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hlim1 : Tendsto (fun k ↦ ‖B‖ *
      (eLpNorm (fun x ↦ f k x - f₀ x) 2 (torusMeasure d)).toReal *
      ((eLpNorm (fun x ↦ g k x - g₀ x) 2 (torusMeasure d)).toReal +
        (eLpNorm g₀ 2 (torusMeasure d)).toReal)) atTop (𝓝 0) := by
    have h1 := ((htf.const_mul ‖B‖).mul (htg.add_const (eLpNorm g₀ 2 (torusMeasure d)).toReal))
    simpa only [mul_zero, zero_mul] using h1
  have hlim2 : Tendsto (fun k ↦ ‖B‖ * (eLpNorm f₀ 2 (torusMeasure d)).toReal *
      (eLpNorm (fun x ↦ g k x - g₀ x) 2 (torusMeasure d)).toReal) atTop (𝓝 0) := by
    simpa only [mul_zero] using htg.const_mul (‖B‖ * (eLpNorm f₀ 2 (torusMeasure d)).toReal)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (by simpa only [add_zero] using hlim1.add hlim2))
  rw [Real.norm_eq_abs]
  have hf_k' : MemLp (f k) (ENNReal.ofReal 2) (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hf k
  have hf0' : MemLp f₀ (ENNReal.ofReal 2) (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hf₀
  have hg_k' : MemLp (g k) (ENNReal.ofReal 2) (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hg k
  have hg0' : MemLp g₀ (ENNReal.ofReal 2) (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hg₀
  have hbd := integral_diff_bilin_le B h22 hf_k' hf0' hg_k' hg0'
  simp only [ENNReal.ofReal_ofNat] at hbd
  have htri : (eLpNorm (g k) 2 (torusMeasure d)).toReal ≤
      (eLpNorm (fun x ↦ g k x - g₀ x) 2 (torusMeasure d)).toReal +
        (eLpNorm g₀ 2 (torusMeasure d)).toReal :=
    eLpNorm_toReal_tri_le (by norm_num) (hg k) hg₀
  exact hbd.trans (add_le_add
    (mul_le_mul_of_nonneg_left htri (mul_nonneg (norm_nonneg B) ENNReal.toReal_nonneg)) le_rfl)

theorem tendsto_eLpNorm_two_add {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {a : ℕ → Euc d → E} {a₀ : Euc d → E} {b : ℕ → Euc d → E} {b₀ : Euc d → E}
    (ha : ∀ k, MemLp (fun x ↦ a k x - a₀ x) 2 (torusMeasure d))
    (hb : ∀ k, MemLp (fun x ↦ b k x - b₀ x) 2 (torusMeasure d))
    (hta : Tendsto (fun k ↦ (eLpNorm (fun x ↦ a k x - a₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0))
    (htb : Tendsto (fun k ↦ (eLpNorm (fun x ↦ b k x - b₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ (eLpNorm (fun x ↦ (a k x + b k x) - (a₀ x + b₀ x)) 2
      (torusMeasure d)).toReal) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
    (by simpa only [add_zero] using hta.add htb)
  have heq : (fun x ↦ (a k x + b k x) - (a₀ x + b₀ x)) =
      fun x ↦ (a k x - a₀ x) + (b k x - b₀ x) := funext fun x ↦ by abel
  rw [heq]
  exact eLpNorm_toReal_add_le (by norm_num) (ha k) (hb k)

theorem tendsto_eLpNorm_two_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {a : ℕ → Euc d → E} {a₀ : Euc d → E} {b : ℕ → Euc d → E} {b₀ : Euc d → E}
    (ha : ∀ k, MemLp (fun x ↦ a k x - a₀ x) 2 (torusMeasure d))
    (hb : ∀ k, MemLp (fun x ↦ b k x - b₀ x) 2 (torusMeasure d))
    (hta : Tendsto (fun k ↦ (eLpNorm (fun x ↦ a k x - a₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0))
    (htb : Tendsto (fun k ↦ (eLpNorm (fun x ↦ b k x - b₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ (eLpNorm (fun x ↦ (a k x - b k x) - (a₀ x - b₀ x)) 2
      (torusMeasure d)).toReal) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
    (by simpa only [add_zero] using hta.add htb)
  have heq : (fun x ↦ (a k x - b k x) - (a₀ x - b₀ x)) =
      fun x ↦ (a k x - a₀ x) + (-(fun x ↦ b k x - b₀ x)) x := funext fun x ↦ by
    dsimp only [Pi.neg_apply]; abel
  rw [heq]
  have hr := eLpNorm_toReal_add_le (by norm_num) (ha k) (hb k).neg
  rwa [eLpNorm_neg] at hr

theorem tendsto_eLpNorm_two_const {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : Euc d → E) :
    Tendsto (fun _ : ℕ ↦ (eLpNorm (fun x ↦ f x - f x) 2 (torusMeasure d)).toReal) atTop (𝓝 0) := by
  rw [show (fun x ↦ f x - f x) = 0 from funext fun _ ↦ sub_self _]
  simp

theorem eLpNorm_toReal_ae_norm_mul_le {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : Euc d → E} {h : Euc d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : AEStronglyMeasurable g (torusMeasure d)) (hh : MemLp h 2 (torusMeasure d))
    (hae : ∀ᵐ x ∂torusMeasure d, ‖g x‖ ≤ M * |h x|) :
    (eLpNorm g 2 (torusMeasure d)).toReal ≤ M * (eLpNorm h 2 (torusMeasure d)).toReal := by
  have hle : eLpNorm g 2 (torusMeasure d) ≤
      eLpNorm (fun x ↦ M * ‖h x‖) 2 (torusMeasure d) := by
    refine eLpNorm_mono_eNorm_ae hg (hae.mono fun x hx ↦ ?_)
    rw [← ofReal_norm, ← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg (h x)))]
    refine ENNReal.ofReal_le_ofReal ?_
    rwa [← Real.norm_eq_abs (h x)] at hx
  have hsm : eLpNorm (fun x ↦ M * ‖h x‖) 2 (torusMeasure d) =
      ENNReal.ofReal M * eLpNorm h 2 (torusMeasure d) := by
    change eLpNorm (M • fun x ↦ ‖h x‖) 2 (torusMeasure d) = _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM,
      eLpNorm_norm h hh.aestronglyMeasurable]
  have htop : eLpNorm (fun x ↦ M * ‖h x‖) 2 (torusMeasure d) ≠ ⊤ := by
    rw [hsm]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.eLpNorm_lt_top.ne
  have hr := ENNReal.toReal_mono htop hle
  rwa [hsm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hr

theorem periodicMollify_norm_le_of_eLpNorm_top' {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {δ : ℝ} (hδ : 0 < δ) {f : Euc d → F} {C : ℝ} (hC : 0 ≤ C)
    (hf : Integrable f (torusMeasure d))
    (hbd : eLpNorm f (∞ : ℝ≥0∞) (torusMeasure d) ≤ ENNReal.ofReal C) (x : Euc d) :
    ‖periodicMollify δ hδ f x‖ ≤ C := by
  have hmem : MemLp f (∞ : ℝ≥0∞) (torusMeasure d) :=
    memLp_iff.mpr (hbd.trans_lt ENNReal.ofReal_lt_top)
  have hm_top := (eLpNorm_periodicMollify_le (le_top : (1 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞)) hδ hmem).trans hbd
  have hcd := isPeriodicContDiff_periodicMollify hδ hf
  have hc : Continuous (periodicMollify δ hδ f) := hcd.1.continuous
  have hp : IsUnitPeriodic (periodicMollify δ hδ f) := hcd.2
  have hae : ∀ᵐ y ∂torusMeasure d, ‖periodicMollify δ hδ f y‖ ≤ C := by
    have hae_ess : ∀ᵐ y ∂torusMeasure d,
        ‖periodicMollify δ hδ f y‖ₑ ≤ eLpNormEssSup (periodicMollify δ hδ f) (torusMeasure d) :=
      ae_le_eLpNormEssSup
    rw [← eLpNorm_exponent_top hc.aestronglyMeasurable] at hae_ess
    filter_upwards [hae_ess] with y hy
    have h1 := hy.trans hm_top
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hC] at h1
  by_contra hlt
  push Not at hlt
  let g := periodicMollify δ hδ f
  let k : Fin d → ℤ := fun i ↦ ⌊x i + 1 / 2⌋
  let x₀ : Euc d := x + intVec (-k)
  have hU_open : IsOpen {y : Euc d | C < ‖g y‖} := isOpen_lt continuous_const hc.norm
  have hx₀_mem : x₀ ∈ {y : Euc d | C < ‖g y‖} := by
    change C < ‖g x₀‖; dsimp only [x₀, g]; rw [hp x (-k)]; exact hlt
  have hx₀_cl : x₀ ∈ closure (unitCube d) := by
    rw [closure_unitCube]
    intro i
    change x i + (-k i : ℤ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    have hfl := Int.floor_le (x i + 1 / 2)
    have hltf := Int.lt_floor_add_one (x i + 1 / 2)
    push_cast [k]
    constructor <;> linarith
  obtain ⟨y, hyU, hyQ⟩ := mem_closure_iff.mp hx₀_cl _ hU_open hx₀_mem
  have hpos : 0 < volume ({y : Euc d | C < ‖g y‖} ∩ unitCube d) :=
    (hU_open.inter (isOpen_unitCube d)).measure_pos volume ⟨y, hyU, hyQ⟩
  have hzero : volume ({y : Euc d | C < ‖g y‖} ∩ unitCube d) = 0 := by
    have hae' : ∀ᵐ z ∂(volume.restrict (unitCube d)), ¬ (C < ‖g z‖) := by
      rw [← torusMeasure_eq]
      filter_upwards [hae] with z hz
      exact not_lt.mpr hz
    rw [ae_restrict_iff' (measurableSet_unitCube d)] at hae'
    have hsub : {y : Euc d | C < ‖g y‖} ∩ unitCube d ⊆
        {z : Euc d | ¬ (z ∈ unitCube d → ¬ (C < ‖g z‖))} := by
      intro z hz hzn; exact hzn hz.2 hz.1
    exact measure_mono_null hsub hae'
  exact hpos.ne' hzero

private lemma tendsto_laplacian_mollify_L2 {d : ℕ} {v : Euc d → ℝ} (hv : MemPeriodicW2p 2 v) :
    Tendsto (fun k : ℕ ↦ (eLpNorm (fun x ↦ Δ (periodicMollify (1 / ((k : ℝ) + 2))
      (by positivity) v) x - periodicWeakLaplacian v x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0) := by
  have ht_W2 := tendsto_periodicMollify_W2p (by norm_num) (by simp) hv
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
    (by simpa only [mul_zero] using ht_W2.const_mul (d : ℝ))
  have hvk_cd : IsPeriodicContDiff 2 (periodicMollify (1 / ((k : ℝ) + 2)) (by positivity) v) :=
    (isPeriodicContDiff_periodicMollify (by positivity)
      hv.memPeriodicW1p.hasPeriodicWeakGrad.integrable).of_le (by simp)
  have hvk_W2 : MemPeriodicW2p 2 (periodicMollify (1 / ((k : ℝ) + 2)) (by positivity) v) :=
    hvk_cd.memPeriodicW2p
  have hae : (fun x ↦ Δ (periodicMollify (1 / ((k : ℝ) + 2)) (by positivity) v) x -
      periodicWeakLaplacian v x) =ᵐ[torusMeasure d]
      periodicWeakLaplacian
        (fun x ↦ periodicMollify (1 / ((k : ℝ) + 2)) (by positivity) v x - v x) :=
    (Filter.EventuallyEq.sub (isPeriodicContDiff_periodicWeakLaplacian_ae_eq hvk_cd).symm
      EventuallyEq.rfl).trans (periodicWeakLaplacian_sub_ae_eq hvk_W2 hv).symm
  rw [eLpNorm_congr_ae hae]
  refine (eLpNorm_periodicWeakLaplacian_le_hessian (by norm_num) (hvk_W2.sub hv)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
  rw [periodicW2pNorm_def]
  exact le_add_of_nonneg_left (periodicW1pNorm_nonneg d 2 _)

theorem isPer_smul_vec {d : ℕ} {n : WithTop ℕ∞} {c : Euc d → ℝ} {g : Euc d → Euc d}
    (hc : IsPeriodicContDiff n c) (hg : IsPeriodicContDiff n g) :
    IsPeriodicContDiff n (fun x ↦ c x • g x) :=
  ⟨hc.1.smul hg.1, fun x k ↦ by dsimp only; rw [hc.2 x k, hg.2 x k]⟩

theorem isPer_laplacian_of_two {d : ℕ} {f : Euc d → ℝ}
    (hf : IsPeriodicContDiff 2 f) : IsPeriodicContDiff 0 (Δ f) :=
  (show IsPeriodicContDiff ((0 : WithTop ℕ∞) + 2) f by simpa using hf).laplacian_periodic

theorem memLp_inner_periodicContDiff {d : ℕ} {F g : Euc d → Euc d}
    (hF : IsPeriodicContDiff 0 F) (hg : MemLp g 2 (torusMeasure d)) :
    MemLp (fun x ↦ ⟪F x, g x⟫_ℝ) 2 (torusMeasure d) := by
  obtain ⟨MF, _, hMF⟩ := hF.bounded
  have hMF0 : 0 ≤ MF := (norm_nonneg (F 0)).trans (hMF 0)
  have hsm : AEStronglyMeasurable (fun x ↦ ⟪F x, g x⟫_ℝ) (torusMeasure d) :=
    continuous_inner.comp_aestronglyMeasurable
      (hF.1.continuous.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine (hg.norm.const_mul MF).mono hsm (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hMF0 (norm_nonneg _))]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hMF x) (norm_nonneg _))

theorem memLp_inner_right_periodicContDiff {d : ℕ} {f g : Euc d → Euc d}
    (hf : MemLp f 2 (torusMeasure d)) (hg : IsPeriodicContDiff 0 g) :
    MemLp (fun x ↦ ⟪f x, g x⟫_ℝ) 2 (torusMeasure d) := by
  simpa only [real_inner_comm] using memLp_inner_periodicContDiff hg hf

theorem memLp_norm_sq_div_two {d : ℕ} {g : Euc d → Euc d} (hg : MemLp g ∞ (torusMeasure d)) :
    MemLp (fun x ↦ ‖g x‖ ^ 2 / 2) 2 (torusMeasure d) := by
  let M := (eLpNorm g ∞ (torusMeasure d)).toReal
  have hsm : AEStronglyMeasurable (fun x ↦ (1 / 2 : ℝ) • ‖g x‖ ^ 2) (torusMeasure d) :=
    (hg.aestronglyMeasurable.norm.pow 2).const_smul (1 / 2 : ℝ)
  have hsm' : AEStronglyMeasurable (fun x ↦ ‖g x‖ ^ 2 / 2) (torusMeasure d) := by
    convert hsm using 1
    funext x
    rw [smul_eq_mul]
    ring
  refine MemLp.of_bound hsm' (M ^ 2 / 2) ?_
  filter_upwards [ae_norm_le_eLpNorm_top hg] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by norm_num)

theorem integrable_inner_L2 {d : ℕ} {f g : Euc d → Euc d}
    (hf : MemLp f 2 (torusMeasure d)) (hg : MemLp g 2 (torusMeasure d)) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) (torusMeasure d) := by
  have h22 : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hf
  have hg' : MemLp g (ENNReal.ofReal 2) (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hg
  exact integrable_bilin_of_holder (innerSL ℝ) h22 hf' hg'

private lemma spatialDiv_add_of_diff {d : ℕ} {f g : Euc d → Euc d}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : Euc d) :
    spatialDiv (fun y ↦ f y + g y) x = spatialDiv f x + spatialDiv g x := by
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have df : DifferentiableAt ℝ (fun y ↦ f y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt).comp x (hf x)
  have dg : DifferentiableAt ℝ (fun y ↦ g y i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).differentiableAt).comp x (hg x)
  exact partialDeriv_add i df dg

/-- **Extended weak variational inequality (`\eqref{EQ:WeakQ}`)**: valid for all
`(η, v) ∈ W^{1,∞}(𝕋^d) × W^{2,∞}(𝕋^d)` with `essinf η > 0`. -/
theorem quad_weak_ineq_ext {d : ℕ} {P : QuadraticProblem d} {m_t u_t η v : Euc d → ℝ}
    (hweak : IsQuadraticWeakSol P 2 2 m_t u_t)
    (hη : MemPeriodicW1p ∞ η) (hη_pos : Assump2_2 η) (hv : MemPeriodicW2p ∞ v) :
    0 ≤ ∫ x in unitCube d,
      ((η x - m_t x) * (-v x + P.a x * periodicWeakLaplacian v x +
          ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ - ⟪P.b x, periodicWeakGrad v x⟫_ℝ -
          ‖periodicWeakGrad v x‖ ^ 2 / 2 + P.F x (η x)) +
        ((v x - u_t x) * (η x - 1) +
          ⟪periodicWeakGrad v x - periodicWeakGrad u_t x,
            P.a x • periodicWeakGrad η x + η x • periodicWeakGrad v x + η x • P.b x⟫_ℝ)) := by
  obtain ⟨c₀, hc₀, hc₀_ae⟩ := hη_pos
  have hm_t2 : MemLp m_t 2 (torusMeasure d) := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.1
  have hu_tW12 : MemPeriodicW1p 2 u_t := by
    simpa only [ENNReal.ofReal_ofNat] using hweak.2.1
  have hη2 : MemPeriodicW1p 2 η := hη.mono_exponent le_top
  have hv2 : MemPeriodicW2p 2 v := memPeriodicW2p_mono_exponent le_top hv
  let Mη : ℝ := max c₀ (eLpNorm η ∞ (torusMeasure d)).toReal
  let M_hi : ℝ := 2 * Mη - c₀
  have hc₀Mη : c₀ ≤ Mη := le_max_left _ _
  have hMη_hi : Mη ≤ M_hi := by dsimp only [M_hi]; linarith
  have hη_Icc : ∀ᵐ x ∂torusMeasure d, η x ∈ Icc c₀ M_hi := by
    filter_upwards [hc₀_ae, ae_norm_le_eLpNorm_top hη.memLp] with x hx1 hx2
    have hxM : η x ≤ Mη := ((le_abs_self (η x)).trans (Real.norm_eq_abs _ ▸ hx2)).trans
      (le_max_right _ _)
    exact ⟨hx1, hxM.trans hMη_hi⟩
  let MDv : ℝ := (eLpNorm (periodicWeakGrad v) ∞ (torusMeasure d)).toReal
  have hMDv : 0 ≤ MDv := ENNReal.toReal_nonneg
  have hDv_ae : ∀ᵐ x ∂torusMeasure d, ‖periodicWeakGrad v x‖ ≤ MDv :=
    ae_norm_le_eLpNorm_top hv.memLp_grad
  obtain ⟨M₀, M₁, _, hM₁, _, _, hF_lip⟩ := F_abs_le_and_lipschitz_of_Icc P hc₀ (M := M_hi)
  let δk : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hδ : ∀ k : ℕ, 0 < δk k := fun k ↦ by positivity
  let ηsub : Euc d → ℝ := fun y ↦ η y - Mη
  have hηsub_W12 : MemPeriodicW1p 2 ηsub := hη2.sub (memPeriodicW1p_const 2 Mη)
  have hηsub_top : eLpNorm ηsub ∞ (torusMeasure d) ≤ ENNReal.ofReal (Mη - c₀) := by
    have hdiff_ae : ∀ᵐ y ∂torusMeasure d, ‖ηsub y‖ ≤ Mη - c₀ := by
      filter_upwards [hc₀_ae, ae_norm_le_eLpNorm_top hη.memLp] with y hy1 hy2
      have hyM : η y ≤ Mη := ((le_abs_self (η y)).trans (Real.norm_eq_abs _ ▸ hy2)).trans
        (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by dsimp only [ηsub]; linarith, by dsimp only [ηsub]; linarith⟩
    simpa using eLpNorm_le_of_ae_bound hηsub_W12.memLp.aestronglyMeasurable hdiff_ae
  let ηk : ℕ → Euc d → ℝ := fun k x ↦ Mη + periodicMollify (δk k) (hδ k) ηsub x
  let vk : ℕ → Euc d → ℝ := fun k ↦ periodicMollify (δk k) (hδ k) v
  have h1_top : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h2_top : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hηk_cd : ∀ k, IsPeriodicContDiff ∞ (ηk k) := fun k ↦
    IsPeriodicContDiff.add ⟨contDiff_const, IsUnitPeriodic.const Mη⟩
      (isPeriodicContDiff_periodicMollify (hδ k) hηsub_W12.hasPeriodicWeakGrad.integrable)
  have hvk_cd : ∀ k, IsPeriodicContDiff ∞ (vk k) := fun k ↦
    isPeriodicContDiff_periodicMollify (hδ k) hv.memPeriodicW1p.hasPeriodicWeakGrad.integrable
  have hηk_Icc : ∀ k x, ηk k x ∈ Icc c₀ M_hi := fun k x ↦ by
    have hbd := periodicMollify_norm_le_of_eLpNorm_top (hδ k) (sub_nonneg.mpr hc₀Mη)
      hηsub_W12.hasPeriodicWeakGrad.integrable hηsub_top x
    rw [abs_le] at hbd
    dsimp only [ηk, M_hi]
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  have hDvk_le : ∀ k x, ‖∇ (vk k) x‖ ≤ MDv := fun k x ↦ by
    rw [gradient_periodicMollify_eq (hδ k) hv.memPeriodicW1p.hasPeriodicWeakGrad]
    have hv_top : eLpNorm (periodicWeakGrad v) ∞ (torusMeasure d) ≤ ENNReal.ofReal MDv :=
      (ENNReal.ofReal_toReal hv.memLp_grad.eLpNorm_lt_top.ne).ge
    exact periodicMollify_norm_le_of_eLpNorm_top' (hδ k) hMDv
      hv.memPeriodicW1p.hasPeriodicWeakGrad.integrable_grad hv_top x
  have ha1 : IsPeriodicContDiff 1 P.a := P.ha.of_le (by simp)
  have ha0 : IsPeriodicContDiff 0 P.a := P.ha.of_le bot_le
  have hDa0 : IsPeriodicContDiff 0 (∇ P.a) := ha1.gradient_of_one
  have hb0 : IsPeriodicContDiff 0 P.b := P.hb.of_le bot_le
  let A : ℕ → Euc d → ℝ := fun k x ↦ ηk k x - m_t x
  let A₀ : Euc d → ℝ := fun x ↦ η x - m_t x
  let B : ℕ → Euc d → ℝ := fun k x ↦ -vk k x + P.a x * Δ (vk k) x + ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ -
    ⟪P.b x, ∇ (vk k) x⟫_ℝ - ‖∇ (vk k) x‖ ^ 2 / 2 + P.F x (ηk k x)
  let B₀ : Euc d → ℝ := fun x ↦ -v x + P.a x * periodicWeakLaplacian v x +
    ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ - ⟪P.b x, periodicWeakGrad v x⟫_ℝ -
    ‖periodicWeakGrad v x‖ ^ 2 / 2 + P.F x (η x)
  let C : ℕ → Euc d → ℝ := fun k x ↦ vk k x - u_t x
  let C₀ : Euc d → ℝ := fun x ↦ v x - u_t x
  let D : ℕ → Euc d → ℝ := fun k x ↦ ηk k x - 1
  let D₀ : Euc d → ℝ := fun x ↦ η x - 1
  let E : ℕ → Euc d → Euc d := fun k x ↦ ∇ (vk k) x - periodicWeakGrad u_t x
  let E₀ : Euc d → Euc d := fun x ↦ periodicWeakGrad v x - periodicWeakGrad u_t x
  let H : ℕ → Euc d → Euc d := fun k x ↦ P.a x • ∇ (ηk k) x + ηk k x • ∇ (vk k) x +
    ηk k x • P.b x
  let H₀ : Euc d → Euc d := fun x ↦ P.a x • periodicWeakGrad η x +
    η x • periodicWeakGrad v x + η x • P.b x
  have hwk_rew : ∀ k : ℕ, 0 ≤ ∫ x in unitCube d,
      (A k x * B k x + C k x * D k x + ⟪E k x, H k x⟫_ℝ) := by
    intro k
    have hsmooth := hweak.2.2.2 (ηk k) (vk k) (hηk_cd k)
      (fun x ↦ mem_E_of_pos P.E (hc₀.trans_le (hηk_Icc k x).1)) (hvk_cd k)
    have hG_cd : IsPeriodicContDiff 1 (H k) := by
      have h1 : IsPeriodicContDiff 1 (fun y ↦ P.a y • ∇ (ηk k) y) :=
        isPer_smul_vec ha1 ((hηk_cd k).of_le h2_top |>.gradient_periodic)
      have h2 : IsPeriodicContDiff 1 (fun y ↦ ηk k y • ∇ (vk k) y) :=
        isPer_smul_vec ((hηk_cd k).of_le h1_top) ((hvk_cd k).of_le h2_top |>.gradient_periodic)
      have h3 : IsPeriodicContDiff 1 (fun y ↦ ηk k y • P.b y) :=
        isPer_smul_vec ((hηk_cd k).of_le h1_top) P.hb
      exact (h1.add h2).add h3
    have hC_W12 : HasPeriodicWeakGrad (C k) (E k) := by
      have hvk_W12 := ((hvk_cd k).of_le h1_top).memPeriodicW1p 2
      refine (hvk_W12.hasPeriodicWeakGrad.sub hu_tW12.hasPeriodicWeakGrad).congr_ae .rfl ?_
      filter_upwards [((hvk_cd k).of_le h1_top).hasPeriodicWeakGrad.periodicWeakGrad_ae_eq]
        with x hx
      dsimp only [E, Pi.sub_apply]; rw [hx]
    have hibp := hC_W12.integral_inner_eq_neg_mul_spatialDiv hG_cd
    have hdiv_G : ∀ x : Euc d, spatialDiv (H k) x =
        spatialDiv (fun y ↦ P.a y • ∇ (ηk k) y) x +
        spatialDiv (fun y ↦ ηk k y • P.b y) x +
        spatialDiv (fun y ↦ ηk k y • ∇ (vk k) y) x := fun x ↦ by
      have hd1 := (isPer_smul_vec ha1
        ((hηk_cd k).of_le h2_top |>.gradient_periodic)).1.differentiable one_ne_zero
      have hd2 := (isPer_smul_vec ((hηk_cd k).of_le h1_top)
        ((hvk_cd k).of_le h2_top |>.gradient_periodic)).1.differentiable one_ne_zero
      have hd3 := (isPer_smul_vec ((hηk_cd k).of_le h1_top) P.hb).1.differentiable one_ne_zero
      have hd12 : Differentiable ℝ (fun y ↦ P.a y • ∇ (ηk k) y + ηk k y • ∇ (vk k) y) :=
        hd1.add hd2
      have hs1 := spatialDiv_add_of_diff hd12 hd3 x
      have hs2 := spatialDiv_add_of_diff hd1 hd2 x
      change spatialDiv (fun y ↦ (P.a y • ∇ (ηk k) y + ηk k y • ∇ (vk k) y) +
        ηk k y • P.b y) x = _
      rw [hs1, hs2]; ring
    have hdiv_a : ∀ x : Euc d, spatialDiv (fun y ↦ P.a y • ∇ (vk k) y) x =
        P.a x * Δ (vk k) x + ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ := fun x ↦ by
      rw [spatialDiv_smul_eq (ha1.1.differentiable one_ne_zero)
        (((hvk_cd k).of_le h2_top |>.gradient_periodic).1.differentiable one_ne_zero),
        spatialDiv_gradient_eq_laplacian ((hvk_cd k).1.of_le h2_top), add_comm]
    have hFk_int : Integrable (fun x ↦ P.F x (ηk k x)) (torusMeasure d) :=
      (memLp_of_le_top (p := 2) (memLp_F_of_mem_Icc P hc₀
        ((hηk_cd k).1.continuous.measurable.aemeasurable)
        (ae_of_all _ (hηk_Icc k)))).integrable one_le_two
    have hA_mem : MemLp (A k) 2 (torusMeasure d) :=
      (((hηk_cd k).of_le bot_le).memLp 2).sub hm_t2
    have hB_mem : MemLp (B k) 2 (torusMeasure d) := by
      have hv_2 := ((hvk_cd k).of_le bot_le).memLp 2
      have hlap_2 := (isPer_laplacian_of_two ((hvk_cd k).of_le h2_top)).memLp 2
      have hDv_0 := ((hvk_cd k).of_le h1_top).gradient_of_one
      have ha_l := memLp_periodicContDiff_smul ha0 hlap_2
      have h1 := hv_2.neg.add ha_l
      have h2 : MemLp (fun x ↦ ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ) 2 (torusMeasure d) :=
        (hDa0.inner hDv_0).memLp 2
      have h3 : MemLp (fun x ↦ ⟪P.b x, ∇ (vk k) x⟫_ℝ) 2 (torusMeasure d) :=
        (hb0.inner hDv_0).memLp 2
      have h4 : MemLp (fun x ↦ ‖∇ (vk k) x‖ ^ 2 / 2) 2 (torusMeasure d) :=
        memLp_norm_sq_div_two ((isPer_top_gradient (hvk_cd k)).of_le bot_le |>.memLp ∞)
      have h5 : MemLp (fun x ↦ P.F x (ηk k x)) 2 (torusMeasure d) :=
        memLp_of_le_top (memLp_F_of_mem_Icc P hc₀
          ((hηk_cd k).1.continuous.measurable.aemeasurable) (ae_of_all _ (hηk_Icc k)))
      exact ((h1.add h2).sub h3).sub h4 |>.add h5
    have hi_lhs : Integrable (fun x ↦ A k x * B k x + C k x * D k x) (torusMeasure d) := by
      have hi1 := hA_mem.integrable_mul hB_mem
      have hC_mem : MemLp (C k) 2 (torusMeasure d) :=
        (((hvk_cd k).of_le bot_le).memLp 2).sub hu_tW12.memLp
      have hD_mem : MemLp (D k) 2 (torusMeasure d) :=
        (((hηk_cd k).of_le bot_le).memLp 2).sub (memLp_const 1)
      exact hi1.add (hC_mem.integrable_mul hD_mem)
    have hi_G : Integrable (fun x ↦ C k x * spatialDiv (H k) x) (torusMeasure d) := by
      have hC_mem : MemLp (C k) 2 (torusMeasure d) :=
        (((hvk_cd k).of_le bot_le).memLp 2).sub hu_tW12.memLp
      have hs_mem : MemLp (spatialDiv (H k)) 2 (torusMeasure d) :=
        (hG_cd.spatialDiv_of_one).memLp 2
      exact hC_mem.integrable_mul hs_mem
    have hsplit : (∫ x in unitCube d,
        ((ηk k x - m_t x) * (-vk k x + spatialDiv (fun y ↦ P.a y • ∇ (vk k) y) x -
            ⟪P.b x, ∇ (vk k) x⟫_ℝ - ‖∇ (vk k) x‖ ^ 2 / 2 + P.F x (ηk k x)) +
          (vk k x - u_t x) * (ηk k x - 1 - spatialDiv (fun y ↦ P.a y • ∇ (ηk k) y) x -
            spatialDiv (fun y ↦ ηk k y • P.b y) x - spatialDiv (fun y ↦ ηk k y • ∇ (vk k) y) x))) =
        (∫ x in unitCube d, (A k x * B k x + C k x * D k x)) -
        ∫ x in unitCube d, C k x * spatialDiv (H k) x := by
      have hpt : (fun x ↦
          (ηk k x - m_t x) * (-vk k x + spatialDiv (fun y ↦ P.a y • ∇ (vk k) y) x -
              ⟪P.b x, ∇ (vk k) x⟫_ℝ - ‖∇ (vk k) x‖ ^ 2 / 2 + P.F x (ηk k x)) +
            (vk k x - u_t x) * (ηk k x - 1 - spatialDiv (fun y ↦ P.a y • ∇ (ηk k) y) x -
              spatialDiv (fun y ↦ ηk k y • P.b y) x -
              spatialDiv (fun y ↦ ηk k y • ∇ (vk k) y) x)) =
          fun x ↦ (A k x * B k x + C k x * D k x) - C k x * spatialDiv (H k) x := by
        funext x
        dsimp only [A, B, C, D]
        rw [hdiv_a x, hdiv_G x]
        ring
      rw [hpt, integral_sub_unitCube hi_lhs hi_G]
    have hi_E : Integrable (fun x ↦ ⟪E k x, H k x⟫_ℝ) (torusMeasure d) := by
      have hE_mem : MemLp (E k) 2 (torusMeasure d) :=
        ((hvk_cd k).of_le h1_top |>.gradient_of_one.memLp 2).sub hu_tW12.memLp_grad
      have hH_mem : MemLp (H k) 2 (torusMeasure d) := (hG_cd.of_le bot_le).memLp 2
      exact integrable_inner_L2 hE_mem hH_mem
    rw [hsplit] at hsmooth
    rw [integral_add_unitCube hi_lhs hi_E, hibp, ← sub_eq_add_neg]
    exact hsmooth
  have hA_mem : ∀ k, MemLp (A k) 2 (torusMeasure d) := fun k ↦
    (((hηk_cd k).of_le bot_le).memLp 2).sub hm_t2
  have hA0_mem : MemLp A₀ 2 (torusMeasure d) := hη2.memLp.sub hm_t2
  have hC_mem : ∀ k, MemLp (C k) 2 (torusMeasure d) := fun k ↦
    (((hvk_cd k).of_le bot_le).memLp 2).sub hu_tW12.memLp
  have hC0_mem : MemLp C₀ 2 (torusMeasure d) := hv2.memLp.sub hu_tW12.memLp
  have hD_mem : ∀ k, MemLp (D k) 2 (torusMeasure d) := fun k ↦
    (((hηk_cd k).of_le bot_le).memLp 2).sub (memLp_const 1)
  have hD0_mem : MemLp D₀ 2 (torusMeasure d) := hη2.memLp.sub (memLp_const 1)
  have hE_mem : ∀ k, MemLp (E k) 2 (torusMeasure d) := fun k ↦
    (((hvk_cd k).of_le h1_top).gradient_of_one.memLp 2).sub hu_tW12.memLp_grad
  have hE0_mem : MemLp E₀ 2 (torusMeasure d) := hv2.memLp_grad.sub hu_tW12.memLp_grad
  have hη_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ηk k x - η x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0) := by
    have heq : ∀ k, (fun x ↦ ηk k x - η x) =
        fun x ↦ periodicMollify (δk k) (hδ k) ηsub x - ηsub x := fun k ↦
      funext fun x ↦ by dsimp only [ηk, ηsub]; ring
    simp_rw [heq]
    exact tendsto_inv_add_two_periodicMollify (by norm_num) (by simp) hηsub_W12.memLp
  have hv_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ vk k x - v x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0) :=
    tendsto_inv_add_two_periodicMollify (by norm_num) (by simp) hv2.memLp
  have hDη_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ∇ (ηk k) x - periodicWeakGrad η x) 2
      (torusMeasure d)).toReal) atTop (𝓝 0) := by
    have heq : ∀ k, (fun x ↦ ∇ (ηk k) x - periodicWeakGrad η x) =
        fun x ↦ periodicMollify (δk k) (hδ k) (periodicWeakGrad η) x - periodicWeakGrad η x := by
      intro k
      have hg_eq : ∇ (ηk k) = ∇ (periodicMollify (δk k) (hδ k) ηsub) := by
        funext x
        have hdiff := ((isPeriodicContDiff_periodicMollify (hδ k)
          hηsub_W12.hasPeriodicWeakGrad.integrable).1.differentiable (by simp) x)
        change (InnerProductSpace.toDual ℝ (Euc d)).symm (fderiv ℝ (fun y ↦ Mη +
          periodicMollify (δk k) (hδ k) ηsub y) x) = _
        rw [fderiv_const_add]; rfl
      have hpw : HasPeriodicWeakGrad ηsub (periodicWeakGrad η) :=
        (hη.hasPeriodicWeakGrad.sub (hasPeriodicWeakGrad_const Mη)).congr_ae .rfl
          (ae_of_all _ fun _ ↦ sub_zero _)
      funext x; rw [hg_eq, gradient_periodicMollify_eq (hδ k) hpw]
    simp_rw [heq]
    exact tendsto_inv_add_two_periodicMollify (by norm_num) (by simp) hη2.memLp_grad
  have hDv_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) 2
      (torusMeasure d)).toReal) atTop (𝓝 0) := by
    have heq : ∀ k, (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) =
        fun x ↦ periodicMollify (δk k) (hδ k) (periodicWeakGrad v) x - periodicWeakGrad v x :=
      fun k ↦ funext fun x ↦ by
        rw [gradient_periodicMollify_eq (hδ k) hv.memPeriodicW1p.hasPeriodicWeakGrad]
    simp_rw [heq]
    exact tendsto_inv_add_two_periodicMollify (by norm_num) (by simp) hv2.memLp_grad
  have hΔv_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ Δ (vk k) x - periodicWeakLaplacian v x) 2
      (torusMeasure d)).toReal) atTop (𝓝 0) :=
    tendsto_laplacian_mollify_L2 hv2
  have hA_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ A k x - A₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0) := by
    simpa only [show ∀ k, (fun x ↦ A k x - A₀ x) = fun x ↦ ηk k x - η x from fun k ↦
      funext fun x ↦ by dsimp only [A, A₀]; ring] using hη_t
  have hC_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ C k x - C₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0) := by
    simpa only [show ∀ k, (fun x ↦ C k x - C₀ x) = fun x ↦ vk k x - v x from fun k ↦
      funext fun x ↦ by dsimp only [C, C₀]; ring] using hv_t
  have hD_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ D k x - D₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0) := by
    simpa only [show ∀ k, (fun x ↦ D k x - D₀ x) = fun x ↦ ηk k x - η x from fun k ↦
      funext fun x ↦ by dsimp only [D, D₀]; ring] using hη_t
  have hE_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ E k x - E₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0) := by
    simpa only [show ∀ k, (fun x ↦ E k x - E₀ x) =
        fun x ↦ ∇ (vk k) x - periodicWeakGrad v x from fun k ↦
      funext fun x ↦ by dsimp only [E, E₀]; abel] using hDv_t
  have hB0_mem : MemLp B₀ 2 (torusMeasure d) := by
    have h1 := hv2.memLp.neg.add (memLp_periodicContDiff_smul ha0 hv2.memLp_laplacian)
    have h2 : MemLp (fun x ↦ ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ) 2 (torusMeasure d) :=
      memLp_inner_periodicContDiff hDa0 hv2.memLp_grad
    have h3 : MemLp (fun x ↦ ⟪P.b x, periodicWeakGrad v x⟫_ℝ) 2 (torusMeasure d) :=
      memLp_inner_periodicContDiff hb0 hv2.memLp_grad
    have h4 : MemLp (fun x ↦ ‖periodicWeakGrad v x‖ ^ 2 / 2) 2 (torusMeasure d) :=
      memLp_norm_sq_div_two hv.memLp_grad
    have h5 : MemLp (fun x ↦ P.F x (η x)) 2 (torusMeasure d) :=
      memLp_of_le_top (memLp_F_of_mem_Icc P hc₀ hη.memLp.aestronglyMeasurable.aemeasurable
        hη_Icc)
    exact ((((h1.add h2).sub h3).sub h4).add h5)
  have hB_mem : ∀ k, MemLp (B k) 2 (torusMeasure d) := fun k ↦ by
    have hDv_0 := ((hvk_cd k).of_le h1_top).gradient_of_one
    have ha_l := memLp_periodicContDiff_smul ha0
      ((isPer_laplacian_of_two ((hvk_cd k).of_le h2_top)).memLp 2)
    have h1 := (((hvk_cd k).of_le bot_le).memLp 2).neg.add ha_l
    have h2 : MemLp (fun x ↦ ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ) 2 (torusMeasure d) :=
      (hDa0.inner hDv_0).memLp 2
    have h3 : MemLp (fun x ↦ ⟪P.b x, ∇ (vk k) x⟫_ℝ) 2 (torusMeasure d) :=
      (hb0.inner hDv_0).memLp 2
    have h4 : MemLp (fun x ↦ ‖∇ (vk k) x‖ ^ 2 / 2) 2 (torusMeasure d) :=
      memLp_norm_sq_div_two ((isPer_top_gradient (hvk_cd k)).of_le bot_le |>.memLp ∞)
    have h5 := memLp_of_le_top (p := 2) (memLp_F_of_mem_Icc P hc₀
      ((hηk_cd k).1.continuous.measurable.aemeasurable) (ae_of_all _ (hηk_Icc k)))
    exact ((((h1.add h2).sub h3).sub h4).add h5)
  have hB_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ B k x - B₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0) := by
    obtain ⟨Ma, _, hMa⟩ := ha0.bounded
    obtain ⟨MDa, _, hMDa⟩ := hDa0.bounded
    obtain ⟨Mb, _, hMb⟩ := hb0.bounded
    have hMa0 : 0 ≤ Ma := (norm_nonneg (P.a 0)).trans (hMa 0)
    have hMDa0 : 0 ≤ MDa := (norm_nonneg (∇ P.a 0)).trans (hMDa 0)
    have hMb0 : 0 ≤ Mb := (norm_nonneg (P.b 0)).trans (hMb 0)
    have hDv_diff : ∀ k, MemLp (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) 2 (torusMeasure d) :=
      fun k ↦ (((hvk_cd k).of_le h1_top).gradient_of_one.memLp 2).sub hv2.memLp_grad
    have hm1 : ∀ k, MemLp (fun x ↦ -vk k x - -v x) 2 (torusMeasure d) := fun k ↦
      ((((hvk_cd k).of_le bot_le).memLp 2).neg).sub hv2.memLp.neg
    have ht1 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ -vk k x - -v x) 2 (torusMeasure d)).toReal)
        atTop (𝓝 0) := by
      have heq : ∀ k, (fun x ↦ -vk k x - -v x) = -(fun x ↦ vk k x - v x) := fun k ↦
        funext fun x ↦ by dsimp only [Pi.neg_apply]; ring
      simpa only [heq, eLpNorm_neg] using hv_t
    have hm2 : ∀ k, MemLp (fun x ↦ P.a x * Δ (vk k) x - P.a x * periodicWeakLaplacian v x) 2
        (torusMeasure d) := fun k ↦
      (memLp_periodicContDiff_smul ha0
        ((isPer_laplacian_of_two ((hvk_cd k).of_le h2_top)).memLp 2)).sub
        (memLp_periodicContDiff_smul ha0 hv2.memLp_laplacian)
    have ht2 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ P.a x * Δ (vk k) x -
        P.a x * periodicWeakLaplacian v x) 2 (torusMeasure d)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hΔv_t.const_mul Ma)
      refine eLpNorm_toReal_ae_norm_mul_le hMa0 (hm2 k).aestronglyMeasurable
        (((isPer_laplacian_of_two ((hvk_cd k).of_le h2_top)).memLp 2).sub
          hv2.memLp_laplacian) (ae_of_all _ fun x ↦ ?_)
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs (P.a x) ▸ hMa x) (abs_nonneg _)
    have hm3 : ∀ k, MemLp (fun x ↦ ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ -
        ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ) 2 (torusMeasure d) := fun k ↦
      (((hDa0.inner ((hvk_cd k).of_le h1_top).gradient_of_one).memLp 2)).sub
        (memLp_inner_periodicContDiff hDa0 hv2.memLp_grad)
    have ht3 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ -
        ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ) 2 (torusMeasure d)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hDv_t.const_mul MDa)
      have hr := eLpNorm_toReal_ae_norm_mul_le hMDa0 (hm3 k).aestronglyMeasurable (hDv_diff k).norm
        (ae_of_all _ fun x ↦ by
          rw [← inner_sub_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hMDa x) (norm_nonneg _)))
      rwa [eLpNorm_norm _ (hDv_diff k).aestronglyMeasurable] at hr
    have hm4 : ∀ k, MemLp (fun x ↦ ⟪P.b x, ∇ (vk k) x⟫_ℝ -
        ⟪P.b x, periodicWeakGrad v x⟫_ℝ) 2 (torusMeasure d) := fun k ↦
      (((hb0.inner ((hvk_cd k).of_le h1_top).gradient_of_one).memLp 2)).sub
        (memLp_inner_periodicContDiff hb0 hv2.memLp_grad)
    have ht4 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ⟪P.b x, ∇ (vk k) x⟫_ℝ -
        ⟪P.b x, periodicWeakGrad v x⟫_ℝ) 2 (torusMeasure d)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hDv_t.const_mul Mb)
      have hr := eLpNorm_toReal_ae_norm_mul_le hMb0 (hm4 k).aestronglyMeasurable (hDv_diff k).norm
        (ae_of_all _ fun x ↦ by
          rw [← inner_sub_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hMb x) (norm_nonneg _)))
      rwa [eLpNorm_norm _ (hDv_diff k).aestronglyMeasurable] at hr
    have hm5 : ∀ k, MemLp (fun x ↦ ‖∇ (vk k) x‖ ^ 2 / 2 -
        ‖periodicWeakGrad v x‖ ^ 2 / 2) 2 (torusMeasure d) := fun k ↦
      (memLp_norm_sq_div_two ((isPer_top_gradient (hvk_cd k)).of_le bot_le |>.memLp ∞)).sub
        (memLp_norm_sq_div_two hv.memLp_grad)
    have ht5 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ‖∇ (vk k) x‖ ^ 2 / 2 -
        ‖periodicWeakGrad v x‖ ^ 2 / 2) 2 (torusMeasure d)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hDv_t.const_mul MDv)
      have hae5 : ∀ᵐ x ∂torusMeasure d, ‖‖∇ (vk k) x‖ ^ 2 / 2 -
          ‖periodicWeakGrad v x‖ ^ 2 / 2‖ ≤ MDv * |‖∇ (vk k) x - periodicWeakGrad v x‖| := by
        filter_upwards [hDv_ae] with x hx
        have hsq : ‖∇ (vk k) x‖ ^ 2 / 2 - ‖periodicWeakGrad v x‖ ^ 2 / 2 =
            (‖∇ (vk k) x‖ - ‖periodicWeakGrad v x‖) *
              (‖∇ (vk k) x‖ + ‖periodicWeakGrad v x‖) / 2 := by ring
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hsq, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : |‖∇ (vk k) x‖ - ‖periodicWeakGrad v x‖| ≤
            ‖∇ (vk k) x - periodicWeakGrad v x‖ :=
          abs_norm_sub_norm_le _ _
        have h2 : |‖∇ (vk k) x‖ + ‖periodicWeakGrad v x‖| ≤ 2 * MDv := by
          rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          linarith [hDvk_le k x]
        calc |‖∇ (vk k) x‖ - ‖periodicWeakGrad v x‖| *
              |‖∇ (vk k) x‖ + ‖periodicWeakGrad v x‖| / 2
            ≤ ‖∇ (vk k) x - periodicWeakGrad v x‖ * (2 * MDv) / 2 :=
              div_le_div_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
                (by norm_num)
          _ = MDv * ‖∇ (vk k) x - periodicWeakGrad v x‖ := by ring
      have hr := eLpNorm_toReal_ae_norm_mul_le hMDv (hm5 k).aestronglyMeasurable
        (hDv_diff k).norm hae5
      rwa [eLpNorm_norm _ (hDv_diff k).aestronglyMeasurable] at hr
    have hm6 : ∀ k, MemLp (fun x ↦ P.F x (ηk k x) - P.F x (η x)) 2 (torusMeasure d) := fun k ↦
      (memLp_of_le_top (memLp_F_of_mem_Icc P hc₀
        ((hηk_cd k).1.continuous.measurable.aemeasurable) (ae_of_all _ (hηk_Icc k)))).sub
        (memLp_of_le_top (memLp_F_of_mem_Icc P hc₀ hη.memLp.aestronglyMeasurable.aemeasurable
          hη_Icc))
    have ht6 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ P.F x (ηk k x) - P.F x (η x)) 2
        (torusMeasure d)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hη_t.const_mul M₁)
      refine eLpNorm_toReal_ae_norm_mul_le hM₁ (hm6 k).aestronglyMeasurable
        ((((hηk_cd k).of_le bot_le).memLp 2).sub hη2.memLp) ?_
      filter_upwards [hη_Icc] with x hx
      rw [Real.norm_eq_abs]
      exact hF_lip x (η x) hx (ηk k x) (hηk_Icc k x) |>.trans_eq (by rw [abs_sub_comm])
    have hm12 : ∀ k, MemLp (fun x ↦ (-vk k x + P.a x * Δ (vk k) x) -
        (-v x + P.a x * periodicWeakLaplacian v x)) 2 (torusMeasure d) := fun k ↦ by
      convert (hm1 k).add (hm2 k) using 1
      funext x; dsimp only [Pi.add_apply]; ring
    have hm123 : ∀ k, MemLp (fun x ↦ (-vk k x + P.a x * Δ (vk k) x + ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ) -
        (-v x + P.a x * periodicWeakLaplacian v x + ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ)) 2
        (torusMeasure d) := fun k ↦ by
      convert (hm12 k).add (hm3 k) using 1
      funext x; dsimp only [Pi.add_apply]; ring
    have hm1234 : ∀ k, MemLp (fun x ↦ (-vk k x + P.a x * Δ (vk k) x +
        ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ - ⟪P.b x, ∇ (vk k) x⟫_ℝ) - (-v x +
        P.a x * periodicWeakLaplacian v x + ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ -
        ⟪P.b x, periodicWeakGrad v x⟫_ℝ)) 2 (torusMeasure d) := fun k ↦ by
      convert (hm123 k).sub (hm4 k) using 1
      funext x; dsimp only [Pi.sub_apply]; ring
    have hm12345 : ∀ k, MemLp (fun x ↦ (-vk k x + P.a x * Δ (vk k) x +
        ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ - ⟪P.b x, ∇ (vk k) x⟫_ℝ - ‖∇ (vk k) x‖ ^ 2 / 2) - (-v x +
        P.a x * periodicWeakLaplacian v x + ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ -
        ⟪P.b x, periodicWeakGrad v x⟫_ℝ - ‖periodicWeakGrad v x‖ ^ 2 / 2)) 2
        (torusMeasure d) := fun k ↦ by
      convert (hm1234 k).sub (hm5 k) using 1
      funext x; dsimp only [Pi.sub_apply]; ring
    have hstep1 := tendsto_eLpNorm_two_add (a := fun k x ↦ -vk k x) (a₀ := fun x ↦ -v x)
      (b := fun k x ↦ P.a x * Δ (vk k) x) (b₀ := fun x ↦ P.a x * periodicWeakLaplacian v x)
      hm1 hm2 ht1 ht2
    have hstep2 := tendsto_eLpNorm_two_add
      (a := fun k x ↦ -vk k x + P.a x * Δ (vk k) x)
      (a₀ := fun x ↦ -v x + P.a x * periodicWeakLaplacian v x)
      (b := fun k x ↦ ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ) (b₀ := fun x ↦ ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ)
      hm12 hm3 hstep1 ht3
    have hstep3 := tendsto_eLpNorm_two_sub
      (a := fun k x ↦ -vk k x + P.a x * Δ (vk k) x + ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ)
      (a₀ := fun x ↦ -v x + P.a x * periodicWeakLaplacian v x + ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ)
      (b := fun k x ↦ ⟪P.b x, ∇ (vk k) x⟫_ℝ) (b₀ := fun x ↦ ⟪P.b x, periodicWeakGrad v x⟫_ℝ)
      hm123 hm4 hstep2 ht4
    have hstep4 := tendsto_eLpNorm_two_sub
      (a := fun k x ↦ -vk k x + P.a x * Δ (vk k) x + ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ -
        ⟪P.b x, ∇ (vk k) x⟫_ℝ)
      (a₀ := fun x ↦ -v x + P.a x * periodicWeakLaplacian v x + ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ -
        ⟪P.b x, periodicWeakGrad v x⟫_ℝ)
      (b := fun k x ↦ ‖∇ (vk k) x‖ ^ 2 / 2) (b₀ := fun x ↦ ‖periodicWeakGrad v x‖ ^ 2 / 2)
      hm1234 hm5 hstep3 ht5
    have hstep5 := tendsto_eLpNorm_two_add
      (a := fun k x ↦ -vk k x + P.a x * Δ (vk k) x + ⟪∇ P.a x, ∇ (vk k) x⟫_ℝ -
        ⟪P.b x, ∇ (vk k) x⟫_ℝ - ‖∇ (vk k) x‖ ^ 2 / 2)
      (a₀ := fun x ↦ -v x + P.a x * periodicWeakLaplacian v x + ⟪∇ P.a x, periodicWeakGrad v x⟫_ℝ -
        ⟪P.b x, periodicWeakGrad v x⟫_ℝ - ‖periodicWeakGrad v x‖ ^ 2 / 2)
      (b := fun k x ↦ P.F x (ηk k x)) (b₀ := fun x ↦ P.F x (η x))
      hm12345 hm6 hstep4 ht6
    simpa only [B, B₀] using hstep5
  have hH_mem : ∀ k, MemLp (H k) 2 (torusMeasure d) := fun k ↦ by
    have hDη_0 := ((hηk_cd k).of_le h1_top).gradient_of_one
    have hDv_0 := ((hvk_cd k).of_le h1_top).gradient_of_one
    have hη_0 := (hηk_cd k).of_le bot_le
    exact ((isPer_smul_vec ha0 hDη_0 |>.memLp 2).add
      ((isPer_smul_vec hη_0 hDv_0).memLp 2)).add ((isPer_smul_vec hη_0 hb0).memLp 2)
  have hH0_mem : MemLp H₀ 2 (torusMeasure d) := by
    have h1 := memLp_periodicContDiff_smul ha0 hη2.memLp_grad
    have h2 : MemLp (fun x ↦ η x • periodicWeakGrad v x) 2 (torusMeasure d) := by
      refine MemLp.of_bound (hη2.memLp.aestronglyMeasurable.smul
        hv2.memLp_grad.aestronglyMeasurable) (max |c₀| |M_hi| * MDv) ?_
      filter_upwards [hη_Icc, hDv_ae] with x hx1 hx2
      rw [norm_smul, Real.norm_eq_abs]
      have hη_bd : |η x| ≤ max |c₀| |M_hi| := abs_le.mpr
        ⟨by linarith [hx1.1, neg_abs_le c₀, le_max_left |c₀| |M_hi|],
         by linarith [hx1.2, le_abs_self M_hi, le_max_right |c₀| |M_hi|]⟩
      exact mul_le_mul hη_bd hx2 (norm_nonneg _) (by positivity)
    have h3 : MemLp (fun x ↦ η x • P.b x) 2 (torusMeasure d) :=
      memLp_smul_periodicContDiff hη2.memLp hb0
    exact (h1.add h2).add h3
  have hH_t : Tendsto (fun k ↦ (eLpNorm (fun x ↦ H k x - H₀ x) 2 (torusMeasure d)).toReal)
      atTop (𝓝 0) := by
    obtain ⟨Ma, _, hMa⟩ := ha0.bounded
    obtain ⟨Mb, _, hMb⟩ := hb0.bounded
    have hMa0 : 0 ≤ Ma := (norm_nonneg (P.a 0)).trans (hMa 0)
    have hMb0 : 0 ≤ Mb := (norm_nonneg (P.b 0)).trans (hMb 0)
    have hMhi_nn : 0 ≤ M_hi := le_trans hc₀.le (hc₀Mη.trans hMη_hi)
    have hDη_diff : ∀ k, MemLp (fun x ↦ ∇ (ηk k) x - periodicWeakGrad η x) 2 (torusMeasure d) :=
      fun k ↦ (((hηk_cd k).of_le h1_top).gradient_of_one.memLp 2).sub hη2.memLp_grad
    have hDv_diff : ∀ k, MemLp (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) 2 (torusMeasure d) :=
      fun k ↦ (((hvk_cd k).of_le h1_top).gradient_of_one.memLp 2).sub hv2.memLp_grad
    have hm1 : ∀ k, MemLp (fun x ↦ P.a x • ∇ (ηk k) x - P.a x • periodicWeakGrad η x) 2
        (torusMeasure d) := fun k ↦
      ((isPer_smul_vec ha0 ((hηk_cd k).of_le h1_top).gradient_of_one).memLp
        2).sub (memLp_periodicContDiff_smul ha0 hη2.memLp_grad)
    have ht1 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ P.a x • ∇ (ηk k) x -
        P.a x • periodicWeakGrad η x) 2 (torusMeasure d)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hDη_t.const_mul Ma)
      have hr := eLpNorm_toReal_ae_norm_mul_le hMa0 (hm1 k).aestronglyMeasurable
        (hDη_diff k).norm (ae_of_all _ fun x ↦ by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs (P.a x) ▸ hMa x) (norm_nonneg _))
      rwa [eLpNorm_norm _ (hDη_diff k).aestronglyMeasurable] at hr
    have hm2 : ∀ k, MemLp (fun x ↦ ηk k x • ∇ (vk k) x - η x • periodicWeakGrad v x) 2
        (torusMeasure d) := fun k ↦ by
      have h1 : MemLp (fun x ↦ ηk k x • ∇ (vk k) x) 2 (torusMeasure d) :=
        (isPer_smul_vec ((hηk_cd k).of_le bot_le)
          ((hvk_cd k).of_le h1_top).gradient_of_one).memLp 2
      have h2 : MemLp (fun x ↦ η x • periodicWeakGrad v x) 2 (torusMeasure d) := by
        refine MemLp.of_bound (hη2.memLp.aestronglyMeasurable.smul
          hv2.memLp_grad.aestronglyMeasurable) (max |c₀| |M_hi| * MDv) ?_
        filter_upwards [hη_Icc, hDv_ae] with x hx1 hx2
        rw [norm_smul, Real.norm_eq_abs]
        have hη_bd : |η x| ≤ max |c₀| |M_hi| := abs_le.mpr
          ⟨by linarith [hx1.1, neg_abs_le c₀, le_max_left |c₀| |M_hi|],
           by linarith [hx1.2, le_abs_self M_hi, le_max_right |c₀| |M_hi|]⟩
        exact mul_le_mul hη_bd hx2 (norm_nonneg _) (by positivity)
      exact h1.sub h2
    have ht2 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ηk k x • ∇ (vk k) x -
        η x • periodicWeakGrad v x) 2 (torusMeasure d)).toReal) atTop (𝓝 0) := by
      have hA_t : ∀ k, (eLpNorm (fun x ↦ ηk k x • (∇ (vk k) x - periodicWeakGrad v x)) 2
          (torusMeasure d)).toReal ≤ M_hi * (eLpNorm (fun x ↦ ∇ (vk k) x - periodicWeakGrad v x) 2
            (torusMeasure d)).toReal := fun k ↦ by
        have hr := eLpNorm_toReal_ae_norm_mul_le hMhi_nn
          (((hηk_cd k).1.continuous.aestronglyMeasurable.smul (hDv_diff k).aestronglyMeasurable))
          (hDv_diff k).norm (ae_of_all _ fun x ↦ by
            change ‖ηk k x • (∇ (vk k) x - periodicWeakGrad v x)‖ ≤ _
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (hc₀.trans_le (hηk_Icc k x).1).le]
            exact mul_le_mul_of_nonneg_right (hηk_Icc k x).2 (norm_nonneg _))
        rwa [eLpNorm_norm _ (hDv_diff k).aestronglyMeasurable] at hr
      have hB_t' : ∀ k, (eLpNorm (fun x ↦ (ηk k x - η x) • periodicWeakGrad v x) 2
          (torusMeasure d)).toReal ≤ MDv * (eLpNorm (fun x ↦ ηk k x - η x) 2
            (torusMeasure d)).toReal := fun k ↦ by
        have hsub := (((hηk_cd k).of_le bot_le).memLp 2).sub hη2.memLp
        exact eLpNorm_toReal_ae_norm_mul_le hMDv
          (hsub.aestronglyMeasurable.smul hv2.memLp_grad.aestronglyMeasurable) hsub
          (hDv_ae.mono fun x hx ↦ by
            rw [norm_smul, Real.norm_eq_abs, mul_comm MDv]
            exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
        (by simpa only [mul_zero, add_zero] using (hDv_t.const_mul M_hi).add (hη_t.const_mul MDv))
      have hsplit : (fun x ↦ ηk k x • ∇ (vk k) x - η x • periodicWeakGrad v x) =
          fun x ↦ ηk k x • (∇ (vk k) x - periodicWeakGrad v x) +
            (ηk k x - η x) • periodicWeakGrad v x := funext fun x ↦ by
        rw [smul_sub, sub_smul]; abel
      rw [hsplit]
      have hma : MemLp (fun x ↦ ηk k x • (∇ (vk k) x - periodicWeakGrad v x)) 2
          (torusMeasure d) := by
        refine MemLp.of_bound ((hηk_cd k).1.continuous.aestronglyMeasurable.smul
          (hDv_diff k).aestronglyMeasurable) (M_hi * (2 * MDv)) ?_
        filter_upwards [hDv_ae] with x hx
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc₀.trans_le (hηk_Icc k x).1).le]
        have hn : ‖∇ (vk k) x - periodicWeakGrad v x‖ ≤ 2 * MDv :=
          (norm_sub_le _ _).trans (by linarith [hDvk_le k x])
        exact mul_le_mul (hηk_Icc k x).2 hn (norm_nonneg _) hMhi_nn
      have hmb : MemLp (fun x ↦ (ηk k x - η x) • periodicWeakGrad v x) 2 (torusMeasure d) := by
        have hsub := (((hηk_cd k).of_le bot_le).memLp 2).sub hη2.memLp
        refine MemLp.of_bound (hsub.aestronglyMeasurable.smul
          hv2.memLp_grad.aestronglyMeasurable) (2 * M_hi * MDv) ?_
        filter_upwards [hη_Icc, hDv_ae] with x hx1 hx2
        rw [norm_smul, Real.norm_eq_abs]
        have hn : |ηk k x - η x| ≤ 2 * M_hi := by
          rw [abs_le]
          exact ⟨by linarith [(hηk_Icc k x).1, hx1.2, hc₀Mη, hMη_hi],
            by linarith [(hηk_Icc k x).2, hx1.1, hc₀Mη, hMη_hi]⟩
        exact mul_le_mul hn hx2 (norm_nonneg _) (by positivity)
      exact (eLpNorm_toReal_add_le (by norm_num) hma hmb).trans (add_le_add (hA_t k) (hB_t' k))
    have hm3 : ∀ k, MemLp (fun x ↦ ηk k x • P.b x - η x • P.b x) 2 (torusMeasure d) := fun k ↦
      ((isPer_smul_vec ((hηk_cd k).of_le bot_le) hb0).memLp 2).sub
        (memLp_smul_periodicContDiff hη2.memLp hb0)
    have ht3 : Tendsto (fun k ↦ (eLpNorm (fun x ↦ ηk k x • P.b x - η x • P.b x) 2
        (torusMeasure d)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hη_t.const_mul Mb)
      have hsub := (((hηk_cd k).of_le bot_le).memLp 2).sub hη2.memLp
      exact eLpNorm_toReal_ae_norm_mul_le hMb0 (hm3 k).aestronglyMeasurable hsub
        (ae_of_all _ fun x ↦ by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm Mb]
          exact mul_le_mul_of_nonneg_left (hMb x) (abs_nonneg _))
    have h12 := tendsto_eLpNorm_two_add
      (a := fun k x ↦ P.a x • ∇ (ηk k) x) (a₀ := fun x ↦ P.a x • periodicWeakGrad η x)
      (b := fun k x ↦ ηk k x • ∇ (vk k) x) (b₀ := fun x ↦ η x • periodicWeakGrad v x)
      hm1 hm2 ht1 ht2
    have h123 := tendsto_eLpNorm_two_add
      (a := fun k x ↦ P.a x • ∇ (ηk k) x + ηk k x • ∇ (vk k) x)
      (a₀ := fun x ↦ P.a x • periodicWeakGrad η x + η x • periodicWeakGrad v x)
      (b := fun k x ↦ ηk k x • P.b x) (b₀ := fun x ↦ η x • P.b x)
      (fun k ↦ by convert (hm1 k).add (hm2 k) using 1; funext x; dsimp only [Pi.add_apply]; abel)
      hm3 h12 ht3
    simpa only [H, H₀] using h123
  have hl1 := tendsto_integral_bilin_of_L2 (ContinuousLinearMap.mul ℝ ℝ) hA_mem hA0_mem hB_mem
    hB0_mem hA_t hB_t
  have hl2 := tendsto_integral_bilin_of_L2 (ContinuousLinearMap.mul ℝ ℝ) hC_mem hC0_mem hD_mem
    hD0_mem hC_t hD_t
  have hl3 := tendsto_integral_bilin_of_L2 (innerSL ℝ) hE_mem hE0_mem hH_mem hH0_mem hE_t hH_t
  have hsum_lim := (hl1.add hl2).add hl3
  change Tendsto (fun k ↦ ((∫ x in unitCube d, A k x * B k x) +
      ∫ x in unitCube d, C k x * D k x) + ∫ x in unitCube d, ⟪E k x, H k x⟫_ℝ) atTop
    (𝓝 (((∫ x in unitCube d, A₀ x * B₀ x) +
      ∫ x in unitCube d, C₀ x * D₀ x) + ∫ x in unitCube d, ⟪E₀ x, H₀ x⟫_ℝ)) at hsum_lim
  have hi_sum : ∀ k, ∫ x in unitCube d, (A k x * B k x + C k x * D k x + ⟪E k x, H k x⟫_ℝ) =
      (∫ x in unitCube d, A k x * B k x) + (∫ x in unitCube d, C k x * D k x) +
        (∫ x in unitCube d, ⟪E k x, H k x⟫_ℝ) := fun k ↦ by
    have i1 : Integrable (fun x ↦ A k x * B k x) (torusMeasure d) :=
      (hA_mem k).integrable_mul (hB_mem k)
    have i2 : Integrable (fun x ↦ C k x * D k x) (torusMeasure d) :=
      (hC_mem k).integrable_mul (hD_mem k)
    have i12 : Integrable (fun x ↦ A k x * B k x + C k x * D k x) (torusMeasure d) := i1.add i2
    have i3 := integrable_inner_L2 (hE_mem k) (hH_mem k)
    rw [integral_add_unitCube i12 i3, integral_add_unitCube i1 i2]
  have hi_lim : ∫ x in unitCube d, (A₀ x * B₀ x + C₀ x * D₀ x + ⟪E₀ x, H₀ x⟫_ℝ) =
      (∫ x in unitCube d, A₀ x * B₀ x) + (∫ x in unitCube d, C₀ x * D₀ x) +
        (∫ x in unitCube d, ⟪E₀ x, H₀ x⟫_ℝ) := by
    have i1 : Integrable (fun x ↦ A₀ x * B₀ x) (torusMeasure d) := hA0_mem.integrable_mul hB0_mem
    have i2 : Integrable (fun x ↦ C₀ x * D₀ x) (torusMeasure d) := hC0_mem.integrable_mul hD0_mem
    have i12 : Integrable (fun x ↦ A₀ x * B₀ x + C₀ x * D₀ x) (torusMeasure d) := i1.add i2
    have i3 := integrable_inner_L2 hE0_mem hH0_mem
    rw [integral_add_unitCube i12 i3, integral_add_unitCube i1 i2]
  simp_rw [← hi_sum] at hsum_lim
  rw [← hi_lim] at hsum_lim
  have hreassoc : (∫ x in unitCube d, A₀ x * B₀ x + C₀ x * D₀ x + ⟪E₀ x, H₀ x⟫_ℝ) =
      ∫ x in unitCube d, (A₀ x * B₀ x + (C₀ x * D₀ x + ⟪E₀ x, H₀ x⟫_ℝ)) :=
    setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ add_assoc _ _ _
  rw [hreassoc] at hsum_lim
  exact ge_of_tendsto hsum_lim (Eventually.of_forall hwk_rew)

end MollifierAndWeakIneqExt

end Papers.arxiv_2604_00681
