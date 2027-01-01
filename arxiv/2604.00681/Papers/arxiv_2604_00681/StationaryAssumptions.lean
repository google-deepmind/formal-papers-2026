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

public import Papers.arxiv_2604_00681.TorusRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Stationary MFG Framework, Solution Notions, and Standing Assumptions

This module formalizes Problem 1 (`\label{Sproblem}`), strong and weak solutions
(`Definition 1.3` / `\label{def:strongsol-S}`, `Definition 1.4` / `\label{def:weaksol}`),
Remark 2.1 (`\label{rmk:onlbm0}`), Section 2 standing assumptions (Assumptions 1–7: `\label{2.1}`,
`\label{2.2}`, `\label{2.4}`, `\label{2.10}` with `StatAssump210V2` and `statAssump210_iff_v2` for
`arXiv:2604.00681v2`, `\label{2.9}`, `\label{2.12}`, and `\label{2.13}`), Remark 2.2 (`\label{2.5}`,
`W^{2,r'}` elliptic upgrade via `TorusRegularity.memPeriodicW2p_of_div_elliptic_weak`), and
Example 2.3 from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `sobolevExp`, `holderConjugate_conjExponent`, `ennreal_holderTriple_ofReal`,
  `memLp_bilin_of_holder`, `integrable_bilin_of_holder`,
  `exists_eLpNorm_le_periodicW1p_of_sobolev`: exponent compatibility and Hölder/Sobolev helpers
  on `𝕋^d`.
* `StationaryProblem`: Problem 1 (`Sproblem`) operator data `(E, a, H)`.
* `StationaryProblem.gradP`, `StationaryProblem.derivM`, `StationaryProblem.hessPP`,
  `StationaryProblem.derivPM`: genuine calculus derivatives `D_p H`, `D_m H`, `D^2_{pp} H`,
  `D^2_{pm} H` on `𝕋^d × ℝ^d × E`.
* `IsStationaryStrongSol` (`def:strongsol-S`), `IsStationaryWeakSol` (`def:weaksol`).
* `classical_strongSol_pos_of_stationary` (`rmk:onlbm0`).
* `Assump2_1`, `Assump2_2`, `StatAssump24`, `StatAssump210`, `Assump29`, `StatAssump212`,
  `StatAssump213`: faithful Lean predicates matching Section 2.2 1-to-1.
* `stationary_strongSol_memPeriodicW2p` (Remark 2.5) and `example_2_3_power_exponent_equiv`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 1. Conjugate/Sobolev Exponents and Bilinear Hölder Bounds -/

section ExponentsAndHolder

/-- Sobolev conjugate exponent `p* = d * p / (d - p)` (`1 ≤ p < d`). -/
@[expose] def sobolevExp (d : ℕ) (p : ℝ) : ℝ :=
  (d : ℝ) * p / ((d : ℝ) - p)

theorem holderConjugate_conjExponent {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (Real.conjExponent p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < Real.conjExponent p := div_pos hp0 (sub_pos.mpr hp)
  have hsum : p⁻¹ + (Real.conjExponent p)⁻¹ = 1⁻¹ := by
    rw [Real.conjExponent, inv_div, inv_one]
    field_simp [hp0.ne']
    ring
  exact ⟨hsum, hp0, hq0⟩

theorem one_lt_conjExponent {p : ℝ} (hp : 1 < p) : 1 < Real.conjExponent p :=
  (holderConjugate_conjExponent hp).symm.lt

theorem ennreal_holderTriple_ofReal {p q s : ℝ} (hpqs : p.HolderTriple q s) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal s) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hpqs.pos, ← ENNReal.ofReal_inv_of_pos hpqs.symm.pos,
    ← ENNReal.ofReal_inv_of_pos hpqs.pos', ← ENNReal.ofReal_add (inv_nonneg.mpr hpqs.nonneg)
      (inv_nonneg.mpr hpqs.symm.nonneg), hpqs.inv_add_inv_eq_inv]

theorem ennreal_holderConjugate_ofReal {p q : ℝ} (hpq : p.HolderConjugate q) :
    ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  simpa using ennreal_holderTriple_ofReal hpq

theorem ofReal_sobolevExp_inv_add {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγd : γ < d) :
    (ENNReal.ofReal (sobolevExp d γ))⁻¹ + (d : ℝ≥0∞)⁻¹ = (ENNReal.ofReal γ)⁻¹ := by
  have hd_pos : (0 : ℝ) < d := hγ0.trans hγd
  have hsub_pos : (0 : ℝ) < (d : ℝ) - γ := sub_pos.mpr hγd
  have hsob_pos : 0 < sobolevExp d γ := div_pos (mul_pos hd_pos hγ0) hsub_pos
  have hreal : (sobolevExp d γ)⁻¹ + (d : ℝ)⁻¹ = γ⁻¹ := by
    rw [sobolevExp, inv_div]
    field_simp [hd_pos.ne', hγ0.ne']
    ring
  rw [← ENNReal.ofReal_inv_of_pos hsob_pos, ← ENNReal.ofReal_inv_of_pos hγ0,
    ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_inv_of_pos hd_pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hsob_pos.le) (inv_nonneg.mpr hd_pos.le), hreal]

theorem memLp_bilin_of_holder {α E F G : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {p q s : ℝ} (hpqs : p.HolderTriple q s) {f : α → E} {g : α → F}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    MemLp (fun x ↦ B (f x) (g x)) (ENNReal.ofReal s) μ := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal s) :=
    ennreal_holderTriple_ofReal hpqs
  exact B.memLp_of_bilin (ENNReal.ofReal s) hf hg

theorem eLpNorm_bilin_le_of_holder {α E F G : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {p q s : ℝ} (hpqs : p.HolderTriple q s) {f : α → E} {g : α → F}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    (eLpNorm (fun x ↦ B (f x) (g x)) (ENNReal.ofReal s) μ).toReal ≤
      ‖B‖ * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
        (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
  have : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal s) :=
    ennreal_holderTriple_ofReal hpqs
  have hle := MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (r := ENNReal.ofReal s) B
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  have hBne : ‖B‖ₑ ≠ ⊤ := eNorm_ne_top
  have hf_ne : eLpNorm f (ENNReal.ofReal p) μ ≠ ⊤ := hf.eLpNorm_lt_top.ne
  have hg_ne : eLpNorm g (ENNReal.ofReal q) μ ≠ ⊤ := hg.eLpNorm_lt_top.ne
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hBne hf_ne) hg_ne) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ofReal_norm B,
    ENNReal.toReal_ofReal (norm_nonneg B)] at hm

theorem integrable_bilin_of_holder {α E F G : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {p q : ℝ} (hpq : p.HolderConjugate q) {f : α → E} {g : α → F}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ B (f x) (g x)) μ := by
  rw [← memLp_one_iff_integrable]
  simpa only [ENNReal.ofReal_one] using memLp_bilin_of_holder B hpq hf hg

theorem integral_norm_bilin_le_of_holder {α E F G : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) {p q : ℝ} (hpq : p.HolderConjugate q) {f : α → E} {g : α → F}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    ∫ x, ‖B (f x) (g x)‖ ∂μ ≤
      ‖B‖ * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
        (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
  have hint := integrable_bilin_of_holder B hpq hf hg
  have heq : ENNReal.ofReal (∫ x, ‖B (f x) (g x)‖ ∂μ) =
      eLpNorm (fun x ↦ B (f x) (g x)) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hint.norm (ae_of_all _ fun _ ↦ norm_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    exact ofReal_norm _
  have h1 := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
  rw [h1]
  simpa only [ENNReal.ofReal_one] using eLpNorm_bilin_le_of_holder B hpq hf hg

theorem integral_norm_mul_le_of_holder {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p q : ℝ} (hpq : p.HolderConjugate q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    ∫ x, ‖f x * g x‖ ∂μ ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
  have h := integral_norm_bilin_le_of_holder (ContinuousLinearMap.mul ℝ ℝ) hpq hf hg
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc ∫ x, ‖f x * g x‖ ∂μ
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
          (eLpNorm g (ENNReal.ofReal q) μ).toReal := h
    _ ≤ 1 * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
          (eLpNorm g (ENNReal.ofReal q) μ).toReal := by gcongr
    _ = _ := by rw [one_mul]

theorem integral_norm_inner_le_of_holder {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ℝ} (hpq : p.HolderConjugate q)
    {f g : α → E} (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    ∫ x, ‖⟪f x, g x⟫_ℝ‖ ∂μ ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal q) μ).toReal := by
  have h := integral_norm_bilin_le_of_holder (innerSL ℝ) hpq hf hg
  have hnorm : ‖innerSL ℝ (E := E)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
    exact norm_inner_le_norm v w
  calc ∫ x, ‖⟪f x, g x⟫_ℝ‖ ∂μ
      ≤ ‖innerSL ℝ (E := E)‖ * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
          (eLpNorm g (ENNReal.ofReal q) μ).toReal := h
    _ ≤ 1 * (eLpNorm f (ENNReal.ofReal p) μ).toReal *
          (eLpNorm g (ENNReal.ofReal q) μ).toReal := by gcongr
    _ = _ := by rw [one_mul]

/-- Sobolev embedding on `𝕋^d` under Assumption 2.9: if `1 < γ`, `0 < q`, and `γ < d → q ≤ γ*`,
then `u ∈ W^{1,γ}(𝕋^d)` embeds continuously into `L^q(𝕋^d)`. -/
theorem exists_eLpNorm_le_periodicW1p_of_sobolev {d : ℕ} {γ q : ℝ} (hγ : 1 < γ)
    (hq0 : 0 < q) (hsob : γ < d → q ≤ sobolevExp d γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Euc d → ℝ, MemPeriodicW1p (ENNReal.ofReal γ) u →
      MemLp u (ENNReal.ofReal q) (torusMeasure d) ∧
      (eLpNorm u (ENNReal.ofReal q) (torusMeasure d)).toReal ≤
        C * periodicW1pNorm d (ENNReal.ofReal γ) u := by
  have hγ1 : Fact (1 ≤ ENNReal.ofReal γ) := ⟨ENNReal.one_le_ofReal.mpr hγ.le⟩
  have hret : ∀ (C : ℝ≥0),
      (∀ u : Euc d → ℝ, MemPeriodicW1p (ENNReal.ofReal γ) u →
        MemLp u (ENNReal.ofReal q) (torusMeasure d) ∧
        eLpNorm u (ENNReal.ofReal q) (torusMeasure d) ≤
          C * (eLpNorm u (ENNReal.ofReal γ) (torusMeasure d) +
            eLpNorm (periodicWeakGrad u) (ENNReal.ofReal γ) (torusMeasure d))) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u : Euc d → ℝ, MemPeriodicW1p (ENNReal.ofReal γ) u →
        MemLp u (ENNReal.ofReal q) (torusMeasure d) ∧
        (eLpNorm u (ENNReal.ofReal q) (torusMeasure d)).toReal ≤
          C' * periodicW1pNorm d (ENNReal.ofReal γ) u := by
    intro C hC
    refine ⟨(C : ℝ), C.coe_nonneg, fun u hu ↦ ?_⟩
    obtain ⟨hmem, hbd⟩ := hC u hu
    refine ⟨hmem, ?_⟩
    have htop1 := hu.memLp.eLpNorm_lt_top.ne
    have htop2 := hu.memLp_grad.eLpNorm_lt_top.ne
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.mpr ⟨htop1, htop2⟩)) hbd
    rw [periodicW1pNorm_def]
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_add htop1 htop2] at hm
  by_cases hγd : γ < d
  · obtain ⟨C, hC⟩ := periodic_W1p_sobolev_le_of_inv_add d hγ1 ENNReal.ofReal_ne_top
      (ofReal_sobolevExp_inv_add (zero_lt_one.trans hγ) hγd) (ENNReal.ofReal_le_ofReal (hsob hγd))
    exact hret C hC
  · have hd_le : (d : ℝ) ≤ γ := not_lt.mp hγd
    by_cases hqγ : q ≤ γ
    · refine hret 1 fun u hu ↦ ?_
      refine ⟨hu.memLp.mono_exponent (ENNReal.ofReal_le_ofReal hqγ), ?_⟩
      rw [ENNReal.coe_one, one_mul]
      exact (eLpNorm_mono_exponent_torusMeasure (ENNReal.ofReal_le_ofReal hqγ)
        hu.memLp.aestronglyMeasurable).trans le_self_add
    · have hγq : γ < q := lt_of_not_ge hqγ
      rcases eq_or_lt_of_le (Nat.zero_le d) with hd0 | hdpos
      · have hd_zero : d = 0 := hd0.symm
        subst hd_zero
        refine hret 1 fun u hu ↦ ?_
        have hconst_fn : u = fun _ : Euc 0 ↦ u 0 := funext fun x ↦ by
          rw [Subsingleton.elim x 0]
        have hm_univ : torusMeasure 0 Set.univ = 1 := by
          rw [torusMeasure_eq, Measure.restrict_apply .univ, Set.univ_inter, volume_unitCube 0]
        have hμ_nz : torusMeasure 0 ≠ 0 := fun h ↦ by simp [h] at hm_univ
        have hmem_const : MemLp (fun _ : Euc 0 ↦ u 0) (ENNReal.ofReal q) (torusMeasure 0) :=
          memLp_const (u 0)
        have hmem : MemLp u (ENNReal.ofReal q) (torusMeasure 0) := hconst_fn ▸ hmem_const
        have hq_norm : eLpNorm u (ENNReal.ofReal q) (torusMeasure 0) = ‖u 0‖ₑ := by
          conv_lhs => rw [hconst_fn]
          rw [eLpNorm_const (u 0) (ENNReal.ofReal_pos.mpr hq0).ne' hμ_nz,
            hm_univ, ENNReal.one_rpow, mul_one]
        have hγ_norm : eLpNorm u (ENNReal.ofReal γ) (torusMeasure 0) = ‖u 0‖ₑ := by
          conv_lhs => rw [hconst_fn]
          rw [eLpNorm_const (u 0) (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hγ)).ne'
            hμ_nz, hm_univ, ENNReal.one_rpow, mul_one]
        refine ⟨hmem, ?_⟩
        rw [ENNReal.coe_one, one_mul, hq_norm, hγ_norm]
        exact le_self_add
      · by_cases hlt : (d : ℝ) < γ
        · let γ0 : ℝ≥0 := ⟨γ, (zero_lt_one.trans hγ).le⟩
          have hγ0_eq : (γ0 : ℝ≥0∞) = ENNReal.ofReal γ :=
            (ENNReal.ofReal_eq_coe_nnreal (zero_lt_one.trans hγ).le).symm
          have hγ0_1 : Fact (1 ≤ (γ0 : ℝ≥0∞)) := by rw [hγ0_eq]; exact hγ1
          obtain ⟨C, hC⟩ := periodic_W1p_lpInfty_le d hγ0_1 (by exact_mod_cast hlt)
          refine hret C fun u hu ↦ ?_
          have hu' : MemPeriodicW1p (γ0 : ℝ≥0∞) u := by rwa [hγ0_eq]
          obtain ⟨hmem_top, hbd⟩ := hC u hu'
          rw [hγ0_eq] at hbd
          have hmem : MemLp u (ENNReal.ofReal q) (torusMeasure d) := hmem_top.mono_exponent le_top
          exact ⟨hmem, (eLpNorm_mono_exponent_torusMeasure le_top
            hmem.aestronglyMeasurable).trans hbd⟩
        · have hd_eq : (d : ℝ) = γ := le_antisymm hd_le (not_lt.mp hlt)
          have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
            have : (1 : ℝ) < d := hd_eq ▸ hγ
            have hd_gt1 : 1 < d := by exact_mod_cast this
            exact_mod_cast hd_gt1
          let q0r : ℝ := (d : ℝ) * q / ((d : ℝ) + q)
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
          have hq0_pos : 0 < q0r := div_pos (mul_pos hd_pos hq0) (add_pos hd_pos hq0)
          have hq_gt2 : 2 < q := lt_of_le_of_lt hd2 (hd_eq ▸ hγq)
          have hq0_gt1 : 1 < q0r := by
            have hinv_lt : q0r⁻¹ < 1 := by
              rw [show q0r⁻¹ = (d : ℝ)⁻¹ + q⁻¹ from by
                dsimp only [q0r]; rw [inv_div]; field_simp [hd_pos.ne', hq0.ne']; ring]
              have h1 : (d : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ zero_lt_two hd2
              have h2 : q⁻¹ < 2⁻¹ := inv_strictAnti₀ zero_lt_two hq_gt2
              linarith
            simpa using (one_lt_inv₀ (inv_pos.mpr hq0_pos)).mpr hinv_lt
          have hq0_le_q : q0r ≤ q := by
            have hinv : q⁻¹ ≤ q0r⁻¹ := by
              rw [show q0r⁻¹ = (d : ℝ)⁻¹ + q⁻¹ from by
                dsimp only [q0r]; rw [inv_div]; field_simp [hd_pos.ne', hq0.ne']; ring]
              linarith [inv_nonneg.mpr hd_pos.le]
            exact (inv_le_inv₀ hq0 hq0_pos).mp hinv
          have hq0_le_γ : q0r ≤ γ := by
            have hinv : γ⁻¹ ≤ q0r⁻¹ := by
              rw [show q0r⁻¹ = (d : ℝ)⁻¹ + q⁻¹ from by
                dsimp only [q0r]; rw [inv_div]; field_simp [hd_pos.ne', hq0.ne']; ring, hd_eq]
              linarith [inv_nonneg.mpr hq0.le]
            exact (inv_le_inv₀ (zero_lt_one.trans hγ) hq0_pos).mp hinv
          let q0n : ℝ≥0 := ⟨q0r, hq0_pos.le⟩
          let qn : ℝ≥0 := ⟨q, hq0.le⟩
          have hq0n_eq : (q0n : ℝ≥0∞) = ENNReal.ofReal q0r :=
            (ENNReal.ofReal_eq_coe_nnreal hq0_pos.le).symm
          have hqn_eq : (qn : ℝ≥0∞) = ENNReal.ofReal q :=
            (ENNReal.ofReal_eq_coe_nnreal hq0.le).symm
          have hq0_1 : Fact (1 ≤ (q0n : ℝ≥0∞)) := by
            rw [hq0n_eq]; exact ⟨ENNReal.one_le_ofReal.mpr hq0_gt1.le⟩
          have hgap : (q0n : ℝ)⁻¹ - (qn : ℝ)⁻¹ ≤ (d : ℝ)⁻¹ := by
            change q0r⁻¹ - q⁻¹ ≤ (d : ℝ)⁻¹
            rw [show q0r⁻¹ = (d : ℝ)⁻¹ + q⁻¹ from by
              dsimp only [q0r]; rw [inv_div]; field_simp [hd_pos.ne', hq0.ne']; ring]
            linarith
          obtain ⟨C, hC⟩ := periodic_W1p_sobolev_le_of_inv_sub_inv_le hdpos hq0_1 hq0_le_q hgap
          refine hret C fun u hu ↦ ?_
          have hu_q0 : MemPeriodicW1p (q0n : ℝ≥0∞) u := by
            rw [hq0n_eq]; exact hu.mono_exponent (ENNReal.ofReal_le_ofReal hq0_le_γ)
          obtain ⟨hmem, hbd⟩ := hC u hu_q0
          rw [hqn_eq] at hmem
          rw [hqn_eq, hq0n_eq] at hbd
          refine ⟨hmem, hbd.trans ?_⟩
          have hle1 := eLpNorm_mono_exponent_torusMeasure (ENNReal.ofReal_le_ofReal hq0_le_γ)
            hu.memLp.aestronglyMeasurable
          have hle2 := eLpNorm_mono_exponent_torusMeasure (ENNReal.ofReal_le_ofReal hq0_le_γ)
            hu.memLp_grad.aestronglyMeasurable
          gcongr

end ExponentsAndHolder

/-! ### 2. Problem 1 (`Sproblem`), Operator Derivatives, and Solution Notions -/

section StationaryFramework

/-- Problem 1 (`\label{Sproblem}`) stationary second-order MFG data on `𝕋^d`. -/
structure StationaryProblem (d : ℕ) where
  /-- Admissible density domain (`(0, ∞)` or `[0, ∞)`). -/
  E : DensityDomain
  /-- Periodic scalar diffusion coefficient `a : 𝕋^d → ℝ`. -/
  a : Euc d → ℝ
  /-- Spatially periodic Hamiltonian `H(x, p, m)`. -/
  H : Euc d → Euc d → ℝ → ℝ
  ha : IsPeriodicContDiff 2 a
  ha_pos : ∀ x : Euc d, 0 < a x
  hH_cd : ContDiffOn ℝ 2 (fun z : Euc d × Euc d × ℝ ↦ H z.1 z.2.1 z.2.2)
    (Set.univ ×ˢ Set.univ ×ˢ E.set)
  hH_per : ∀ (x p : Euc d) (m : ℝ) (k : Fin d → ℤ), H (x + intVec k) p m = H x p m

namespace StationaryProblem

/-- `D_p H(x, p, m)` as the Euclidean gradient with respect to `p ∈ ℝ^d`. -/
@[expose] def gradP {d : ℕ} (P : StationaryProblem d) (x p : Euc d) (m : ℝ) : Euc d :=
  ∇ (fun q ↦ P.H x q m) p

/-- `D_m H(x, p, m)` as the derivative with respect to `m ∈ ℝ`. -/
@[expose] def derivM {d : ℕ} (P : StationaryProblem d) (x p : Euc d) (m : ℝ) : ℝ :=
  deriv (fun s ↦ P.H x p s) m

/-- `D^2_{pp} H(x, p, m)` as the Fréchet derivative of `p ↦ D_p H(x, p, m)`. -/
@[expose] def hessPP {d : ℕ} (P : StationaryProblem d) (x p : Euc d) (m : ℝ) :
    Euc d →L[ℝ] Euc d :=
  fderiv ℝ (fun q ↦ P.gradP x q m) p

/-- `D^2_{pm} H(x, p, m)` as the derivative with respect to `m` of `D_p H(x, p, m)`. -/
@[expose] def derivPM {d : ℕ} (P : StationaryProblem d) (x p : Euc d) (m : ℝ) : Euc d :=
  deriv (fun s ↦ P.gradP x p s) m

private def uncurryH {d : ℕ} (P : StationaryProblem d) : Euc d × Euc d × ℝ → ℝ :=
  fun z ↦ P.H z.1 z.2.1 z.2.2

private def inP {d : ℕ} : Euc d →L[ℝ] Euc d × Euc d × ℝ :=
  (0 : Euc d →L[ℝ] Euc d).prod ((ContinuousLinearMap.id ℝ (Euc d)).prod (0 : Euc d →L[ℝ] ℝ))

private lemma uniqueDiffOn_domain (d : ℕ) (E : DensityDomain) :
    UniqueDiffOn ℝ ((Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ E.set) := by
  have hE : UniqueDiffOn ℝ E.set := by
    cases E
    · exact isOpen_Ioi.uniqueDiffOn
    · exact uniqueDiffOn_Ici 0
  exact UniqueDiffOn.prod uniqueDiffOn_univ (UniqueDiffOn.prod uniqueDiffOn_univ hE)

theorem contDiffAt_uncurryH_of_pos {d : ℕ} (P : StationaryProblem d)
    (x p : Euc d) {m : ℝ} (hm : 0 < m) :
    ContDiffAt ℝ 2 (fun z : Euc d × Euc d × ℝ ↦ P.H z.1 z.2.1 z.2.2) (x, p, m) := by
  have hopen : IsOpen ((Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ Set.Ioi (0 : ℝ)) :=
    isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi)
  have hsub : (Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ Set.Ioi (0 : ℝ) ⊆
      (Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ P.E.set := by
    intro ⟨y, q, s⟩ ⟨_, _, hs⟩
    refine ⟨trivial, trivial, ?_⟩
    cases P.E
    · exact hs
    · exact hs.le
  exact P.hH_cd.contDiffAt (Filter.mem_of_superset
    (hopen.mem_nhds ⟨Set.mem_univ x, Set.mem_univ p, hm⟩) hsub)

private lemma gradP_eq_within {d : ℕ} (P : StationaryProblem d) {x p : Euc d} {m : ℝ}
    (hm : m ∈ P.E.set) :
    P.gradP x p m =
      (InnerProductSpace.toDual ℝ (Euc d)).symm
        ((fderivWithin ℝ (uncurryH P)
          ((Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ P.E.set) (x, p, m)).comp
          (inP (d := d))) := by
  let T : Set (Euc d × Euc d × ℝ) :=
    (Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ P.E.set
  have hz : (x, p, m) ∈ T := ⟨trivial, trivial, hm⟩
  have hdf : HasFDerivWithinAt (uncurryH P) (fderivWithin ℝ (uncurryH P) T (x, p, m)) T
      (x, p, m) :=
    (P.hH_cd.differentiableOn (by decide) _ hz).hasFDerivWithinAt
  have hcomp : HasFDerivAt (fun q : Euc d ↦ (x, q, m)) (inP (d := d)) p :=
    (hasFDerivAt_const x p).prodMk ((hasFDerivAt_id p).prodMk (hasFDerivAt_const m p))
  have h_mem : ∀ᶠ q in 𝓝 p, (x, q, m) ∈ T :=
    Filter.Eventually.of_forall fun q ↦ ⟨Set.mem_univ x, Set.mem_univ q, hm⟩
  have hf : HasFDerivAt (fun q : Euc d ↦ P.H x q m)
      ((fderivWithin ℝ (uncurryH P) T (x, p, m)).comp (inP (d := d))) p :=
    HasFDerivWithinAt.comp_hasFDerivAt_of_eq
      (f := fun q : Euc d ↦ (x, q, m)) (g := uncurryH P) p hdf hcomp h_mem rfl
  rw [gradP, gradient, hf.fderiv]

theorem isUnitPeriodic_gradP {d : ℕ} (P : StationaryProblem d) (x p : Euc d) (m : ℝ)
    (k : Fin d → ℤ) : P.gradP (x + intVec k) p m = P.gradP x p m := by
  simp only [gradP]
  congr 1
  funext q
  exact P.hH_per x q m k

theorem contDiffOn_gradP {d : ℕ} (P : StationaryProblem d) :
    ContDiffOn ℝ 1 (fun z : Euc d × Euc d × ℝ ↦ P.gradP z.1 z.2.1 z.2.2)
      ((Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ P.E.set) := by
  let T : Set (Euc d × Euc d × ℝ) :=
    (Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ P.E.set
  have hfd : ContDiffOn ℝ 1 (fderivWithin ℝ (uncurryH P) T) T :=
    P.hH_cd.fderivWithin (uniqueDiffOn_domain d P.E) (m := 1) le_rfl
  let Φ : (Euc d × Euc d × ℝ →L[ℝ] ℝ) →L[ℝ] Euc d :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℝ (Euc d) (Euc d × Euc d × ℝ) ℝ |>.flip inP)
  have hΦ := Φ.contDiff.comp_contDiffOn hfd
  refine hΦ.congr fun z hz ↦ ?_
  dsimp only [Function.comp_def, Φ]
  exact P.gradP_eq_within hz.2.2

theorem isPeriodicContDiff_comp_H {d : ℕ} (P : StationaryProblem d)
    {η v : Euc d → ℝ} (hη : IsPeriodicContDiff 1 η) (hη_mem : ∀ x, η x ∈ P.E.set)
    (hv : IsPeriodicContDiff 2 v) :
    IsPeriodicContDiff 0 (fun x ↦ P.H x (∇ v x) (η x)) := by
  refine ⟨?_, fun x k ↦ ?_⟩
  · have hpair : ContDiff ℝ 0 (fun x : Euc d ↦ (x, ∇ v x, η x)) :=
      contDiff_id.prodMk ((hv.of_le (by simp)).gradient_of_one.1.prodMk (hη.1.of_le bot_le))
    have hcd0 : ContDiffOn ℝ 0 (uncurryH P)
        ((Set.univ : Set (Euc d)) ×ˢ (Set.univ : Set (Euc d)) ×ˢ P.E.set) :=
      P.hH_cd.of_le bot_le
    exact hcd0.comp_contDiff hpair fun x ↦ ⟨trivial, trivial, hη_mem x⟩
  · dsimp only
    rw [hv.2.gradient_periodic x k, hη.2 x k, P.hH_per x _ _ k]

theorem isPeriodicContDiff_comp_mul_gradP {d : ℕ} (P : StationaryProblem d)
    {η v : Euc d → ℝ} (hη : IsPeriodicContDiff 2 η) (hη_mem : ∀ x, η x ∈ P.E.set)
    (hv : IsPeriodicContDiff 3 v) :
    IsPeriodicContDiff 1 (fun x ↦ η x • P.gradP x (∇ v x) (η x)) := by
  refine ⟨?_, fun x k ↦ ?_⟩
  · have hpair : ContDiff ℝ 1 (fun x : Euc d ↦ (x, ∇ v x, η x)) := by
      have hv1 : IsPeriodicContDiff (1 + 1) v := hv.of_le (by norm_cast)
      exact contDiff_id.prodMk ((hv1.gradient_periodic).1.prodMk (hη.1.of_le (by simp)))
    have hgrad : ContDiff ℝ 1 (fun x ↦ P.gradP x (∇ v x) (η x)) :=
      P.contDiffOn_gradP.comp_contDiff hpair fun x ↦ ⟨trivial, trivial, hη_mem x⟩
    exact (hη.1.of_le (by simp)).smul hgrad
  · dsimp only
    rw [hη.2 x k, hv.2.gradient_periodic x k, P.isUnitPeriodic_gradP]

end StationaryProblem

/-- **Definition 1.3 (`\label{def:strongsol-S}`)**: strong solution `(m, u) ∈ W^{1,r₁} × W^{1,γ₁}`
to Problem 1 (`\eqref{SMFG2}` in `𝒟'(𝕋^d)`). -/
@[expose] def IsStationaryStrongSol {d : ℕ} (P : StationaryProblem d) (r₁ γ₁ : ℝ)
    (m u : Euc d → ℝ) : Prop :=
  MemPeriodicW1p (ENNReal.ofReal r₁) m ∧
  MemPeriodicW1p (ENNReal.ofReal γ₁) u ∧
  (∀ᵐ x ∂torusMeasure d, m x ∈ P.E.set) ∧
  Integrable (fun x ↦ P.H x (periodicWeakGrad u x) (m x)) (torusMeasure d) ∧
  Integrable (fun x ↦ m x • P.gradP x (periodicWeakGrad u x) (m x)) (torusMeasure d) ∧
  (∀ φ : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
    ∫ x in unitCube d, (-u x * φ x + u x * Δ (fun y ↦ P.a y * φ y) x -
      P.H x (periodicWeakGrad u x) (m x) * φ x) = 0) ∧
  (∀ ψ : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
    ∫ x in unitCube d, ((m x - 1) * ψ x - (P.a x * m x) * Δ ψ x +
      ⟪m x • P.gradP x (periodicWeakGrad u x) (m x), ∇ ψ x⟫_ℝ) = 0)

/-- **Definition 1.4 (`\label{def:weaksol}`)**: weak solution `(m_t, u_t) ∈ L^r × W^{1,γ}`
to Problem 1 (`\eqref{weaksol}`). -/
@[expose] def IsStationaryWeakSol {d : ℕ} (P : StationaryProblem d) (r γ : ℝ)
    (m_t u_t : Euc d → ℝ) : Prop :=
  MemLp m_t (ENNReal.ofReal r) (torusMeasure d) ∧
  MemPeriodicW1p (ENNReal.ofReal γ) u_t ∧
  (∀ᵐ x ∂torusMeasure d, 0 ≤ m_t x) ∧
  ∀ (η v : Euc d → ℝ),
    IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) η →
    (∀ x : Euc d, η x ∈ P.E.set) →
    IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) v →
    0 ≤ ∫ x in unitCube d,
      ((η x - m_t x) * (-v x + P.a x * Δ v x - P.H x (∇ v x) (η x)) +
        (v x - u_t x) * (η x - 1 - Δ (fun y ↦ P.a y * η y) x -
          spatialDiv (fun y ↦ η y • P.gradP y (∇ v y) (η y)) x))

private lemma deriv2_nonneg_of_isLocalMin {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hmin : IsLocalMin g 0) : 0 ≤ deriv (deriv g) 0 := by
  by_contra hlt
  push Not at hlt
  have h0 : deriv g 0 = 0 := hmin.deriv_eq_zero
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hg'1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv.mp hg).2.2
  have hg'd : Differentiable ℝ (deriv g) := hg'1.differentiable one_ne_zero
  have hcont : ContinuousAt (deriv (deriv g)) 0 := (hg'1.continuous_deriv le_rfl).continuousAt
  obtain ⟨δ₁, hδ₁, hneg⟩ := Metric.continuousAt_iff.mp hcont _ (neg_pos.mpr hlt)
  obtain ⟨δ₂, hδ₂, hge⟩ := Metric.eventually_nhds_iff.mp hmin
  let t : ℝ := min δ₁ δ₂ / 2
  have ht0 : 0 < t := half_pos (lt_min hδ₁ hδ₂)
  have hts1 : t < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
  have hts2 : t < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
  have hgt0 : g 0 ≤ g t := hge (by simpa [Real.dist_eq, abs_of_pos ht0] using hts2)
  obtain ⟨c, ⟨hc0, hct⟩, hmc⟩ := exists_deriv_eq_slope g ht0 hg1.continuous.continuousOn
    hg1.differentiableOn
  have hderiv_pos : 0 ≤ deriv g c := by
    rw [hmc]
    exact div_nonneg (sub_nonneg.mpr hgt0) (sub_nonneg.mpr ht0.le)
  obtain ⟨ξ, ⟨hξ0, hξc⟩, hmc2⟩ := exists_deriv_eq_slope (deriv g) hc0
    hg'd.continuous.continuousOn hg'd.differentiableOn
  have hξ_lt : dist ξ 0 < δ₁ := by
    have hξt : ξ < t := hξc.trans hct
    simpa [Real.dist_eq, abs_of_pos hξ0] using hξt.trans hts1
  have hξ_neg : deriv (deriv g) ξ < 0 := by
    have := hneg hξ_lt
    rw [Real.dist_eq, abs_lt] at this
    linarith
  have hderiv_neg : deriv g c < 0 := by
    have : (deriv g c - deriv g 0) / (c - 0) = deriv (deriv g) ξ := hmc2.symm
    rw [h0, sub_zero, sub_zero, div_eq_iff hc0.ne'] at this
    nlinarith [hc0]
  linarith

private lemma line_deriv_eq_partialDeriv {d : ℕ} {f : Euc d → ℝ}
    (hf : Differentiable ℝ f) (x₀ : Euc d) (i : Fin d) (t : ℝ) :
    deriv (fun s ↦ f (x₀ + s • EuclideanSpace.single i (1 : ℝ))) t =
      partialDeriv i f (x₀ + t • EuclideanSpace.single i (1 : ℝ)) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) t := by
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ)) |>.const_add x₀
  have hcomp := (hf (x₀ + t • EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hlin
  simpa only [Function.comp_def, partialDeriv_apply] using hcomp.deriv

/-- **Remark `rmk:onlbm0` (Stationary)**: any nonnegative `C^2` periodic classical solution
`(m, u)` of the stationary Fokker–Planck equation in `\eqref{SMFG2}` is strictly positive
everywhere on `𝕋^d`, hence uniformly bounded away from zero. -/
theorem classical_strongSol_pos_of_stationary {d : ℕ} (P : StationaryProblem d)
    {m u : Euc d → ℝ} (hm : IsPeriodicContDiff 2 m) (hm_mem : ∀ x, m x ∈ P.E.set)
    (hu : IsPeriodicContDiff 2 u)
    (hfp : ∀ x : Euc d, m x - Δ (fun y ↦ P.a y * m y) x -
      spatialDiv (fun y ↦ m y • P.gradP y (∇ u y) (m y)) x = 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : Euc d, c₀ ≤ m x := by
  have hm_nonneg : ∀ x, 0 ≤ m x := fun x ↦ DensityDomain.nonneg_of_mem (hm_mem x)
  have hm_pos : ∀ x₀ : Euc d, 0 < m x₀ := by
    intro x₀
    by_contra hx0
    have hm0 : m x₀ = 0 := le_antisymm (not_lt.mp hx0) (hm_nonneg x₀)
    have hmin : IsLocalMin m x₀ :=
      Eventually.of_forall fun y ↦ by rw [hm0]; exact hm_nonneg y
    have hfd0 : fderiv ℝ m x₀ = 0 := hmin.fderiv_eq_zero
    have hgrad0 : ∇ m x₀ = 0 := by simp [gradient, hfd0]
    have hpd0 : ∀ i : Fin d, 0 ≤ partialDeriv i (partialDeriv i m) x₀ := fun i ↦ by
      let γ : ℝ → Euc d := fun t ↦ x₀ + t • EuclideanSpace.single i (1 : ℝ)
      have hγ_cd : ContDiff ℝ 2 γ :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hg_cd : ContDiff ℝ 2 (m ∘ γ) := hm.1.comp hγ_cd
      have hg_min : IsLocalMin (m ∘ γ) 0 :=
        Eventually.of_forall fun t ↦ by
          change m (γ 0) ≤ m (γ t)
          simp only [γ, zero_smul, add_zero, hm0]
          exact hm_nonneg _
      have h2 := deriv2_nonneg_of_isLocalMin hg_cd hg_min
      have hm1 : Differentiable ℝ m := hm.1.differentiable (by simp)
      have hm_pd : Differentiable ℝ (partialDeriv i m) := by
        have hpd_cd : ContDiff ℝ 1 (partialDeriv i m) :=
          (hm.partialDeriv_periodic (n := 1) i).1
        exact hpd_cd.differentiable one_ne_zero
      have hlin1 : deriv (m ∘ γ) = fun t ↦ partialDeriv i m (γ t) :=
        funext fun t ↦ line_deriv_eq_partialDeriv hm1 x₀ i t
      rw [hlin1, line_deriv_eq_partialDeriv hm_pd x₀ i 0] at h2
      simpa [γ] using h2
    have hlap_nn : 0 ≤ Δ m x₀ := by
      rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hm.1.contDiffAt)]
      exact Finset.sum_nonneg fun i _ ↦ hpd0 i
    have hpd_m0 : ∀ i : Fin d, partialDeriv i m x₀ = 0 := fun i ↦ by
      simp [partialDeriv_apply, hfd0]
    have hlap_am : Δ (fun y ↦ P.a y * m y) x₀ = P.a x₀ * Δ m x₀ := by
      have ha2 : ContDiffAt ℝ 2 P.a x₀ := P.ha.1.contDiffAt
      have hm2 : ContDiffAt ℝ 2 m x₀ := hm.1.contDiffAt
      have ha1 : Differentiable ℝ P.a := P.ha.1.differentiable (by simp)
      have hm1 : Differentiable ℝ m := hm.1.differentiable (by simp)
      have hpa1 : ∀ i, Differentiable ℝ (partialDeriv i P.a) := fun i ↦
        (P.ha.partialDeriv_periodic (n := 1) i).1.differentiable one_ne_zero
      have hpm1 : ∀ i, Differentiable ℝ (partialDeriv i m) := fun i ↦
        (hm.partialDeriv_periodic (n := 1) i).1.differentiable one_ne_zero
      rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (ha2.mul hm2),
        laplacian_eq_sum_partialDeriv_of_contDiffAt hm2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq1 : partialDeriv i (fun y ↦ P.a y * m y) =
          fun y ↦ partialDeriv i P.a y * m y + P.a y * partialDeriv i m y :=
        funext fun y ↦ partialDeriv_fun_mul i (ha1 y) (hm1 y)
      rw [heq1, partialDeriv_add i ((hpa1 i x₀).fun_mul (hm1 x₀)) ((ha1 x₀).fun_mul (hpm1 i x₀)),
        partialDeriv_fun_mul i (hpa1 i x₀) (hm1 x₀),
        partialDeriv_fun_mul i (ha1 x₀) (hpm1 i x₀), hm0, hpd_m0 i]
      ring
    have hdiv_0 : spatialDiv (fun y ↦ m y • P.gradP y (∇ u y) (m y)) x₀ = 0 := by
      have hpair : ContDiff ℝ 1 (fun y : Euc d ↦ (y, ∇ u y, m y)) := by
        have hu1 : IsPeriodicContDiff (1 + 1) u := hu.of_le (by norm_cast)
        exact contDiff_id.prodMk ((hu1.gradient_periodic).1.prodMk (hm.1.of_le (by simp)))
      have hG : ContDiff ℝ 1 (fun y ↦ P.gradP y (∇ u y) (m y)) :=
        P.contDiffOn_gradP.comp_contDiff hpair fun y ↦ ⟨trivial, trivial, hm_mem y⟩
      rw [spatialDiv_smul (hm.1.differentiable (by simp) x₀)
          (hG.differentiable one_ne_zero x₀), spatialGrad_eq_gradient, hgrad0, hm0]
      simp
    have hfp0 := hfp x₀
    rw [hm0, hlap_am, hdiv_0] at hfp0
    linarith [mul_nonneg (P.ha_pos x₀).le hlap_nn]
  exact uniform_pos_min_of_isPeriodicContDiff (hm.of_le bot_le) hm_pos

end StationaryFramework

/-! ### 3. Standing Assumptions (2.1–2.13), Remark 2.5, and Example 2.3 -/

section StationaryAssumptions

/-- **Assumption 2.1 (`\label{2.1}`)**: weak exponents `(r, γ)` and strong exponents `(r₁, γ₁)`
satisfy `1 < r ≤ r₁ < ∞` and `1 < γ ≤ γ₁ < ∞`. -/
@[expose] def Assump2_1 (r γ r₁ γ₁ : ℝ) : Prop :=
  (1 < r ∧ r ≤ r₁) ∧ (1 < γ ∧ γ ≤ γ₁)

/-- **Assumption 2.2 (`\label{2.2}`)**: the strong density `m` has uniform positive essential
lower bound `essinf m ≥ c₀ > 0`. -/
@[expose] def Assump2_2 {d : ℕ} (m : Euc d → ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᵐ x ∂torusMeasure d, c₀ ≤ m x

/-- **Assumption 2.4 (`\label{2.4}`, stationary case)**: `L^{r'}`/`L^{γ'}` boundedness of
`H(·, Dv, η)` and `η D_p H(·, Dv, η)` and smooth positive `C^∞_per` approximation on a
`W^{1,r₁} × W^{1,γ₁}`-neighborhood of `(m, u)`, including `W^{2,r'}` convergence when
`v ∈ W^{2,r'}`. -/
@[expose] def StatAssump24 {d : ℕ} (P : StationaryProblem d) (r γ r₁ γ₁ : ℝ)
    (m u : Euc d → ℝ) : Prop :=
  ∃ ε₀ > 0, ∀ (η v : Euc d → ℝ),
    MemPeriodicW1p (ENNReal.ofReal r₁) η →
    MemPeriodicW1p (ENNReal.ofReal γ₁) v →
    periodicW1pNorm d (ENNReal.ofReal r₁) (fun x ↦ m x - η x) +
        periodicW1pNorm d (ENNReal.ofReal γ₁) (fun x ↦ u x - v x) ≤ ε₀ →
    (∃ cη > 0, ∀ᵐ x ∂torusMeasure d, cη ≤ η x) →
    MemLp (fun x ↦ P.H x (periodicWeakGrad v x) (η x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ∧
    MemLp (fun x ↦ η x • P.gradP x (periodicWeakGrad v x) (η x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d) ∧
    ∃ (ηk vk : ℕ → Euc d → ℝ),
      (∀ k, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (ηk k) ∧ (∀ x, 0 < ηk k x) ∧
        IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) (vk k)) ∧
      Tendsto (fun k ↦ periodicW1pNorm d (ENNReal.ofReal r₁) (fun x ↦ ηk k x - η x))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ periodicW1pNorm d (ENNReal.ofReal γ₁) (fun x ↦ vk k x - v x))
        atTop (𝓝 0) ∧
      (MemPeriodicW2p (ENNReal.ofReal (Real.conjExponent r)) v →
        Tendsto (fun k ↦ periodicW2pNorm d (ENNReal.ofReal (Real.conjExponent r))
          (fun x ↦ vk k x - v x)) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ eLpNorm
        (fun x ↦ P.H x (∇ (vk k) x) (ηk k x) - P.H x (periodicWeakGrad v x) (η x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ eLpNorm
        (fun x ↦ ηk k x • P.gradP x (∇ (vk k) x) (ηk k x) -
          η x • P.gradP x (periodicWeakGrad v x) (η x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)) atTop (𝓝 0)

/-- **Assumption 2.10 (`\label{2.10}`, stationary case)**: `L^{r'}` and `L^{γ'}` convergence
of the first and second derivatives of `H` along `C^2` perturbations `(m + ε η̄, u + ε v̄)`. -/
@[expose] def StatAssump210 {d : ℕ} (P : StationaryProblem d) (r γ : ℝ)
    (m u : Euc d → ℝ) : Prop :=
  ∀ (ηbar vbar : Euc d → ℝ), IsPeriodicContDiff 2 ηbar → IsPeriodicContDiff 2 vbar →
    ∃ epsBar > 0,
      let mEps : ℝ → Euc d → ℝ := fun ε x ↦ m x + ε * ηbar x
      let DuEps : ℝ → Euc d → Euc d := fun ε x ↦ periodicWeakGrad u x + ε • ∇ vbar x
      (∀ ε : ℝ, |ε| ≤ epsBar → ∀ᵐ x ∂torusMeasure d, 0 < mEps ε x) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ P.gradP x (DuEps ε x) (mEps ε x) - P.gradP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ P.gradP x (DuEps ε x) (mEps ε x) - P.gradP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ P.derivM x (DuEps ε x) (mEps ε x) - P.derivM x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ mEps ε x • P.hessPP x (DuEps ε x) (mEps ε x) -
          m x • P.hessPP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ mEps ε x • P.derivPM x (DuEps ε x) (mEps ε x) -
          m x • P.derivPM x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)) (𝓝 0) (𝓝 0)

/-- **Assumption 4 (`\label{2.10}`, `arXiv:2604.00681v2` stationary case)**:
for all `C^2` periodic `(η̄, v̄)`, there exists `0 < ε̄ ≤ ε₀` such that `m + ε η̄ ≥ c₀ / 2` a.e.
for `|ε| ≤ ε̄` and the first/second derivatives of `H` converge in `L^{r'}` and `L^{γ'}` as
`ε → 0`. -/
@[expose] def StatAssump210V2 {d : ℕ} (P : StationaryProblem d) (r γ c₀ ε₀ : ℝ)
    (m u : Euc d → ℝ) : Prop :=
  ∀ (ηbar vbar : Euc d → ℝ), IsPeriodicContDiff 2 ηbar → IsPeriodicContDiff 2 vbar →
    ∃ epsBar, 0 < epsBar ∧ epsBar ≤ ε₀ ∧
      let mEps : ℝ → Euc d → ℝ := fun ε x ↦ m x + ε * ηbar x
      let DuEps : ℝ → Euc d → Euc d := fun ε x ↦ periodicWeakGrad u x + ε • ∇ vbar x
      (∀ ε : ℝ, |ε| ≤ epsBar → ∀ᵐ x ∂torusMeasure d, c₀ / 2 ≤ mEps ε x) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ P.gradP x (DuEps ε x) (mEps ε x) - P.gradP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ P.gradP x (DuEps ε x) (mEps ε x) - P.gradP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ P.derivM x (DuEps ε x) (mEps ε x) - P.derivM x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ mEps ε x • P.hessPP x (DuEps ε x) (mEps ε x) -
          m x • P.hessPP x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)) (𝓝 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ eLpNorm
        (fun x ↦ mEps ε x • P.derivPM x (DuEps ε x) (mEps ε x) -
          m x • P.derivPM x (periodicWeakGrad u x) (m x))
        (ENNReal.ofReal (Real.conjExponent γ)) (torusMeasure d)) (𝓝 0) (𝓝 0)

/-- Equivalence between `StatAssump210` and the `arXiv:2604.00681v2` statement `StatAssump210V2`
under `c₀ > 0`, `m ≥ c₀` a.e., and `ε₀ > 0`. -/
theorem statAssump210_iff_v2 {d : ℕ} {P : StationaryProblem d} {r γ c₀ ε₀ : ℝ}
    {m u : Euc d → ℝ} (hc₀ : 0 < c₀)
    (hm_lb : ∀ᵐ x ∂torusMeasure d, c₀ ≤ m x) (hε₀ : 0 < ε₀) :
    StatAssump210 P r γ m u ↔ StatAssump210V2 P r γ c₀ ε₀ m u := by
  constructor
  · intro h10 ηbar vbar hη hv
    obtain ⟨epsBar, heps_pos, _, h1, h2, h3, h4, h5⟩ := h10 ηbar vbar hη hv
    obtain ⟨M, hM0, hM⟩ := hη.bounded
    let δ : ℝ := min epsBar (min ε₀ (c₀ / (2 * (M + 1))))
    have hδ_pos : 0 < δ := lt_min heps_pos (lt_min hε₀ (div_pos hc₀ (by positivity)))
    refine ⟨δ, hδ_pos, (min_le_right _ _).trans (min_le_left _ _), fun ε hε ↦ ?_,
      h1, h2, h3, h4, h5⟩
    have hε_bd : |ε| ≤ c₀ / (2 * (M + 1)) :=
      hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    filter_upwards [hm_lb] with x hmx
    have hηx : |ηbar x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
    have hprod : |ε * ηbar x| ≤ c₀ / 2 := by
      calc |ε * ηbar x| = |ε| * |ηbar x| := abs_mul ε (ηbar x)
        _ ≤ (c₀ / (2 * (M + 1))) * M :=
          mul_le_mul hε_bd hηx (abs_nonneg _) (div_nonneg hc₀.le (by positivity))
        _ ≤ (c₀ / (2 * (M + 1))) * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc₀.le (by positivity))
        _ = c₀ / 2 := by field_simp [show (M + 1 : ℝ) ≠ 0 by linarith]
    linarith [neg_abs_le (ε * ηbar x)]
  · intro h10v2 ηbar vbar hη hv
    obtain ⟨epsBar, heps_pos, _, hlb, h1, h2, h3, h4, h5⟩ := h10v2 ηbar vbar hη hv
    refine ⟨epsBar, heps_pos, fun ε hε ↦ ?_, h1, h2, h3, h4, h5⟩
    filter_upwards [hlb ε hε] with x hx
    linarith

/-- **Assumption 2.9 (`\label{2.9}`)**: if `γ < d`, then `r' ≤ γ*`. -/
@[expose] def Assump29 (d : ℕ) (r γ : ℝ) : Prop :=
  γ < (d : ℝ) → Real.conjExponent r ≤ sobolevExp d γ

/-- Auxiliary exponent `q₁` in Assumption 2.12: `1/r + 1/γ + 1/q₁ = 1`. -/
@[expose] def statQ1 (r γ : ℝ) : ℝ := (1 - r⁻¹ - γ⁻¹)⁻¹

/-- Auxiliary exponent `q₂` in Assumption 2.12: `2/r + 1/q₂ = 1`. -/
@[expose] def statQ2 (r : ℝ) : ℝ := (1 - 2 * r⁻¹)⁻¹

/-- Auxiliary exponent `q₃` in Assumption 2.12: `2/r + 1/γ + 1/q₃ = 1`. -/
@[expose] def statQ3 (r γ : ℝ) : ℝ := (1 - 2 * r⁻¹ - γ⁻¹)⁻¹

/-- Auxiliary exponent `q₄` in Assumption 2.12: `1/r + 2/γ + 1/q₄ = 1`. -/
@[expose] def statQ4 (r γ : ℝ) : ℝ := (1 - r⁻¹ - 2 * γ⁻¹)⁻¹

/-- **Assumption 2.12 (`\label{2.12}`, stationary case)**: superquadratic exponent conditions
`\eqref{superQ}` and `L^{q_i}` integrability of the first/second derivatives of `H` at `(Du, m)`. -/
@[expose] def StatAssump212 {d : ℕ} (P : StationaryProblem d) (r γ : ℝ)
    (m u : Euc d → ℝ) : Prop :=
  (2 / r + 1 / γ < 1 ∧ 1 / r + 2 / γ < 1) ∧
  MemLp (fun x ↦ P.gradP x (periodicWeakGrad u x) (m x))
    (ENNReal.ofReal (statQ1 r γ)) (torusMeasure d) ∧
  MemLp (fun x ↦ P.derivM x (periodicWeakGrad u x) (m x))
    (ENNReal.ofReal (statQ2 r)) (torusMeasure d) ∧
  MemLp (fun x ↦ P.hessPP x (periodicWeakGrad u x) (m x))
    (ENNReal.ofReal (statQ4 r γ)) (torusMeasure d) ∧
  MemLp (fun x ↦ P.derivPM x (periodicWeakGrad u x) (m x))
    (ENNReal.ofReal (statQ3 r γ)) (torusMeasure d)

/-- **Assumption 2.13 (`\label{2.13}`, stationary case)**: strict differential monotonicity
quadratic form along the strong solution `(m, u)` with a.e. positive weight `ω : 𝕋^d → (0, ∞)`. -/
@[expose] def StatAssump213 {d : ℕ} (P : StationaryProblem d) (m u : Euc d → ℝ) : Prop :=
  ∃ wt : Euc d → ℝ, Measurable wt ∧ (∀ᵐ x ∂torusMeasure d, 0 < wt x) ∧
    ∀ᵐ x ∂torusMeasure d, ∀ (p : Euc d) (s : ℝ),
      wt x * (‖p‖ ^ 2 + s ^ 2) ≤
        m x * ⟪P.hessPP x (periodicWeakGrad u x) (m x) p, p⟫_ℝ +
          m x * ⟪P.derivPM x (periodicWeakGrad u x) (m x), p⟫_ℝ * s -
          P.derivM x (periodicWeakGrad u x) (m x) * s ^ 2

private lemma periodicW1pNorm_sub_self {d : ℕ} (p : ℝ≥0∞) (f : Euc d → ℝ) :
    periodicW1pNorm d p (fun x ↦ f x - f x) = 0 := by
  have hz : (fun x ↦ f x - f x) = fun _ : Euc d ↦ (0 : ℝ) := funext fun _ ↦ sub_self _
  have hwg0 : periodicWeakGrad (fun _ : Euc d ↦ (0 : ℝ)) =ᵐ[torusMeasure d] 0 :=
    (hasPeriodicWeakGrad_const (0 : ℝ)).periodicWeakGrad_ae_eq
  rw [periodicW1pNorm_def, hz, eLpNorm_congr_ae hwg0,
    show (fun _ : Euc d ↦ (0 : ℝ)) = (0 : Euc d → ℝ) from rfl,
    eLpNorm_zero, eLpNorm_zero, ENNReal.toReal_zero, add_zero]

/-- **Remark 2.5 (`\label{2.5}`, stationary case)**: under Assumptions 2.1, 2.2, 2.4, and 2.9,
any strong solution `(m, u)` satisfies `u ∈ W^{2,r'}(𝕋^d)` and `-u + a Δ_w u - H(·, Du, m) = 0`
almost everywhere on `𝕋^d`. -/
theorem stationary_strongSol_memPeriodicW2p {d : ℕ} {P : StationaryProblem d} {r γ r₁ γ₁ : ℝ}
    {m u : Euc d → ℝ} (h1 : Assump2_1 r γ r₁ γ₁) (h2 : Assump2_2 m)
    (h4 : StatAssump24 P r γ r₁ γ₁ m u) (h9 : Assump29 d r γ)
    (hstrong : IsStationaryStrongSol P r₁ γ₁ m u) :
    MemPeriodicW2p (ENNReal.ofReal (Real.conjExponent r)) u ∧
      (fun x ↦ -u x + P.a x * periodicWeakLaplacian u x -
        P.H x (periodicWeakGrad u x) (m x)) =ᵐ[torusMeasure d] 0 := by
  rcases hstrong with ⟨hm_w1p, hu_w1p, _, _, _, hhj, _⟩
  let r' := Real.conjExponent r
  have hr'1 : 1 < r' := one_lt_conjExponent h1.1.1
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hpr'1 : 1 < ENNReal.ofReal r' := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hr'0).mpr hr'1
  have hu_γ : MemPeriodicW1p (ENNReal.ofReal γ) u :=
    hu_w1p.mono_exponent (ENNReal.ofReal_le_ofReal h1.2.2)
  obtain ⟨_, _, hsob⟩ := exists_eLpNorm_le_periodicW1p_of_sobolev h1.2.1 hr'0 h9
  have hu_mem : MemLp u (ENNReal.ofReal r') (torusMeasure d) := (hsob u hu_γ).1
  obtain ⟨ε₀, hε₀, h4spec⟩ := h4
  have hnorm0 : periodicW1pNorm d (ENNReal.ofReal r₁) (fun x ↦ m x - m x) +
      periodicW1pNorm d (ENNReal.ofReal γ₁) (fun x ↦ u x - u x) ≤ ε₀ := by
    rw [periodicW1pNorm_sub_self, periodicW1pNorm_sub_self, add_zero]
    exact hε₀.le
  obtain ⟨hH_mem, _⟩ := h4spec m u hm_w1p hu_w1p hnorm0 h2
  let g : Euc d → ℝ := fun x ↦ u x + P.H x (periodicWeakGrad u x) (m x)
  have hg_mem : MemLp g (ENNReal.ofReal r') (torusMeasure d) := hu_mem.add hH_mem
  have hweak : ∀ φ : Euc d → ℝ, IsPeriodicContDiff ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      ∫ x in unitCube d, u x * Δ (fun y ↦ P.a y * φ y) x = ∫ x in unitCube d, g x * φ x := by
    intro φ hφ
    have hφ0 : IsPeriodicContDiff 0 φ := hφ.of_le bot_le
    have hφ2 : IsPeriodicContDiff 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have haφ2 : IsPeriodicContDiff 2 (fun y ↦ P.a y * φ y) := P.ha.mul hφ2
    have hu_int : Integrable u (torusMeasure d) :=
      memLp_one_iff_integrable.mp (hu_mem.mono_exponent (ENNReal.one_le_ofReal.mpr hr'1.le))
    have hH_int : Integrable (fun x ↦ P.H x (periodicWeakGrad u x) (m x)) (torusMeasure d) :=
      memLp_one_iff_integrable.mp (hH_mem.mono_exponent (ENNReal.one_le_ofReal.mpr hr'1.le))
    have hint_lap : Integrable (fun x ↦ u x * Δ (fun y ↦ P.a y * φ y) x)
        (torusMeasure d) := by
      simpa only [smul_eq_mul, mul_comm] using
        integrable_periodicContDiff_smul (haφ2.laplacian_periodic (n := 0)) hu_int
    have hint_u : Integrable (fun x ↦ u x * φ x) (torusMeasure d) := by
      simpa only [smul_eq_mul, mul_comm] using integrable_periodicContDiff_smul hφ0 hu_int
    have hint_H : Integrable (fun x ↦ P.H x (periodicWeakGrad u x) (m x) * φ x)
        (torusMeasure d) := by
      simpa only [smul_eq_mul, mul_comm] using integrable_periodicContDiff_smul hφ0 hH_int
    have hint_g : Integrable (fun x ↦ g x * φ x) (torusMeasure d) := by
      convert hint_u.add hint_H using 1
      funext x; dsimp only [g, Pi.add_apply]; ring
    have h0 := hhj φ hφ
    have hsub : (fun x ↦ -u x * φ x + u x * Δ (fun y ↦ P.a y * φ y) x -
        P.H x (periodicWeakGrad u x) (m x) * φ x) =
        fun x ↦ u x * Δ (fun y ↦ P.a y * φ y) x - g x * φ x := by
      funext x; simp only [g]; ring
    rw [hsub, ← torusMeasure_eq, integral_sub hint_lap hint_g] at h0
    rw [← torusMeasure_eq]
    linarith
  obtain ⟨hw2p, hlap⟩ := memPeriodicW2p_of_div_elliptic_weak hpr'1 ENNReal.ofReal_ne_top P.ha
    P.ha_pos hu_mem hg_mem hweak
  refine ⟨hw2p, hlap.mono fun x hx ↦ ?_⟩
  dsimp only [g] at hx
  dsimp only [Pi.zero_apply]
  linarith

/-- **Example 2.3 power-type exponent equivalence (`\label{eg:typicalH}`)**: for `β ≥ 2`,
`r = β + 1`, and `γ > 1`, condition `\eqref{superQ}` is equivalent to `γ > 2 * (β + 1) / β`. -/
theorem example_2_3_power_exponent_equiv {β γ : ℝ} (hβ : 2 ≤ β) (hγ : 1 < γ) :
    let r : ℝ := β + 1
    (2 / r + 1 / γ < 1 ∧ 1 / r + 2 / γ < 1) ↔ 2 * (β + 1) / β < γ := by
  intro r
  have hβ0 : 0 < β := by linarith
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  constructor
  · rintro ⟨_, h2⟩
    have hsub : 2 / γ < β / (β + 1) := by
      have : 1 - 1 / r = β / (β + 1) := by
        dsimp only [r]; field_simp [hr0.ne']; ring
      linarith
    have hm := (div_lt_div_iff₀ hγ0 hr0).mp hsub
    rw [div_lt_iff₀ hβ0]
    nlinarith
  · intro hgt
    have hmul : 2 * (β + 1) < γ * β := (div_lt_iff₀ hβ0).mp hgt
    have h2 : 1 / r + 2 / γ < 1 := by
      have : (1 / r + 2 / γ) * (r * γ) < 1 * (r * γ) := by
        dsimp only [r]
        field_simp [hr0.ne', hγ0.ne']
        nlinarith
      exact lt_of_mul_lt_mul_right this (mul_nonneg hr0.le hγ0.le)
    have h1 : 2 / r + 1 / γ < 1 := by
      have h3 : (2 / r + 1 / γ) * (2 * (β + 1) * γ) < 1 * (2 * (β + 1) * γ) := by
        dsimp only [r]
        field_simp [hr0.ne', hγ0.ne']
        nlinarith
      exact lt_of_mul_lt_mul_right h3 (by positivity)
    exact ⟨h1, h2⟩

end StationaryAssumptions

/-! ### 1. Superquadratic Exponents and Multi-Factor Hölder Bounds -/

section StationaryExponents

theorem stat_r_gt_two {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ) (hsup : 2 / r + 1 / γ < 1) :
    2 < r := by
  have h2r : 2 / r < 1 := by linarith [one_div_pos.mpr (zero_lt_one.trans hγ)]
  exact (div_lt_one (zero_lt_one.trans hr)).mp h2r

theorem stat_gamma_gt_two {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ) (hsup : 1 / r + 2 / γ < 1) :
    2 < γ := stat_r_gt_two hγ hr (by linarith)

theorem stat_inv_add_inv_lt_one {r γ : ℝ} (hr : 1 < r) (hsup : 2 / r + 1 / γ < 1) :
    r⁻¹ + γ⁻¹ < 1 := by
  have : 0 < r⁻¹ := inv_pos.mpr (zero_lt_one.trans hr)
  linarith [div_eq_mul_inv 2 r, one_div γ]

theorem stat_conj_gamma_lt_r {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ)
    (hsup : 2 / r + 1 / γ < 1) : Real.conjExponent γ < r := by
  have hc := holderConjugate_conjExponent hγ
  have hlt : r⁻¹ < (Real.conjExponent γ)⁻¹ := by
    linarith [hc.inv_add_inv_eq_one, stat_inv_add_inv_lt_one hr hsup]
  exact (inv_lt_inv₀ (zero_lt_one.trans hr) (zero_lt_one.trans hc.symm.lt)).mp hlt

theorem stat_conj_r_lt_gamma {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ)
    (hsup : 1 / r + 2 / γ < 1) : Real.conjExponent r < γ := stat_conj_gamma_lt_r hγ hr (by linarith)

theorem statQ1_gt_one {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ) (hsup : 2 / r + 1 / γ < 1) :
    1 < statQ1 r γ := by
  have h1 : r⁻¹ + γ⁻¹ < 1 := stat_inv_add_inv_lt_one hr hsup
  rw [statQ1, one_lt_inv₀ (by linarith)]
  linarith [inv_pos.mpr (zero_lt_one.trans hr), inv_pos.mpr (zero_lt_one.trans hγ)]

theorem statQ2_gt_one {r : ℝ} (hr2 : 2 < r) : 1 < statQ2 r := by
  have h2r : 2 * r⁻¹ < 1 := by rw [← div_eq_mul_inv]; exact (div_lt_one (by linarith)).mpr hr2
  rw [statQ2, one_lt_inv₀ (by linarith)]; linarith [inv_pos.mpr (by linarith : 0 < r)]

theorem statQ3_gt_one {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ) (hsup : 2 / r + 1 / γ < 1) :
    1 < statQ3 r γ := by
  have hpos : 0 < 1 - 2 * r⁻¹ - γ⁻¹ := by linarith [div_eq_mul_inv 2 r, one_div γ]
  rw [statQ3, one_lt_inv₀ hpos]
  linarith [inv_pos.mpr (zero_lt_one.trans hr), inv_pos.mpr (zero_lt_one.trans hγ)]

theorem statQ4_gt_one {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ) (hsup : 1 / r + 2 / γ < 1) :
    1 < statQ4 r γ := by
  have hpos : 0 < 1 - r⁻¹ - 2 * γ⁻¹ := by linarith [div_eq_mul_inv 2 γ, one_div r]
  rw [statQ4, one_lt_inv₀ hpos]
  linarith [inv_pos.mpr (zero_lt_one.trans hr), inv_pos.mpr (zero_lt_one.trans hγ)]

theorem holderTriple_of_inv_add {p q s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hsum : p⁻¹ + q⁻¹ = s⁻¹) : p.HolderTriple q s :=
  ⟨hsum, hp, hq⟩

theorem holderConjugate_of_inv_add {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hsum : p⁻¹ + q⁻¹ = 1) : p.HolderConjugate q := by
  simpa [Real.HolderConjugate] using holderTriple_of_inv_add hp hq (by simpa using hsum)

theorem integrable_triple_of_holder {α E₁ E₂ E₃ F G : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B₁ : E₁ →L[ℝ] E₂ →L[ℝ] F) (B₂ : F →L[ℝ] E₃ →L[ℝ] G)
    {p₁ p₂ p₃ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃)
    (hsum : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ = 1)
    {f₁ : α → E₁} {f₂ : α → E₂} {f₃ : α → E₃}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p₁) μ) (hf₂ : MemLp f₂ (ENNReal.ofReal p₂) μ)
    (hf₃ : MemLp f₃ (ENNReal.ofReal p₃) μ) :
    Integrable (fun x ↦ B₂ (B₁ (f₁ x) (f₂ x)) (f₃ x)) μ ∧
      ∫ x, ‖B₂ (B₁ (f₁ x) (f₂ x)) (f₃ x)‖ ∂μ ≤
        ‖B₂‖ * ‖B₁‖ * (eLpNorm f₁ (ENNReal.ofReal p₁) μ).toReal *
          (eLpNorm f₂ (ENNReal.ofReal p₂) μ).toReal *
          (eLpNorm f₃ (ENNReal.ofReal p₃) μ).toReal := by
  let q := (p₁⁻¹ + p₂⁻¹)⁻¹
  have hq : 0 < q := inv_pos.mpr (add_pos (inv_pos.mpr hp₁) (inv_pos.mpr hp₂))
  have ht1 : p₁.HolderTriple p₂ q := holderTriple_of_inv_add hp₁ hp₂ (by simp [q])
  have hc2 : q.HolderConjugate p₃ := holderConjugate_of_inv_add hq hp₃ (by simpa [q] using hsum)
  have hf12 := memLp_bilin_of_holder B₁ ht1 hf₁ hf₂
  have h12 := eLpNorm_bilin_le_of_holder B₁ ht1 hf₁ hf₂
  refine ⟨integrable_bilin_of_holder B₂ hc2 hf12 hf₃, ?_⟩
  have h := integral_norm_bilin_le_of_holder B₂ hc2 hf12 hf₃
  have hB₂ : 0 ≤ ‖B₂‖ := norm_nonneg B₂
  have h3 : 0 ≤ (eLpNorm f₃ (ENNReal.ofReal p₃) μ).toReal := ENNReal.toReal_nonneg
  calc ∫ x, ‖B₂ (B₁ (f₁ x) (f₂ x)) (f₃ x)‖ ∂μ
      ≤ ‖B₂‖ * (eLpNorm (fun x ↦ B₁ (f₁ x) (f₂ x)) (ENNReal.ofReal q) μ).toReal *
          (eLpNorm f₃ (ENNReal.ofReal p₃) μ).toReal := h
    _ ≤ ‖B₂‖ * (‖B₁‖ * (eLpNorm f₁ (ENNReal.ofReal p₁) μ).toReal *
          (eLpNorm f₂ (ENNReal.ofReal p₂) μ).toReal) *
          (eLpNorm f₃ (ENNReal.ofReal p₃) μ).toReal := by gcongr
    _ = _ := by ring

theorem integrable_quad_of_holder {α E₁ E₂ E₃ E₄ F₁ F₂ G : Type*} {m : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B₁ : E₁ →L[ℝ] E₂ →L[ℝ] F₁) (B₂ : F₁ →L[ℝ] E₃ →L[ℝ] F₂)
    (B₃ : F₂ →L[ℝ] E₄ →L[ℝ] G)
    {p₁ p₂ p₃ p₄ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₃ : 0 < p₃) (hp₄ : 0 < p₄)
    (hsum : p₁⁻¹ + p₂⁻¹ + p₃⁻¹ + p₄⁻¹ = 1)
    {f₁ : α → E₁} {f₂ : α → E₂} {f₃ : α → E₃} {f₄ : α → E₄}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p₁) μ) (hf₂ : MemLp f₂ (ENNReal.ofReal p₂) μ)
    (hf₃ : MemLp f₃ (ENNReal.ofReal p₃) μ) (hf₄ : MemLp f₄ (ENNReal.ofReal p₄) μ) :
    Integrable (fun x ↦ B₃ (B₂ (B₁ (f₁ x) (f₂ x)) (f₃ x)) (f₄ x)) μ ∧
      ∫ x, ‖B₃ (B₂ (B₁ (f₁ x) (f₂ x)) (f₃ x)) (f₄ x)‖ ∂μ ≤
        ‖B₃‖ * ‖B₂‖ * ‖B₁‖ * (eLpNorm f₁ (ENNReal.ofReal p₁) μ).toReal *
          (eLpNorm f₂ (ENNReal.ofReal p₂) μ).toReal *
          (eLpNorm f₃ (ENNReal.ofReal p₃) μ).toReal *
          (eLpNorm f₄ (ENNReal.ofReal p₄) μ).toReal := by
  let q₁ := (p₁⁻¹ + p₂⁻¹)⁻¹
  let q₂ := (q₁⁻¹ + p₃⁻¹)⁻¹
  have hq₁ : 0 < q₁ := inv_pos.mpr (add_pos (inv_pos.mpr hp₁) (inv_pos.mpr hp₂))
  have hq₂ : 0 < q₂ := inv_pos.mpr (add_pos (inv_pos.mpr hq₁) (inv_pos.mpr hp₃))
  have ht1 : p₁.HolderTriple p₂ q₁ := holderTriple_of_inv_add hp₁ hp₂ (by simp [q₁])
  have ht2 : q₁.HolderTriple p₃ q₂ := holderTriple_of_inv_add hq₁ hp₃ (by simp [q₂])
  have hc3 : q₂.HolderConjugate p₄ := holderConjugate_of_inv_add hq₂ hp₄
    (by simpa [q₂, q₁] using hsum)
  have hf12 := memLp_bilin_of_holder B₁ ht1 hf₁ hf₂
  have hf123 := memLp_bilin_of_holder B₂ ht2 hf12 hf₃
  have h12 := eLpNorm_bilin_le_of_holder B₁ ht1 hf₁ hf₂
  have h123 := eLpNorm_bilin_le_of_holder B₂ ht2 hf12 hf₃
  refine ⟨integrable_bilin_of_holder B₃ hc3 hf123 hf₄, ?_⟩
  have h := integral_norm_bilin_le_of_holder B₃ hc3 hf123 hf₄
  have hB₃ : 0 ≤ ‖B₃‖ := norm_nonneg B₃
  have hB₂ : 0 ≤ ‖B₂‖ := norm_nonneg B₂
  have h3 : 0 ≤ (eLpNorm f₃ (ENNReal.ofReal p₃) μ).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (eLpNorm f₄ (ENNReal.ofReal p₄) μ).toReal := ENNReal.toReal_nonneg
  calc ∫ x, ‖B₃ (B₂ (B₁ (f₁ x) (f₂ x)) (f₃ x)) (f₄ x)‖ ∂μ
      ≤ ‖B₃‖ * (eLpNorm (fun x ↦ B₂ (B₁ (f₁ x) (f₂ x)) (f₃ x)) (ENNReal.ofReal q₂) μ).toReal *
          (eLpNorm f₄ (ENNReal.ofReal p₄) μ).toReal := h
    _ ≤ ‖B₃‖ * (‖B₂‖ * (eLpNorm (fun x ↦ B₁ (f₁ x) (f₂ x)) (ENNReal.ofReal q₁) μ).toReal *
          (eLpNorm f₃ (ENNReal.ofReal p₃) μ).toReal) *
          (eLpNorm f₄ (ENNReal.ofReal p₄) μ).toReal := by gcongr
    _ ≤ ‖B₃‖ * (‖B₂‖ * (‖B₁‖ * (eLpNorm f₁ (ENNReal.ofReal p₁) μ).toReal *
          (eLpNorm f₂ (ENNReal.ofReal p₂) μ).toReal) *
          (eLpNorm f₃ (ENNReal.ofReal p₃) μ).toReal) *
          (eLpNorm f₄ (ENNReal.ofReal p₄) μ).toReal := by gcongr
    _ = _ := by ring

lemma opNorm_lsmul_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖ContinuousLinearMap.lsmul ℝ ℝ (E := E)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun x ↦ (norm_smul c x).le

lemma opNorm_innerSL_le (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ‖innerSL ℝ (E := E)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ norm_inner_le_norm v w

theorem exists_eLpNorm_conj_r_le_W1gamma {d : ℕ} {r γ : ℝ} (hr : 1 < r) (hγ : 1 < γ)
    (h9 : Assump29 d r γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Euc d → ℝ, MemPeriodicW1p (ENNReal.ofReal γ) u →
      MemLp u (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d) ∧
      (eLpNorm u (ENNReal.ofReal (Real.conjExponent r)) (torusMeasure d)).toReal ≤
        C * periodicW1pNorm d (ENNReal.ofReal γ) u :=
  exists_eLpNorm_le_periodicW1p_of_sobolev hγ (zero_lt_one.trans (one_lt_conjExponent hr)) h9

lemma eLpNorm_toReal_add_le {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : α → E}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    (eLpNorm (fun x ↦ f x + g x) p μ).toReal ≤
      (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal := by
  have h : eLpNorm (f + g) p μ ≤ eLpNorm f p μ + eLpNorm g p μ := eLpNorm_add_le hp
  have hn := ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩
  change (eLpNorm (f + g) p μ).toReal ≤ (eLpNorm f p μ).toReal + (eLpNorm g p μ).toReal
  simpa only [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] using
    ENNReal.toReal_mono hn h

lemma eLpNorm_toReal_tri_le {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp : 1 ≤ p) {f f₀ : α → E}
    (hf : MemLp f p μ) (hf₀ : MemLp f₀ p μ) :
    (eLpNorm f p μ).toReal ≤
      (eLpNorm (fun x ↦ f x - f₀ x) p μ).toReal + (eLpNorm f₀ p μ).toReal := by
  have h := eLpNorm_toReal_add_le hp (hf.sub hf₀) hf₀
  change (eLpNorm (fun x ↦ (f x - f₀ x) + f₀ x) p μ).toReal ≤
    (eLpNorm (fun x ↦ f x - f₀ x) p μ).toReal + (eLpNorm f₀ p μ).toReal at h
  simpa only [sub_add_cancel] using h

lemma integral_diff_bilin_le {d : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) {p q : ℝ} (hpq : p.HolderConjugate q)
    {f₁ f₀ : Euc d → E₁} {g₁ g₀ : Euc d → E₂}
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) (torusMeasure d))
    (hf₀ : MemLp f₀ (ENNReal.ofReal p) (torusMeasure d))
    (hg₁ : MemLp g₁ (ENNReal.ofReal q) (torusMeasure d))
    (hg₀ : MemLp g₀ (ENNReal.ofReal q) (torusMeasure d)) :
    |(∫ x in unitCube d, B (f₁ x) (g₁ x)) - (∫ x in unitCube d, B (f₀ x) (g₀ x))| ≤
      ‖B‖ * (eLpNorm (fun x ↦ f₁ x - f₀ x) (ENNReal.ofReal p) (torusMeasure d)).toReal *
        (eLpNorm g₁ (ENNReal.ofReal q) (torusMeasure d)).toReal +
      ‖B‖ * (eLpNorm f₀ (ENNReal.ofReal p) (torusMeasure d)).toReal *
        (eLpNorm (fun x ↦ g₁ x - g₀ x) (ENNReal.ofReal q) (torusMeasure d)).toReal := by
  have hi1 := integrable_bilin_of_holder B hpq hf₁ hg₁
  have hi0 := integrable_bilin_of_holder B hpq hf₀ hg₀
  have hd1 := integrable_bilin_of_holder B hpq (hf₁.sub hf₀) hg₁
  have hd2 := integrable_bilin_of_holder B hpq hf₀ (hg₁.sub hg₀)
  change |(∫ x, B (f₁ x) (g₁ x) ∂torusMeasure d) - (∫ x, B (f₀ x) (g₀ x) ∂torusMeasure d)| ≤ _
  rw [← integral_sub hi1 hi0]
  have hpt : (fun x ↦ B (f₁ x) (g₁ x) - B (f₀ x) (g₀ x)) =
      fun x ↦ B (f₁ x - f₀ x) (g₁ x) + B (f₀ x) (g₁ x - g₀ x) := by
    funext x
    have h1 : B (f₁ x) (g₁ x) - B (f₀ x) (g₁ x) = B (f₁ x - f₀ x) (g₁ x) := by
      rw [map_sub, sub_apply]
    have h2 : B (f₀ x) (g₁ x) - B (f₀ x) (g₀ x) = B (f₀ x) (g₁ x - g₀ x) :=
      (map_sub (B (f₀ x)) (g₁ x) (g₀ x)).symm
    linarith
  have hd1' : Integrable (fun x ↦ B (f₁ x - f₀ x) (g₁ x)) (torusMeasure d) := hd1
  have hd2' : Integrable (fun x ↦ B (f₀ x) (g₁ x - g₀ x)) (torusMeasure d) := hd2
  rw [hpt, integral_add hd1' hd2']
  have b1 := integral_norm_bilin_le_of_holder B hpq (hf₁.sub hf₀) hg₁
  have b2 := integral_norm_bilin_le_of_holder B hpq hf₀ (hg₁.sub hg₀)
  have h1 : |∫ x, B (f₁ x - f₀ x) (g₁ x) ∂torusMeasure d| ≤
      ∫ x, ‖B (f₁ x - f₀ x) (g₁ x)‖ ∂torusMeasure d := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ B (f₁ x - f₀ x) (g₁ x))
  have h2 : |∫ x, B (f₀ x) (g₁ x - g₀ x) ∂torusMeasure d| ≤
      ∫ x, ‖B (f₀ x) (g₁ x - g₀ x)‖ ∂torusMeasure d := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ B (f₀ x) (g₁ x - g₀ x))
  exact (abs_add_le _ _).trans (add_le_add (h1.trans b1) (h2.trans b2))

end StationaryExponents

end Papers.arxiv_2604_00681
