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

public import Papers.arxiv_2604_00681.EvolutionaryStep2
public import Papers.arxiv_2604_00681.EvolutionaryTraceApprox

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Concrete Evolutionary Witness Helpers (`Theorem 1.10`)

This module supplies the convergence, `EvolAssump24`, and weak-solution estimates for the
unconditional 1D non-degenerate witness `(m, u) = (1, 1 - t)` of Theorem 1.10
(`\label{Th:uniq-time}`) in `witEvolProb`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

section EvolutionaryWitness

private lemma ennreal_toReal_le {α E : Type*} {m0 : MeasurableSpace α}
    {μ : Measure α} [NormedAddCommGroup E] {f : α → E} {p : ℝ≥0∞} {ε : ℝ}
    (hε : 0 ≤ ε) (h : eLpNorm f p μ ≤ ENNReal.ofReal ε) :
    (eLpNorm f p μ).toReal ≤ ε := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal hε] at h1

private lemma euc1_norm_eq (v : Euc 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma mat1_norm_eq (M : Fin 1 → Fin 1 → ℝ) : ‖M‖ = |M 0 0| := by
  have hM : M = fun _ _ ↦ M 0 0 := by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  rw [hM, pi_norm_const, pi_norm_const, Real.norm_eq_abs]

private lemma eLpNorm_bilin_cyl_le {d : ℕ} {T : ℝ} {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {p q s : ℝ} (hpqs : p.HolderTriple q s) {f : Euc d × ℝ → E} {g : Euc d × ℝ → F}
    (hf : MemLp f (ENNReal.ofReal p) (cylinderMeasure d T))
    (hg : MemLp g (ENNReal.ofReal q) (cylinderMeasure d T)) :
    eLpNorm (fun z ↦ B (f z) (g z)) (ENNReal.ofReal s) (cylinderMeasure d T) ≤
      ENNReal.ofReal ‖B‖ * eLpNorm f (ENNReal.ofReal p) (cylinderMeasure d T) *
        eLpNorm g (ENNReal.ofReal q) (cylinderMeasure d T) := by
  have hmem := memLp_bilin_of_holder B hpqs hf hg
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne, ← ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal (eLpNorm_bilin_le_of_holder B hpqs hf hg)

/-- Reference affine value function `u(x, t) = 1 - t` solving `witEvolProb` together with
`m ≡ 1`. -/
@[expose] def witEvolU : Euc 1 × ℝ → ℝ := fun q ↦ 1 - q.2

lemma witEvolU_cd :
    IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) witEvolU :=
  ⟨contDiff_const.sub contDiff_snd, fun _ _ _ ↦ rfl⟩

lemma one_cyl_cd :
    IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : Euc 1 × ℝ ↦ (1 : ℝ)) :=
  ⟨contDiff_const, fun _ _ _ ↦ rfl⟩

lemma cylGrad_witEvolU (q : Euc 1 × ℝ) : cylGrad witEvolU q = 0 := by
  change ∇ (fun _ : Euc 1 ↦ 1 - q.2) q.1 = 0
  exact congrFun (gradient_const' (1 - q.2)) q.1

lemma cylTimeDeriv_witEvolU (q : Euc 1 × ℝ) : cylTimeDeriv witEvolU q = -1 := by
  change deriv (fun s : ℝ ↦ 1 - s) q.2 = -1
  exact ((hasDerivAt_id q.2).const_sub 1).deriv

private lemma exists_witTFwd_eLpNorm_lt {p : ℝ} (hp : 1 ≤ p) {f : Euc 1 × ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (cylinderMeasure 1 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ (ρ : ℝ), 0 < ρ → ρ < ρ₀ → ∃ δ₀ > 0, ∀ (δ : ℝ) (hδ : 0 < δ), δ < δ₀ →
      eLpNorm (fun q ↦ witTFwd ρ δ hδ f q - f q) (ENNReal.ofReal p) (cylinderMeasure 1 1) ≤
        ENNReal.ofReal ε := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let ε2 := ENNReal.ofReal (ε / 2)
  have hε2 : 0 < ε2 := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨ρ₀, hρ₀, hρ_lim⟩ := tendsto_cylEtaRho_eLpNorm hp1 hp_top hf.aestronglyMeasurable hf ε2 hε2
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ_lt ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hδ_lim⟩ := tendsto_cylEtaRhoDelta_eLpNorm hρ one_per2
    (fun _ ↦ zero_lt_one) hp1 hp_top hf ε2 hε2
  refine ⟨δ₀, hδ₀, fun δ hδ hδ_lt ↦ ?_⟩
  have h_split : (fun q ↦ witTFwd ρ δ hδ f q - f q) =
      (cylEtaRhoDelta 1 (fun _ ↦ 1) ρ δ hδ f - cylEtaRho 1 ρ f) + (cylEtaRho 1 ρ f - f) := by
    funext q; change witTFwd ρ δ hδ f q - f q = (witTFwd ρ δ hδ f q - cylEtaRho 1 ρ f q) +
      (cylEtaRho 1 ρ f q - f q); ring
  rw [h_split]
  have htri := eLpNorm_add_le (μ := cylinderMeasure 1 1)
    (f := cylEtaRhoDelta 1 (fun _ ↦ 1) ρ δ hδ f - cylEtaRho 1 ρ f)
    (g := cylEtaRho 1 ρ f - f) hp1
  have hε_eq : ε2 + ε2 = ENNReal.ofReal ε := by
    dsimp [ε2]; rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  exact htri.trans (hε_eq ▸ add_le_add (hδ_lim δ hδ hδ_lt) (hρ_lim ρ hρ hρ_lt))

private lemma exists_witTBwd_eLpNorm_lt {p : ℝ} (hp : 1 ≤ p) {f : Euc 1 × ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) (cylinderMeasure 1 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ (ρ : ℝ), 0 < ρ → ρ < ρ₀ → ∃ δ₀ > 0, ∀ (δ : ℝ) (hδ : 0 < δ), δ < δ₀ →
      eLpNorm (fun q ↦ witTBwd ρ δ hδ f q - f q) (ENNReal.ofReal p) (cylinderMeasure 1 1) ≤
        ENNReal.ofReal ε := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let ε2 := ENNReal.ofReal (ε / 2)
  have hε2 : 0 < ε2 := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨ρ₀, hρ₀, hρ_lim⟩ := tendsto_cylVRho_eLpNorm hp1 hp_top hf.aestronglyMeasurable hf ε2 hε2
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ_lt ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hδ_lim⟩ := tendsto_cylVRhoDelta_eLpNorm hρ hp1 hp_top hf ε2 hε2
  refine ⟨δ₀, hδ₀, fun δ hδ hδ_lt ↦ ?_⟩
  have h_split : (fun q ↦ witTBwd ρ δ hδ f q - f q) =
      (cylVRhoDelta 1 ρ δ hδ f - cylVRho 1 ρ f) + (cylVRho 1 ρ f - f) := by
    funext q; change witTBwd ρ δ hδ f q - f q = (witTBwd ρ δ hδ f q - cylVRho 1 ρ f q) +
      (cylVRho 1 ρ f q - f q); ring
  rw [h_split]
  have htri := eLpNorm_add_le (μ := cylinderMeasure 1 1)
    (f := cylVRhoDelta 1 ρ δ hδ f - cylVRho 1 ρ f) (g := cylVRho 1 ρ f - f) hp1
  have hε_eq : ε2 + ε2 = ENNReal.ofReal ε := by
    dsimp [ε2]; rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  exact htri.trans (hε_eq ▸ add_le_add (hδ_lim δ hδ hδ_lt) (hρ_lim ρ hρ hρ_lt))

private lemma exists_witTFwd_w14 {z : Euc 1 × ℝ → ℝ}
    (hz : MemCylinderW1p 1 (ENNReal.ofReal 4) z) (hz0 : HasInitialTrace 1 z (fun _ ↦ 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ δ : ℝ) (_hρ : 0 < ρ) (hδ : 0 < δ),
      evolW1pNorm 1 1 (ENNReal.ofReal 4) (fun q ↦ witTFwd ρ δ hδ z q - z q) < ε := by
  let α := ε / 4
  have hα : 0 < α := by positivity
  have hzg0 : MemLp (fun q ↦ cylWeakGrad 1 z q 0) (ENNReal.ofReal 4) (cylinderMeasure 1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp_memLp'
      (hz.memCylinderSpaceW1p.memLp_grad zero_lt_one)
  obtain ⟨ρ₁, hρ₁, hlim1⟩ := exists_witTFwd_eLpNorm_lt (by norm_num) hz.memLp hα
  obtain ⟨ρ₂, hρ₂, hlim2⟩ := exists_witTFwd_eLpNorm_lt (by norm_num) hzg0 hα
  obtain ⟨ρ₃, hρ₃, hlim3⟩ :=
    exists_witTFwd_eLpNorm_lt (by norm_num) (hz.memLp_timeDeriv zero_lt_one) hα
  let ρ := min ρ₁ (min ρ₂ ρ₃) / 2
  have hρ : 0 < ρ := by positivity
  have hρ_lt1 : ρ < ρ₁ := by dsimp [ρ]; linarith [min_le_left ρ₁ (min ρ₂ ρ₃)]
  have hρ_lt2 : ρ < ρ₂ := by
    dsimp [ρ]; linarith [min_le_right ρ₁ (min ρ₂ ρ₃), min_le_left ρ₂ ρ₃]
  have hρ_lt3 : ρ < ρ₃ := by
    dsimp [ρ]; linarith [min_le_right ρ₁ (min ρ₂ ρ₃), min_le_right ρ₂ ρ₃]
  obtain ⟨δ₁, hδ₁, hdl1⟩ := hlim1 ρ hρ hρ_lt1
  obtain ⟨δ₂, hδ₂, hdl2⟩ := hlim2 ρ hρ hρ_lt2
  obtain ⟨δ₃, hδ₃, hdl3⟩ := hlim3 ρ hρ hρ_lt3
  let δ := min δ₁ (min δ₂ δ₃) / 2
  have hδ : 0 < δ := by positivity
  have hδ_lt1 : δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ (min δ₂ δ₃)]
  have hδ_lt2 : δ < δ₂ := by
    dsimp [δ]; linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_left δ₂ δ₃]
  have hδ_lt3 : δ < δ₃ := by
    dsimp [δ]; linarith [min_le_right δ₁ (min δ₂ δ₃), min_le_right δ₂ δ₃]
  refine ⟨ρ, δ, hρ, hδ, ?_⟩
  have htf_cd := witTFwd_isCylinderContDiff_top hρ hδ (hz.memLp.integrable (by norm_num))
  have htf1 : IsCylinderContDiff 1 1 (witTFwd ρ δ hδ z) :=
    htf_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hb1 : (eLpNorm (fun q ↦ witTFwd ρ δ hδ z q - z q)
      (ENNReal.ofReal 4) (cylinderMeasure 1 1)).toReal ≤ α :=
    ennreal_toReal_le hα.le (hdl1 δ hδ hδ_lt1)
  have hgrad_ae : cylWeakGrad 1 (fun q ↦ witTFwd ρ δ hδ z q - z q) =ᵐ[cylinderMeasure 1 1]
      fun q ↦ cylGrad (witTFwd ρ δ hδ z) q - cylWeakGrad 1 z q :=
    ((htf1.hasCylinderWeakGrad).sub (hz.memCylinderSpaceW1p.hasCylinderWeakGrad zero_lt_one)
      ).cylWeakGrad_ae_eq zero_lt_one
  have hpd0 := witTFwd_cylWeakPartialDeriv_ae_eq hρ hδ (by norm_num : (1 : ℝ) < 4)
    hz.memCylinderSpaceW1p 0
  have hdiff_grad_asm : AEStronglyMeasurable (cylWeakGrad 1 (fun q ↦ witTFwd ρ δ hδ z q - z q))
      (cylinderMeasure 1 1) :=
    ((htf1.memCylinderSpaceW1p _).sub hz.memCylinderSpaceW1p).memLp_grad
      zero_lt_one |>.aestronglyMeasurable
  have hzg0_int : Integrable (fun q ↦ cylWeakGrad 1 z q 0) (cylinderMeasure 1 1) :=
    hzg0.integrable (by norm_num)
  have hrhs_grad_asm : AEStronglyMeasurable
      (fun q ↦ witTFwd ρ δ hδ (fun p ↦ cylWeakGrad 1 z p 0) q - cylWeakGrad 1 z q 0)
      (cylinderMeasure 1 1) :=
    ((witTFwd_isCylinderContDiff_top hρ hδ hzg0_int).of_le bot_le
      ).integrable.aestronglyMeasurable.sub hzg0.aestronglyMeasurable
  have hb2 : (eLpNorm (cylWeakGrad 1 (fun q ↦ witTFwd ρ δ hδ z q - z q))
      (ENNReal.ofReal 4) (cylinderMeasure 1 1)).toReal ≤ α := by
    have hnorm : eLpNorm (cylWeakGrad 1 (fun q ↦ witTFwd ρ δ hδ z q - z q))
        (ENNReal.ofReal 4) (cylinderMeasure 1 1) =
        eLpNorm (fun q ↦ witTFwd ρ δ hδ (fun p ↦ cylWeakGrad 1 z p 0) q -
          cylWeakGrad 1 z q 0) (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
      refine le_antisymm (eLpNorm_mono_ae hdiff_grad_asm ?_) (eLpNorm_mono_ae hrhs_grad_asm ?_)
      · filter_upwards [hgrad_ae, hpd0] with q hqg hqp
        have hcp : cylGrad (witTFwd ρ δ hδ z) q 0 = cylPartialDeriv 0 (witTFwd ρ δ hδ z) q :=
          gradient_apply_eq_partialDeriv (fun y ↦ witTFwd ρ δ hδ z (y, q.2)) q.1 0
        have hsub : (cylGrad (witTFwd ρ δ hδ z) q - cylWeakGrad 1 z q) 0 =
            cylGrad (witTFwd ρ δ hδ z) q 0 - cylWeakGrad 1 z q 0 := rfl
        rw [hqg, euc1_norm_eq, hsub, hcp, hqp, Real.norm_eq_abs]
      · filter_upwards [hgrad_ae, hpd0] with q hqg hqp
        have hcp : cylGrad (witTFwd ρ δ hδ z) q 0 = cylPartialDeriv 0 (witTFwd ρ δ hδ z) q :=
          gradient_apply_eq_partialDeriv (fun y ↦ witTFwd ρ δ hδ z (y, q.2)) q.1 0
        have hsub : (cylGrad (witTFwd ρ δ hδ z) q - cylWeakGrad 1 z q) 0 =
            cylGrad (witTFwd ρ δ hδ z) q 0 - cylWeakGrad 1 z q 0 := rfl
        rw [hqg, euc1_norm_eq, hsub, hcp, hqp, Real.norm_eq_abs]
    rw [hnorm]
    exact ennreal_toReal_le hα.le (hdl2 δ hδ hδ_lt2)
  have htd_ae : cylWeakTimeDeriv 1 (fun q ↦ witTFwd ρ δ hδ z q - z q) =ᵐ[cylinderMeasure 1 1]
      fun q ↦ cylTimeDeriv (witTFwd ρ δ hδ z) q - cylWeakTimeDeriv 1 z q :=
    ((htf1.hasCylinderWeakTimeDeriv zero_lt_one).sub
      (hz.hasCylinderWeakTimeDeriv zero_lt_one)).cylWeakTimeDeriv_ae_eq zero_lt_one
  have htd0 := witTFwd_cylWeakTimeDeriv_ae_eq hρ hδ
    (ENNReal.one_le_ofReal.mpr (by norm_num : (1 : ℝ) ≤ 4)) hz hz0
  have hb3 : (eLpNorm (cylWeakTimeDeriv 1 (fun q ↦ witTFwd ρ δ hδ z q - z q))
      (ENNReal.ofReal 4) (cylinderMeasure 1 1)).toReal ≤ α := by
    have hcon : eLpNorm (cylWeakTimeDeriv 1 (fun q ↦ witTFwd ρ δ hδ z q - z q))
        (ENNReal.ofReal 4) (cylinderMeasure 1 1) =
        eLpNorm (fun q ↦ witTFwd ρ δ hδ (cylWeakTimeDeriv 1 z) q - cylWeakTimeDeriv 1 z q)
          (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [htd_ae, htd0] with q hq1 hq2
      rw [hq1, hq2]
    rw [hcon]
    exact ennreal_toReal_le hα.le (hdl3 δ hδ hδ_lt3)
  dsimp only [evolW1pNorm, evolSpaceW1pNorm]
  dsimp only [α] at hb1 hb2 hb3
  linarith

private lemma exists_witTBwd_pair {w : Euc 1 × ℝ → ℝ}
    (hw : MemCylinderW1p 1 (ENNReal.ofReal 4) w) (hwT : HasTerminalTrace 1 w (fun _ ↦ 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ δ : ℝ) (_hρ : 0 < ρ) (hδ : 0 < δ),
      evolW1pNorm 1 1 (ENNReal.ofReal 4) (fun q ↦ witTBwd ρ δ hδ w q - w q) < ε ∧
      (MemCylinderSpaceW2p 1 (ENNReal.ofReal (Real.conjExponent 4)) w →
        evolParabolicW21pNorm 1 1 (ENNReal.ofReal (Real.conjExponent 4))
          (fun q ↦ witTBwd ρ δ hδ w q - w q) < ε) := by
  let α := ε / 5
  have hα : 0 < α := by positivity
  have hconj4 : Real.conjExponent 4 = 4 / 3 := by rw [Real.conjExponent]; norm_num
  have hr'_gt1 : (1 : ℝ) < Real.conjExponent 4 := by rw [hconj4]; norm_num
  have hr'_le4 : ENNReal.ofReal (Real.conjExponent 4) ≤ ENNReal.ofReal 4 := by
    rw [hconj4]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hwg0 : MemLp (fun q ↦ cylWeakGrad 1 w q 0) (ENNReal.ofReal 4) (cylinderMeasure 1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).comp_memLp'
      (hw.memCylinderSpaceW1p.memLp_grad zero_lt_one)
  obtain ⟨ρ₁, hρ₁, hlim1⟩ := exists_witTBwd_eLpNorm_lt (by norm_num) hw.memLp hα
  obtain ⟨ρ₂, hρ₂, hlim2⟩ := exists_witTBwd_eLpNorm_lt (by norm_num) hwg0 hα
  obtain ⟨ρ₃, hρ₃, hlim3⟩ :=
    exists_witTBwd_eLpNorm_lt (by norm_num) (hw.memLp_timeDeriv zero_lt_one) hα
  have hρ4_ex : ∃ ρ₄ > 0, MemCylinderSpaceW2p 1 (ENNReal.ofReal (Real.conjExponent 4)) w →
      ∀ ρ, 0 < ρ → ρ < ρ₄ → ∃ δ₄ > 0, ∀ δ (hδ : 0 < δ), δ < δ₄ →
        eLpNorm (fun q ↦ witTBwd ρ δ hδ (fun p ↦ cylWeakHessian 1 w p 0 0) q -
          cylWeakHessian 1 w q 0 0) (ENNReal.ofReal (Real.conjExponent 4))
          (cylinderMeasure 1 1) ≤ ENNReal.ofReal α := by
    by_cases hw2 : MemCylinderSpaceW2p 1 (ENNReal.ofReal (Real.conjExponent 4)) w
    · have hh00 : MemLp (fun q ↦ cylWeakHessian 1 w q 0 0)
          (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 1) :=
        (hessEntryCLM 0 0).comp_memLp' (hw2.memLp_hessian zero_lt_one)
      obtain ⟨ρ₄, hρ₄, hlim4⟩ := exists_witTBwd_eLpNorm_lt hr'_gt1.le hh00 hα
      exact ⟨ρ₄, hρ₄, fun _ ρ hρ hρ_lt ↦ hlim4 ρ hρ hρ_lt⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hw2 h)⟩
  obtain ⟨ρ₄, hρ₄, hlim4⟩ := hρ4_ex
  let ρ := min ρ₁ (min ρ₂ (min ρ₃ ρ₄)) / 2
  have hρ : 0 < ρ := by positivity
  have hρ_lt1 : ρ < ρ₁ := by dsimp [ρ]; linarith [min_le_left ρ₁ (min ρ₂ (min ρ₃ ρ₄))]
  have hρ_lt2 : ρ < ρ₂ := by
    dsimp [ρ]; linarith [min_le_right ρ₁ (min ρ₂ (min ρ₃ ρ₄)), min_le_left ρ₂ (min ρ₃ ρ₄)]
  have hρ_lt3 : ρ < ρ₃ := by
    dsimp [ρ]; linarith [min_le_right ρ₁ (min ρ₂ (min ρ₃ ρ₄)),
      min_le_right ρ₂ (min ρ₃ ρ₄), min_le_left ρ₃ ρ₄]
  have hρ_lt4 : ρ < ρ₄ := by
    dsimp [ρ]; linarith [min_le_right ρ₁ (min ρ₂ (min ρ₃ ρ₄)),
      min_le_right ρ₂ (min ρ₃ ρ₄), min_le_right ρ₃ ρ₄]
  obtain ⟨δ₁, hδ₁, hdl1⟩ := hlim1 ρ hρ hρ_lt1
  obtain ⟨δ₂, hδ₂, hdl2⟩ := hlim2 ρ hρ hρ_lt2
  obtain ⟨δ₃, hδ₃, hdl3⟩ := hlim3 ρ hρ hρ_lt3
  have hδ4_ex : ∃ δ₄ > 0, ∀ (_hw2 : MemCylinderSpaceW2p 1 (ENNReal.ofReal (Real.conjExponent 4)) w)
      δ (hδ : 0 < δ), δ < δ₄ →
        eLpNorm (fun q ↦ witTBwd ρ δ hδ (fun p ↦ cylWeakHessian 1 w p 0 0) q -
          cylWeakHessian 1 w q 0 0) (ENNReal.ofReal (Real.conjExponent 4))
          (cylinderMeasure 1 1) ≤ ENNReal.ofReal α := by
    by_cases hw2 : MemCylinderSpaceW2p 1 (ENNReal.ofReal (Real.conjExponent 4)) w
    · obtain ⟨δ₄, hδ₄, hdl4⟩ := hlim4 hw2 ρ hρ hρ_lt4
      exact ⟨δ₄, hδ₄, fun _ δ hδ hδ_lt ↦ hdl4 δ hδ hδ_lt⟩
    · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hw2 h)⟩
  obtain ⟨δ₄, hδ₄, hdl4⟩ := hδ4_ex
  let δ := min δ₁ (min δ₂ (min δ₃ δ₄)) / 2
  have hδ : 0 < δ := by positivity
  have hδ_lt1 : δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ (min δ₂ (min δ₃ δ₄))]
  have hδ_lt2 : δ < δ₂ := by
    dsimp [δ]; linarith [min_le_right δ₁ (min δ₂ (min δ₃ δ₄)), min_le_left δ₂ (min δ₃ δ₄)]
  have hδ_lt3 : δ < δ₃ := by
    dsimp [δ]; linarith [min_le_right δ₁ (min δ₂ (min δ₃ δ₄)),
      min_le_right δ₂ (min δ₃ δ₄), min_le_left δ₃ δ₄]
  have hδ_lt4 : δ < δ₄ := by
    dsimp [δ]; linarith [min_le_right δ₁ (min δ₂ (min δ₃ δ₄)),
      min_le_right δ₂ (min δ₃ δ₄), min_le_right δ₃ δ₄]
  refine ⟨ρ, δ, hρ, hδ, ?_⟩
  have htb_cd : IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (witTBwd ρ δ hδ w) :=
    isCylinderContDiff_cylVRhoDelta hρ hδ (hw.memLp.integrable (by norm_num))
  have htb1 : IsCylinderContDiff 1 1 (witTBwd ρ δ hδ w) :=
    htb_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have htb2 : IsCylinderContDiff 1 2 (witTBwd ρ δ hδ w) :=
    htb_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have h1_enn : eLpNorm (fun q ↦ witTBwd ρ δ hδ w q - w q)
      (ENNReal.ofReal 4) (cylinderMeasure 1 1) ≤ ENNReal.ofReal α :=
    hdl1 δ hδ hδ_lt1
  have hb1 : (eLpNorm (fun q ↦ witTBwd ρ δ hδ w q - w q)
      (ENNReal.ofReal 4) (cylinderMeasure 1 1)).toReal ≤ α :=
    ennreal_toReal_le hα.le h1_enn
  have hgrad_ae : cylWeakGrad 1 (fun q ↦ witTBwd ρ δ hδ w q - w q) =ᵐ[cylinderMeasure 1 1]
      fun q ↦ cylGrad (witTBwd ρ δ hδ w) q - cylWeakGrad 1 w q :=
    ((htb1.hasCylinderWeakGrad).sub (hw.memCylinderSpaceW1p.hasCylinderWeakGrad zero_lt_one)
      ).cylWeakGrad_ae_eq zero_lt_one
  have hpd0 := witTBwd_cylWeakPartialDeriv_ae_eq hρ hδ (by norm_num : (1 : ℝ) < 4)
    hw.memCylinderSpaceW1p 0
  have hdiff_grad_asm : AEStronglyMeasurable (cylWeakGrad 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
      (cylinderMeasure 1 1) :=
    ((htb1.memCylinderSpaceW1p _).sub hw.memCylinderSpaceW1p).memLp_grad
      zero_lt_one |>.aestronglyMeasurable
  have hwg0_int : Integrable (fun q ↦ cylWeakGrad 1 w q 0) (cylinderMeasure 1 1) :=
    hwg0.integrable (by norm_num)
  have hrhs_grad_asm : AEStronglyMeasurable
      (fun q ↦ witTBwd ρ δ hδ (fun p ↦ cylWeakGrad 1 w p 0) q - cylWeakGrad 1 w q 0)
      (cylinderMeasure 1 1) :=
    ((isCylinderContDiff_cylVRhoDelta hρ hδ hwg0_int).of_le bot_le
      ).integrable.aestronglyMeasurable.sub hwg0.aestronglyMeasurable
  have hgrad_norm : eLpNorm (cylWeakGrad 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
      (ENNReal.ofReal 4) (cylinderMeasure 1 1) =
      eLpNorm (fun q ↦ witTBwd ρ δ hδ (fun p ↦ cylWeakGrad 1 w p 0) q -
        cylWeakGrad 1 w q 0) (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
    refine le_antisymm (eLpNorm_mono_ae hdiff_grad_asm ?_) (eLpNorm_mono_ae hrhs_grad_asm ?_)
    · filter_upwards [hgrad_ae, hpd0] with q hqg hqp
      have hcp : cylGrad (witTBwd ρ δ hδ w) q 0 = cylPartialDeriv 0 (witTBwd ρ δ hδ w) q :=
        gradient_apply_eq_partialDeriv (fun y ↦ witTBwd ρ δ hδ w (y, q.2)) q.1 0
      have hsub : (cylGrad (witTBwd ρ δ hδ w) q - cylWeakGrad 1 w q) 0 =
          cylGrad (witTBwd ρ δ hδ w) q 0 - cylWeakGrad 1 w q 0 := rfl
      rw [hqg, euc1_norm_eq, hsub, hcp, hqp, Real.norm_eq_abs]
    · filter_upwards [hgrad_ae, hpd0] with q hqg hqp
      have hcp : cylGrad (witTBwd ρ δ hδ w) q 0 = cylPartialDeriv 0 (witTBwd ρ δ hδ w) q :=
        gradient_apply_eq_partialDeriv (fun y ↦ witTBwd ρ δ hδ w (y, q.2)) q.1 0
      have hsub : (cylGrad (witTBwd ρ δ hδ w) q - cylWeakGrad 1 w q) 0 =
          cylGrad (witTBwd ρ δ hδ w) q 0 - cylWeakGrad 1 w q 0 := rfl
      rw [hqg, euc1_norm_eq, hsub, hcp, hqp, Real.norm_eq_abs]
  have h2_enn : eLpNorm (cylWeakGrad 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
      (ENNReal.ofReal 4) (cylinderMeasure 1 1) ≤ ENNReal.ofReal α := by
    rw [hgrad_norm]; exact hdl2 δ hδ hδ_lt2
  have hb2 : (eLpNorm (cylWeakGrad 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
      (ENNReal.ofReal 4) (cylinderMeasure 1 1)).toReal ≤ α :=
    ennreal_toReal_le hα.le h2_enn
  have htd_ae : cylWeakTimeDeriv 1 (fun q ↦ witTBwd ρ δ hδ w q - w q) =ᵐ[cylinderMeasure 1 1]
      fun q ↦ cylTimeDeriv (witTBwd ρ δ hδ w) q - cylWeakTimeDeriv 1 w q :=
    ((htb1.hasCylinderWeakTimeDeriv zero_lt_one).sub
      (hw.hasCylinderWeakTimeDeriv zero_lt_one)).cylWeakTimeDeriv_ae_eq zero_lt_one
  have htd0 := witTBwd_cylWeakTimeDeriv_ae_eq hρ hδ
    (ENNReal.one_le_ofReal.mpr (by norm_num : (1 : ℝ) ≤ 4)) hw hwT
  have htd_norm : eLpNorm (cylWeakTimeDeriv 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
      (ENNReal.ofReal 4) (cylinderMeasure 1 1) =
      eLpNorm (fun q ↦ witTBwd ρ δ hδ (cylWeakTimeDeriv 1 w) q - cylWeakTimeDeriv 1 w q)
        (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [htd_ae, htd0] with q hq1 hq2
    rw [hq1, hq2]
  have h3_enn : eLpNorm (cylWeakTimeDeriv 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
      (ENNReal.ofReal 4) (cylinderMeasure 1 1) ≤ ENNReal.ofReal α := by
    rw [htd_norm]; exact hdl3 δ hδ hδ_lt3
  have hb3 : (eLpNorm (cylWeakTimeDeriv 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
      (ENNReal.ofReal 4) (cylinderMeasure 1 1)).toReal ≤ α :=
    ennreal_toReal_le hα.le h3_enn
  refine ⟨?_, fun hw2 ↦ ?_⟩
  · dsimp only [evolW1pNorm, evolSpaceW1pNorm]; dsimp only [α] at hb1 hb2 hb3; linarith
  · have hmono : ∀ {E : Type} [NormedAddCommGroup E] {f : Euc 1 × ℝ → E},
        AEStronglyMeasurable f (cylinderMeasure 1 1) →
        eLpNorm f (ENNReal.ofReal 4) (cylinderMeasure 1 1) ≤ ENNReal.ofReal α →
        (eLpNorm f (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 1)).toReal ≤ α := by
      intro E _ f hfm hf4
      have hle := eLpNorm_mono_exponent_cylinderMeasure zero_le_one hr'_le4 hfm
      rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hle
      exact ennreal_toReal_le hα.le (hle.trans hf4)
    have hr1 : (eLpNorm (fun q ↦ witTBwd ρ δ hδ w q - w q)
        (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 1)).toReal ≤ α :=
      hmono ((htb_cd.of_le bot_le).integrable.aestronglyMeasurable.sub
        hw.memLp.aestronglyMeasurable) h1_enn
    have hr2 : (eLpNorm (cylWeakGrad 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
        (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 1)).toReal ≤ α :=
      hmono (((htb1.grad.of_le bot_le).integrable.aestronglyMeasurable.sub
        (hw.memCylinderSpaceW1p.memLp_grad zero_lt_one).aestronglyMeasurable).congr
        hgrad_ae.symm) h2_enn
    have hr3 : (eLpNorm (cylWeakTimeDeriv 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
        (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 1)).toReal ≤ α :=
      hmono (((htb1.timeDeriv.of_le bot_le).integrable.aestronglyMeasurable.sub
        (hw.memLp_timeDeriv zero_lt_one).aestronglyMeasurable).congr htd_ae.symm) h3_enn
    have hhess_ae : cylWeakHessian 1 (fun q ↦ witTBwd ρ δ hδ w q - w q) =ᵐ[cylinderMeasure 1 1]
        fun q ↦ cylWeakHessian 1 (witTBwd ρ δ hδ w) q - cylWeakHessian 1 w q :=
      (((htb2.memCylinderSpaceW2p (ENNReal.ofReal (Real.conjExponent 4))).hasCylinderWeakHessian
        zero_lt_one).sub (hw2.hasCylinderWeakHessian zero_lt_one)).cylWeakHessian_ae_eq zero_lt_one
    have hwh00 := witTBwd_cylWeakHessian_ae_eq hρ hδ hr'_gt1 hw2 0 0
    have hdiff_hess_asm : AEStronglyMeasurable
        (cylWeakHessian 1 (fun q ↦ witTBwd ρ δ hδ w q - w q)) (cylinderMeasure 1 1) :=
      ((htb2.memCylinderSpaceW2p (ENNReal.ofReal (Real.conjExponent 4))).sub hw2
        |>.memLp_hessian zero_lt_one).aestronglyMeasurable
    have hh00_mem : MemLp (fun q ↦ cylWeakHessian 1 w q 0 0)
        (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 1) :=
      (hessEntryCLM 0 0).comp_memLp' (hw2.memLp_hessian zero_lt_one)
    have hh00_int : Integrable (fun q ↦ cylWeakHessian 1 w q 0 0) (cylinderMeasure 1 1) :=
      hh00_mem.integrable (ENNReal.one_le_ofReal.mpr hr'_gt1.le)
    have hrhs_hess_asm : AEStronglyMeasurable
        (fun q ↦ witTBwd ρ δ hδ (fun p ↦ cylWeakHessian 1 w p 0 0) q -
          cylWeakHessian 1 w q 0 0) (cylinderMeasure 1 1) :=
      ((isCylinderContDiff_cylVRhoDelta hρ hδ hh00_int).of_le bot_le
        ).integrable.aestronglyMeasurable.sub hh00_mem.aestronglyMeasurable
    have h4_enn : eLpNorm (cylWeakHessian 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
        (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 1) ≤ ENNReal.ofReal α := by
      have hnorm : eLpNorm (cylWeakHessian 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
          (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 1) =
          eLpNorm (fun q ↦ witTBwd ρ δ hδ (fun p ↦ cylWeakHessian 1 w p 0 0) q -
            cylWeakHessian 1 w q 0 0) (ENNReal.ofReal (Real.conjExponent 4))
            (cylinderMeasure 1 1) := by
        refine le_antisymm (eLpNorm_mono_ae hdiff_hess_asm ?_) (eLpNorm_mono_ae hrhs_hess_asm ?_)
        · filter_upwards [hhess_ae, hwh00] with q hq1 hq2
          rw [hq1, mat1_norm_eq, Real.norm_eq_abs]; simp only [Pi.sub_apply, hq2]; rfl
        · filter_upwards [hhess_ae, hwh00] with q hq1 hq2
          rw [hq1, mat1_norm_eq, Real.norm_eq_abs]; simp only [Pi.sub_apply, hq2]; rfl
      rw [hnorm]
      exact hdl4 hw2 δ hδ hδ_lt4
    have hr4 : (eLpNorm (cylWeakHessian 1 (fun q ↦ witTBwd ρ δ hδ w q - w q))
        (ENNReal.ofReal (Real.conjExponent 4)) (cylinderMeasure 1 1)).toReal ≤ α :=
      ennreal_toReal_le hα.le h4_enn
    dsimp only [evolParabolicW21pNorm, evolW1pNorm, evolSpaceW1pNorm]
    dsimp only [α] at hr1 hr2 hr3 hr4
    linarith

lemma witEvol_assump2_4 :
    EvolAssump24 witEvolProb 4 4 4 4 (fun _ ↦ 1) witEvolU := by
  refine ⟨1, zero_lt_one, fun η v hη hv _ ⟨cη, hcη0, hη_ge⟩ hη0 hv1 ↦ ?_⟩
  change MemCylinderW1p 1 (ENNReal.ofReal 4) η at hη
  change MemCylinderW1p 1 (ENNReal.ofReal 4) v at hv
  change ∀ᵐ q ∂cylinderMeasure 1 1, cη ≤ η q at hη_ge
  change HasInitialTrace 1 η (fun _ ↦ 1) at hη0
  change HasTerminalTrace 1 v (fun _ ↦ 0) at hv1
  have h24 : (4 : ℝ).HolderTriple 4 2 :=
    holderTriple_of_inv_add (by norm_num) (by norm_num) (by norm_num)
  have hconj4 : Real.conjExponent 4 = 4 / 3 := by rw [Real.conjExponent]; norm_num
  let r' := ENNReal.ofReal (Real.conjExponent 4)
  have hr'_le2 : r' ≤ ENNReal.ofReal 2 := by
    rw [show r' = ENNReal.ofReal (Real.conjExponent 4) from rfl, hconj4]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hr'_le4 : r' ≤ ENNReal.ofReal 4 := by
    rw [show r' = ENNReal.ofReal (Real.conjExponent 4) from rfl, hconj4]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hr'_ge1 : 1 ≤ r' := by
    rw [show r' = ENNReal.ofReal (Real.conjExponent 4) from rfl, hconj4]
    exact ENNReal.one_le_ofReal.mpr (by norm_num)
  have hη_L4 : MemLp η (ENNReal.ofReal 4) (cylinderMeasure 1 1) := hη.memLp
  have hDv_L4 : MemLp (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1) :=
    hv.memCylinderSpaceW1p.memLp_grad zero_lt_one
  have one_cd1 : IsCylinderContDiff 1 1 (fun _ : Euc 1 × ℝ ↦ (1 : ℝ)) :=
    one_cyl_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have u_cd1 : IsCylinderContDiff 1 1 witEvolU :=
    witEvolU_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have u_cd2 : IsCylinderContDiff 1 2 witEvolU :=
    witEvolU_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  refine ⟨?_, ?_, ?_⟩
  · change MemLp (fun q ↦ witEvolProb.H q.1 (cylWeakGrad 1 v q) (η q)) r' (cylinderMeasure 1 1)
    have hsq : MemLp (fun q ↦ ‖cylWeakGrad 1 v q‖ ^ 2 / 2) r' (cylinderMeasure 1 1) := by
      have hin := memLp_bilin_of_holder (innerSL ℝ) h24 hDv_L4 hDv_L4
      have heq : (fun q ↦ ‖cylWeakGrad 1 v q‖ ^ 2 / 2) =
          fun q ↦ (1 / 2 : ℝ) • innerSL ℝ (cylWeakGrad 1 v q) (cylWeakGrad 1 v q) := by
        funext q; simp only [innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]; ring
      rw [heq]
      exact (hin.const_smul (1 / 2 : ℝ)).mono_exponent hr'_le2
    exact hsq.sub (hη_L4.mono_exponent hr'_le4)
  · change MemLp (fun q ↦ η q • witEvolProb.toStationary.gradP q.1 (cylWeakGrad 1 v q) (η q))
      r' (cylinderMeasure 1 1)
    have heq : (fun q ↦ η q • witEvolProb.toStationary.gradP q.1 (cylWeakGrad 1 v q) (η q)) =
        fun q ↦ ContinuousLinearMap.lsmul ℝ ℝ (η q) (cylWeakGrad 1 v q) := by
      funext q; simp [witEvol_gradP]
    rw [heq]
    exact (memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) h24 hη_L4 hDv_L4).mono_exponent
      hr'_le2
  · have hz_mem : MemCylinderW1p 1 (ENNReal.ofReal 4) (fun q ↦ η q - 1) :=
      hη.sub (one_cd1.memCylinderW1p zero_lt_one _)
    have hz_init : HasInitialTrace 1 (fun q ↦ η q - 1) (fun _ ↦ 0) := by
      have hsub := hη0.sub (one_cd1.hasInitialTrace zero_lt_one)
      simpa using hsub
    have hw_mem : MemCylinderW1p 1 (ENNReal.ofReal 4) (fun q ↦ v q - witEvolU q) :=
      hv.sub (u_cd1.memCylinderW1p zero_lt_one _)
    have hw_term : HasTerminalTrace 1 (fun q ↦ v q - witEvolU q) (fun _ ↦ 0) := by
      have hsub := hv1.sub (u_cd1.hasTerminalTrace zero_lt_one)
      simpa [witEvolU] using hsub
    have hη_ch : ∀ k : ℕ, ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ ∃ hδ : 0 < p.2,
        evolW1pNorm 1 1 (ENNReal.ofReal 4)
          (fun q ↦ witTFwd p.1 p.2 hδ (fun s ↦ η s - 1) q - (η q - 1)) <
          1 / ((k : ℝ) + 1) := fun k ↦ by
      obtain ⟨ρ, δ, hρ, hδ, hlt⟩ := exists_witTFwd_w14 hz_mem hz_init
        (by positivity : 0 < 1 / ((k : ℝ) + 1))
      exact ⟨(ρ, δ), hρ, hδ, hδ, hlt⟩
    choose ρηδ hρη hδη hδη' hη_bound using hη_ch
    have hv_ch : ∀ k : ℕ, ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ ∃ hδ : 0 < p.2,
        evolW1pNorm 1 1 (ENNReal.ofReal 4)
          (fun q ↦ witTBwd p.1 p.2 hδ (fun s ↦ v s - witEvolU s) q - (v q - witEvolU q)) <
          1 / ((k : ℝ) + 1) ∧
        (MemCylinderSpaceW2p 1 (ENNReal.ofReal (Real.conjExponent 4)) (fun s ↦ v s - witEvolU s) →
          evolParabolicW21pNorm 1 1 (ENNReal.ofReal (Real.conjExponent 4))
            (fun q ↦ witTBwd p.1 p.2 hδ (fun s ↦ v s - witEvolU s) q - (v q - witEvolU q)) <
            1 / ((k : ℝ) + 1)) := fun k ↦ by
      obtain ⟨ρ, δ, hρ, hδ, h1, h2⟩ := exists_witTBwd_pair hw_mem hw_term
        (by positivity : 0 < 1 / ((k : ℝ) + 1))
      exact ⟨(ρ, δ), hρ, hδ, hδ, h1, h2⟩
    choose ρvδ hρv hδv hδv' hv_bound1 hv_bound2 using hv_ch
    let ηk : ℕ → Euc 1 × ℝ → ℝ := fun k q ↦ 1 + witTFwd (ρηδ k).1 (ρηδ k).2 (hδη' k)
      (fun s ↦ η s - 1) q
    let vk : ℕ → Euc 1 × ℝ → ℝ := fun k q ↦ witEvolU q + witTBwd (ρvδ k).1 (ρvδ k).2 (hδv' k)
      (fun s ↦ v s - witEvolU s) q
    have hη_sub_eq : ∀ k, (fun q ↦ ηk k q - η q) =
        fun q ↦ witTFwd (ρηδ k).1 (ρηδ k).2 (hδη' k) (fun s ↦ η s - 1) q - (η q - 1) :=
      fun k ↦ by funext q; dsimp [ηk]; ring
    have hv_sub_eq : ∀ k, (fun q ↦ vk k q - v q) =
        fun q ↦ witTBwd (ρvδ k).1 (ρvδ k).2 (hδv' k) (fun s ↦ v s - witEvolU s) q -
          (v q - witEvolU q) := fun k ↦ by funext q; dsimp [vk]; ring
    have h_inv_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hη_lim : Tendsto (fun k ↦ evolW1pNorm 1 1 (ENNReal.ofReal 4) (fun q ↦ ηk k q - η q))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv_lim
        (fun _ ↦ evolW1pNorm_nonneg _ _ _ _) (fun k ↦ ?_)
      rw [hη_sub_eq k]; exact (hη_bound k).le
    have hv_lim : Tendsto (fun k ↦ evolW1pNorm 1 1 (ENNReal.ofReal 4) (fun q ↦ vk k q - v q))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv_lim
        (fun _ ↦ evolW1pNorm_nonneg _ _ _ _) (fun k ↦ ?_)
      rw [hv_sub_eq k]; exact (hv_bound1 k).le
    have hη_L4_diff : Tendsto
        (fun k ↦ eLpNorm (fun q ↦ ηk k q - η q) (ENNReal.ofReal 4) (cylinderMeasure 1 1))
        atTop (𝓝 0) := by
      have hreal : Tendsto (fun k ↦ (eLpNorm (fun q ↦ ηk k q - η q) (ENNReal.ofReal 4)
          (cylinderMeasure 1 1)).toReal) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hη_lim
          (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ by
            have h := evolW1pNorm_nonneg 1 1 (ENNReal.ofReal 4) (fun q ↦ ηk k q - η q)
            dsimp [evolW1pNorm, evolSpaceW1pNorm] at h ⊢
            linarith [ENNReal.toReal_nonneg (a := eLpNorm (cylWeakGrad 1 (fun q ↦ ηk k q - η q))
              (ENNReal.ofReal 4) (cylinderMeasure 1 1)),
              ENNReal.toReal_nonneg (a := eLpNorm (cylWeakTimeDeriv 1 (fun q ↦ ηk k q - η q))
              (ENNReal.ofReal 4) (cylinderMeasure 1 1))])
      have hηk_cd : ∀ k, IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (ηk k) := fun k ↦
        one_cyl_cd.add (witTFwd_isCylinderContDiff_top (hρη k) (hδη k)
          (hz_mem.memLp.integrable (by norm_num)))
      have hlt_top : ∀ k, eLpNorm (fun q ↦ ηk k q - η q) (ENNReal.ofReal 4)
          (cylinderMeasure 1 1) ≠ ⊤ := fun k ↦
        (((hηk_cd k).of_le bot_le).memLp _ |>.sub hη_L4).eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.tendsto_ofReal hreal).congr fun k ↦ ENNReal.ofReal_toReal (hlt_top k)
    have hDv_L4_diff : Tendsto
        (fun k ↦ eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
          (ENNReal.ofReal 4) (cylinderMeasure 1 1)) atTop (𝓝 0) := by
      have hreal : Tendsto (fun k ↦ (eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
          (ENNReal.ofReal 4) (cylinderMeasure 1 1)).toReal) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv_lim
          (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦ ?_)
        have hvk_cd : IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (vk k) :=
          witEvolU_cd.add (isCylinderContDiff_cylVRhoDelta (hρv k) (hδv k)
            (hw_mem.memLp.integrable (by norm_num)))
        have hwg_eq : cylWeakGrad 1 (fun q ↦ vk k q - v q) =ᵐ[cylinderMeasure 1 1]
            fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q :=
          (((hvk_cd.of_le (WithTop.coe_le_coe.mpr (by simp))).hasCylinderWeakGrad).sub
            (hv.memCylinderSpaceW1p.hasCylinderWeakGrad zero_lt_one)).cylWeakGrad_ae_eq
            zero_lt_one
        rw [← eLpNorm_congr_ae hwg_eq]
        dsimp [evolW1pNorm, evolSpaceW1pNorm]
        linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun q ↦ vk k q - v q)
          (ENNReal.ofReal 4) (cylinderMeasure 1 1)),
          ENNReal.toReal_nonneg (a := eLpNorm (cylWeakTimeDeriv 1 (fun q ↦ vk k q - v q))
          (ENNReal.ofReal 4) (cylinderMeasure 1 1))]
      have hvk_cd : ∀ k, IsCylinderContDiff 1 ((⊤ : ℕ∞) : WithTop ℕ∞) (vk k) := fun k ↦
        witEvolU_cd.add (isCylinderContDiff_cylVRhoDelta (hρv k) (hδv k)
          (hw_mem.memLp.integrable (by norm_num)))
      have hlt_top : ∀ k, eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
          (ENNReal.ofReal 4) (cylinderMeasure 1 1) ≠ ⊤ := fun k ↦
        (((hvk_cd k).grad_of_top.of_le bot_le).memLp _ |>.sub hDv_L4).eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.tendsto_ofReal hreal).congr fun k ↦ ENNReal.ofReal_toReal (hlt_top k)
    refine ⟨ηk, vk, fun k ↦ ?_, hη_lim, hv_lim, fun hv2 ↦ ?_, ?_, ?_⟩
    · refine ⟨one_cyl_cd.add (witTFwd_isCylinderContDiff_top (hρη k) (hδη k)
          (hz_mem.memLp.integrable (by norm_num))), fun q ↦ ?_,
        witEvolU_cd.add (isCylinderContDiff_cylVRhoDelta (hρv k) (hδv k)
          (hw_mem.memLp.integrable (by norm_num))), fun x ↦ ?_, fun x ↦ ?_⟩
      · let c₁ := min cη 1 / 2
        have hc₁0 : 0 < c₁ := by positivity
        have hc₁1 : c₁ ≤ 1 := by dsimp [c₁]; linarith [min_le_right cη 1]
        have hle := witTFwd_add_one_ge (hρη k) (hδη k) hc₁1
          (hz_mem.memLp.integrable (by norm_num))
          (hη_ge.mono fun s hs ↦ by
            have : c₁ ≤ cη := by dsimp [c₁]; linarith [min_le_left cη 1]
            linarith) q
        exact hc₁0.trans_le hle
      · dsimp [ηk, witTFwd]
        rw [cylEtaRhoDelta_eq_zero_of_le_zero one_per2 (fun _ ↦ zero_lt_one)
          (hρη k) (hδη k) (hz_mem.memLp.integrable (by norm_num)) x le_rfl, add_zero]
        rfl
      · have hcb : witTBwd (ρvδ k).1 (ρvδ k).2 (hδv' k) (fun s ↦ v s - witEvolU s) (x, 1) = 0 :=
          cylVRhoDelta_eq_zero_of_ge (hρv k) (hδv k)
            (hw_mem.memLp.integrable (by norm_num)) x le_rfl
        change witEvolU (x, 1) +
          witTBwd (ρvδ k).1 (ρvδ k).2 (hδv' k) (fun s ↦ v s - witEvolU s) (x, 1) = 0
        rw [hcb, add_zero, show witEvolU (x, 1) = 0 by simp [witEvolU]]
    · change MemCylinderParabolicW21p 1 r' v at hv2
      have hw2 : MemCylinderSpaceW2p 1 r' (fun s ↦ v s - witEvolU s) :=
        hv2.2.sub (u_cd2.memCylinderSpaceW2p _)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv_lim
        (fun _ ↦ evolParabolicW21pNorm_nonneg _ _ _ _) (fun k ↦ ?_)
      rw [hv_sub_eq k]; exact (hv_bound2 k hw2).le
    · change Tendsto (fun k ↦ eLpNorm (fun q ↦ witEvolProb.H q.1 (cylGrad (vk k) q) (ηk k q) -
          witEvolProb.H q.1 (cylWeakGrad 1 v q) (η q)) r' (cylinderMeasure 1 1)) atTop (𝓝 0)
      have h_bd : ∀ k : ℕ, eLpNorm (fun q ↦ witEvolProb.H q.1 (cylGrad (vk k) q) (ηk k q) -
          witEvolProb.H q.1 (cylWeakGrad 1 v q) (η q)) r' (cylinderMeasure 1 1) ≤
          (1 / 2 : ℝ≥0∞) *
            (eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
            2 * eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1)) *
            eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
          eLpNorm (fun q ↦ ηk k q - η q) (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
        intro k
        have hvk_cd := witEvolU_cd.add (isCylinderContDiff_cylVRhoDelta (hρv k) (hδv k)
          (hw_mem.memLp.integrable (by norm_num)))
        have hηk_cd := one_cyl_cd.add (witTFwd_isCylinderContDiff_top (hρη k) (hδη k)
          (hz_mem.memLp.integrable (by norm_num)))
        have hDvk_L4 : MemLp (cylGrad (vk k)) (ENNReal.ofReal 4) (cylinderMeasure 1 1) :=
          (hvk_cd.grad_of_top.of_le bot_le).memLp _
        have hηk_L4 : MemLp (ηk k) (ENNReal.ofReal 4) (cylinderMeasure 1 1) :=
          (hηk_cd.of_le bot_le).memLp _
        have hadd_L4 : MemLp (fun q ↦ cylGrad (vk k) q + cylWeakGrad 1 v q)
            (ENNReal.ofReal 4) (cylinderMeasure 1 1) := hDvk_L4.add hDv_L4
        have hsub_L4 : MemLp (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
            (ENNReal.ofReal 4) (cylinderMeasure 1 1) := hDvk_L4.sub hDv_L4
        have ht1 : MemLp (fun q ↦ (1 / 2 : ℝ) •
            innerSL ℝ (cylGrad (vk k) q + cylWeakGrad 1 v q)
              (cylGrad (vk k) q - cylWeakGrad 1 v q)) r' (cylinderMeasure 1 1) :=
          ((memLp_bilin_of_holder (innerSL ℝ) h24 hadd_L4 hsub_L4).const_smul
            (1 / 2 : ℝ)).mono_exponent hr'_le2
        have ht2 : MemLp (fun q ↦ ηk k q - η q) r' (cylinderMeasure 1 1) :=
          (hηk_L4.sub hη_L4).mono_exponent hr'_le4
        have heqH : (fun q ↦ witEvolProb.H q.1 (cylGrad (vk k) q) (ηk k q) -
              witEvolProb.H q.1 (cylWeakGrad 1 v q) (η q)) =
            (fun q ↦ (1 / 2 : ℝ) • innerSL ℝ (cylGrad (vk k) q + cylWeakGrad 1 v q)
                (cylGrad (vk k) q - cylWeakGrad 1 v q)) - (fun q ↦ ηk k q - η q) := by
          funext q; dsimp [witEvolProb]
          simp only [inner_add_left, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_comm (cylWeakGrad 1 v q) (cylGrad (vk k) q)]
          ring
        rw [heqH]
        have htri := eLpNorm_sub_le (μ := cylinderMeasure 1 1) hr'_ge1
          (f := fun q ↦ (1 / 2 : ℝ) • innerSL ℝ (cylGrad (vk k) q + cylWeakGrad 1 v q)
            (cylGrad (vk k) q - cylWeakGrad 1 v q)) (g := fun q ↦ ηk k q - η q)
        have hmono2 : eLpNorm (fun q ↦ (1 / 2 : ℝ) • innerSL ℝ
            (cylGrad (vk k) q + cylWeakGrad 1 v q) (cylGrad (vk k) q - cylWeakGrad 1 v q))
            r' (cylinderMeasure 1 1) ≤
            ENNReal.ofReal (1 / 2) *
              eLpNorm (fun q ↦ innerSL ℝ (cylGrad (vk k) q + cylWeakGrad 1 v q)
                (cylGrad (vk k) q - cylWeakGrad 1 v q))
                (ENNReal.ofReal 2) (cylinderMeasure 1 1) := by
          have hm := eLpNorm_mono_exponent_cylinderMeasure zero_le_one hr'_le2
            ht1.aestronglyMeasurable
          rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hm
          refine hm.trans_eq ?_
          change eLpNorm ((1 / 2 : ℝ) • fun q ↦ innerSL ℝ _ _) _ _ = _
          rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num)]
        have hmono4 : eLpNorm (fun q ↦ ηk k q - η q) r' (cylinderMeasure 1 1) ≤
            eLpNorm (fun q ↦ ηk k q - η q) (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
          have hm := eLpNorm_mono_exponent_cylinderMeasure zero_le_one hr'_le4
            ht2.aestronglyMeasurable
          rwa [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hm
        have hbil := eLpNorm_bilin_cyl_le (innerSL ℝ) h24 hadd_L4 hsub_L4
        have hadd_le : eLpNorm (fun q ↦ cylGrad (vk k) q + cylWeakGrad 1 v q)
            (ENNReal.ofReal 4) (cylinderMeasure 1 1) ≤
            eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
            2 * eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
          have hsp : (fun q ↦ cylGrad (vk k) q + cylWeakGrad 1 v q) =
              (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q) +
                (fun q ↦ (2 : ℝ) • cylWeakGrad 1 v q) := by
            funext q; simp [two_smul, sub_add_add_cancel]
          rw [hsp]
          have htri2 := eLpNorm_add_le (μ := cylinderMeasure 1 1)
            (ENNReal.one_le_ofReal.mpr (by norm_num : (1 : ℝ) ≤ 4))
            (f := fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
            (g := fun q ↦ (2 : ℝ) • cylWeakGrad 1 v q)
          have h2eq : eLpNorm (fun q ↦ (2 : ℝ) • cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) =
              2 * eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
            change eLpNorm ((2 : ℝ) • cylWeakGrad 1 v) _ _ = _
            rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num),
              ENNReal.ofReal_ofNat]
          exact htri2.trans_eq (by rw [h2eq])
        have hh_eq : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        have h1e : ENNReal.ofReal ‖innerSL ℝ (E := Euc 1)‖ ≤ 1 := by
          simpa using ENNReal.ofReal_le_ofReal (opNorm_innerSL_le (Euc 1))
        refine htri.trans (add_le_add (hmono2.trans ?_) hmono4)
        calc ENNReal.ofReal (1 / 2) * eLpNorm _ (ENNReal.ofReal 2) _
            ≤ (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal ‖innerSL ℝ (E := Euc 1)‖ *
                eLpNorm (fun q ↦ cylGrad (vk k) q + cylWeakGrad 1 v q) _ _ *
                eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q) _ _) := by
              rw [hh_eq]; exact mul_le_mul_of_nonneg_left hbil bot_le
          _ ≤ (1 / 2 : ℝ≥0∞) * (1 * _ * _) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul' h1e hadd_le) bot_le) bot_le
          _ = _ := by rw [one_mul]; ring
      have h_rhs : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) *
          (eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
            (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
          2 * eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1)) *
          eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
            (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
          eLpNorm (fun q ↦ ηk k q - η q) (ENNReal.ofReal 4) (cylinderMeasure 1 1))
          atTop (𝓝 0) := by
        have hfac1 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) *
            (eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
            2 * eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1))) atTop
            (𝓝 ((1 / 2 : ℝ≥0∞) * (0 + 2 * eLpNorm (cylWeakGrad 1 v)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1)))) :=
          ENNReal.Tendsto.const_mul (hDv_L4_diff.add tendsto_const_nhds) (by simp)
        have h2top : (1 / 2 : ℝ≥0∞) * (0 + 2 * eLpNorm (cylWeakGrad 1 v)
            (ENNReal.ofReal 4) (cylinderMeasure 1 1)) ≠ ⊤ :=
          ENNReal.mul_ne_top (by simp)
            (ENNReal.add_ne_top.mpr ⟨ENNReal.zero_ne_top,
              ENNReal.mul_ne_top ENNReal.ofNat_ne_top hDv_L4.eLpNorm_lt_top.ne⟩)
        have hmul := ENNReal.Tendsto.mul hfac1 (Or.inr ENNReal.zero_ne_top)
          hDv_L4_diff (Or.inr h2top)
        rw [mul_zero] at hmul
        simpa using hmul.add hη_L4_diff
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
        (fun _ ↦ bot_le) h_bd
    · change Tendsto (fun k ↦ eLpNorm (fun q ↦ ηk k q • witEvolProb.toStationary.gradP q.1
            (cylGrad (vk k) q) (ηk k q) -
          η q • witEvolProb.toStationary.gradP q.1 (cylWeakGrad 1 v q) (η q))
            r' (cylinderMeasure 1 1)) atTop (𝓝 0)
      have h_bd : ∀ k : ℕ, eLpNorm (fun q ↦ ηk k q • witEvolProb.toStationary.gradP q.1
            (cylGrad (vk k) q) (ηk k q) -
          η q • witEvolProb.toStationary.gradP q.1 (cylWeakGrad 1 v q) (η q))
            r' (cylinderMeasure 1 1) ≤
          eLpNorm (fun q ↦ ηk k q - η q) (ENNReal.ofReal 4) (cylinderMeasure 1 1) *
            (eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
            eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1)) +
          eLpNorm η (ENNReal.ofReal 4) (cylinderMeasure 1 1) *
            eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
        intro k
        have hvk_cd := witEvolU_cd.add (isCylinderContDiff_cylVRhoDelta (hρv k) (hδv k)
          (hw_mem.memLp.integrable (by norm_num)))
        have hηk_cd := one_cyl_cd.add (witTFwd_isCylinderContDiff_top (hρη k) (hδη k)
          (hz_mem.memLp.integrable (by norm_num)))
        have hDvk_L4 : MemLp (cylGrad (vk k)) (ENNReal.ofReal 4) (cylinderMeasure 1 1) :=
          (hvk_cd.grad_of_top.of_le bot_le).memLp _
        have hηk_L4 : MemLp (ηk k) (ENNReal.ofReal 4) (cylinderMeasure 1 1) :=
          (hηk_cd.of_le bot_le).memLp _
        have ht1 : MemLp (fun q ↦ ContinuousLinearMap.lsmul ℝ ℝ (ηk k q - η q) (cylGrad (vk k) q))
            r' (cylinderMeasure 1 1) :=
          (memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) h24
            (hηk_L4.sub hη_L4) hDvk_L4).mono_exponent hr'_le2
        have ht2 : MemLp (fun q ↦ ContinuousLinearMap.lsmul ℝ ℝ (η q)
            (cylGrad (vk k) q - cylWeakGrad 1 v q)) r' (cylinderMeasure 1 1) :=
          (memLp_bilin_of_holder (ContinuousLinearMap.lsmul ℝ ℝ) h24
            hη_L4 (hDvk_L4.sub hDv_L4)).mono_exponent hr'_le2
        have heqG : (fun q ↦ ηk k q • witEvolProb.toStationary.gradP q.1
              (cylGrad (vk k) q) (ηk k q) -
            η q • witEvolProb.toStationary.gradP q.1 (cylWeakGrad 1 v q) (η q)) =
            (fun q ↦ ContinuousLinearMap.lsmul ℝ ℝ (ηk k q - η q) (cylGrad (vk k) q)) +
            (fun q ↦ ContinuousLinearMap.lsmul ℝ ℝ (η q)
              (cylGrad (vk k) q - cylWeakGrad 1 v q)) := by
          funext q; simp only [witEvol_gradP, ContinuousLinearMap.lsmul_apply, Pi.add_apply]
          rw [sub_smul, smul_sub]; abel
        rw [heqG]
        have htri := eLpNorm_add_le (μ := cylinderMeasure 1 1) hr'_ge1
          (f := fun q ↦ ContinuousLinearMap.lsmul ℝ ℝ (ηk k q - η q) (cylGrad (vk k) q))
          (g := fun q ↦ ContinuousLinearMap.lsmul ℝ ℝ (η q)
            (cylGrad (vk k) q - cylWeakGrad 1 v q))
        have h1e : ENNReal.ofReal ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc 1)‖ ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (opNorm_lsmul_le (Euc 1))
        have hDvk_le : eLpNorm (cylGrad (vk k)) (ENNReal.ofReal 4) (cylinderMeasure 1 1) ≤
            eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
            eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1) := by
          have hsp : cylGrad (vk k) =
              (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q) + cylWeakGrad 1 v := by
            funext q; simp
          conv_lhs => rw [hsp]
          exact eLpNorm_add_le (μ := cylinderMeasure 1 1)
            (f := fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q) (g := cylWeakGrad 1 v)
            (ENNReal.one_le_ofReal.mpr (by norm_num : (1 : ℝ) ≤ 4))
        refine htri.trans (add_le_add ?_ ?_)
        · have hm := eLpNorm_mono_exponent_cylinderMeasure zero_le_one hr'_le2
            ht1.aestronglyMeasurable
          rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hm
          have hb := eLpNorm_bilin_cyl_le (ContinuousLinearMap.lsmul ℝ ℝ) h24
            (hηk_L4.sub hη_L4) hDvk_L4
          calc eLpNorm _ r' _ ≤ eLpNorm _ (ENNReal.ofReal 2) _ := hm
            _ ≤ ENNReal.ofReal ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc 1)‖ * _ * _ := hb
            _ ≤ 1 * eLpNorm (fun q ↦ ηk k q - η q) (ENNReal.ofReal 4) _ *
                  (eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q) _ _ +
                    eLpNorm (cylWeakGrad 1 v) _ _) :=
              mul_le_mul' (mul_le_mul_of_nonneg_right h1e bot_le) hDvk_le
            _ = _ := by rw [one_mul]
        · have hm := eLpNorm_mono_exponent_cylinderMeasure zero_le_one hr'_le2
            ht2.aestronglyMeasurable
          rw [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] at hm
          have hb := eLpNorm_bilin_cyl_le (ContinuousLinearMap.lsmul ℝ ℝ) h24
            hη_L4 (hDvk_L4.sub hDv_L4)
          calc eLpNorm _ r' _ ≤ eLpNorm _ (ENNReal.ofReal 2) _ := hm
            _ ≤ ENNReal.ofReal ‖ContinuousLinearMap.lsmul ℝ ℝ (E := Euc 1)‖ * _ * _ := hb
            _ ≤ 1 * eLpNorm η (ENNReal.ofReal 4) _ *
                  eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q) _ _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1e bot_le) bot_le
            _ = _ := by rw [one_mul]
      have h_rhs : Tendsto (fun k : ℕ ↦
          eLpNorm (fun q ↦ ηk k q - η q) (ENNReal.ofReal 4) (cylinderMeasure 1 1) *
            (eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
            eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1)) +
          eLpNorm η (ENNReal.ofReal 4) (cylinderMeasure 1 1) *
            eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1)) atTop (𝓝 0) := by
        have hfac2 : Tendsto (fun k : ℕ ↦
            eLpNorm (fun q ↦ cylGrad (vk k) q - cylWeakGrad 1 v q)
              (ENNReal.ofReal 4) (cylinderMeasure 1 1) +
            eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1)) atTop
            (𝓝 (0 + eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1))) :=
          hDv_L4_diff.add tendsto_const_nhds
        have h2top : 0 + eLpNorm (cylWeakGrad 1 v) (ENNReal.ofReal 4) (cylinderMeasure 1 1) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨ENNReal.zero_ne_top, hDv_L4.eLpNorm_lt_top.ne⟩
        have hm1 := ENNReal.Tendsto.mul hη_L4_diff (Or.inr h2top) hfac2 (Or.inr ENNReal.zero_ne_top)
        have hm2 := ENNReal.Tendsto.const_mul hDv_L4_diff (Or.inr hη_L4.eLpNorm_lt_top.ne)
        rw [zero_mul] at hm1; rw [mul_zero] at hm2
        simpa using hm1.add hm2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
        (fun _ ↦ bot_le) h_bd

lemma witEvol_weakSol :
    IsEvolutionaryWeakSol witEvolProb 4 4 (fun _ ↦ 1) witEvolU := by
  have hm_lp : MemLp (fun _ : Euc 1 × ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 4) (cylinderMeasure 1 1) :=
    (one_cyl_cd.of_le bot_le).memLp _
  have hu_cd1 : IsCylinderContDiff 1 1 witEvolU :=
    witEvolU_cd.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hu_w1 : MemCylinderSpaceW1p 1 (ENNReal.ofReal 4) witEvolU :=
    hu_cd1.memCylinderSpaceW1p _
  refine ⟨hm_lp, hu_w1, ae_of_all _ fun _ ↦ zero_le_one, fun η v hη hη_pos hη0 hv hv1 ↦ ?_⟩
  change ∀ x, v (x, 1) = 0 at hv1
  change ∀ x, η (x, 0) = 1 at hη0
  change 0 ≤ ∫ q in cylinderSet 1 1,
    ((η q - 1) * (cylTimeDeriv v q + witEvolProb.a q.1 * cylLaplacian v q -
        witEvolProb.H q.1 (cylGrad v q) (η q)) +
      (v q - witEvolU q) * (cylTimeDeriv η q - cylLaplacian (fun p ↦ witEvolProb.a p.1 * η p) q -
        cylSpatialDiv (fun p ↦ η p • witEvolProb.toStationary.gradP p.1 (cylGrad v p) (η p))
          q))
  have hη_mem : ∀ q : Euc 1 × ℝ, q.2 ∈ Set.Icc 0 1 → 0 < η q := hη_pos
  have hη0_cd : IsCylinderContDiff 1 0 η := hη.of_le bot_le
  have hη1_cd : IsCylinderContDiff 1 1 η := hη.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hη2_cd : IsCylinderContDiff 1 2 η := hη.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hv0_cd : IsCylinderContDiff 1 0 v := hv.of_le bot_le
  have hv1_cd : IsCylinderContDiff 1 1 v := hv.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hv2_cd : IsCylinderContDiff 1 2 v := hv.of_le (WithTop.coe_le_coe.mpr (by simp))
  have hη_dt := hη1_cd.timeDeriv
  have hv_dt := hv1_cd.timeDeriv
  have hv_lap := hv2_cd.laplacian
  have hη_lap := hη2_cd.laplacian
  have hF_cd : IsCylinderContDiff 1 1 (fun p ↦ η p • cylGrad v p) := by
    have hvg := hv.grad_of_top.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))
    exact ⟨hη1_cd.1.smul hvg.1, fun x t k ↦ by dsimp only; rw [hη1_cd.2 x t k, hvg.2 x t k]⟩
  have hF_div : IsCylinderContDiff 1 0 (cylSpatialDiv (fun p ↦ η p • cylGrad v p)) := by
    let F0 : Euc 1 × ℝ → ℝ := fun p ↦ (η p • cylGrad v p) 0
    have hF0_eq : F0 = fun p ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) (η p • cylGrad v p) :=
      rfl
    have hF0_cd : IsCylinderContDiff 1 1 F0 :=
      ⟨hF0_eq ▸ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp hF_cd.1,
        fun x t k ↦ by simp only [F0, hF_cd.2 x t k]⟩
    have hdiv_eq : cylSpatialDiv (fun p ↦ η p • cylGrad v p) = cylPartialDeriv 0 F0 := by
      funext q; simp [F0, cylSpatialDiv, spatialDiv_apply, cylPartialDeriv]
    rw [hdiv_eq]
    exact hF0_cd.partialDeriv 0
  have hIBP_t1 := integral_cylinderSet_mul_cylTimeDeriv_eq zero_le_one (hη1_cd.sub
    (one_cyl_cd.of_le (WithTop.coe_le_coe.mpr (by simp)))) hv1_cd
  have hIBP_t1_0 : ∫ q in cylinderSet 1 1,
      ((η q - 1) * cylTimeDeriv v q + v q * cylTimeDeriv η q) = 0 := by
    have hbd1 : (∫ x in unitCube 1, (η (x, 1) - 1) * v (x, 1)) -
        ∫ x in unitCube 1, (η (x, 0) - 1) * v (x, 0) = 0 := by
      simp [hv1, hη0]
    rw [hbd1] at hIBP_t1
    have hcongr : (fun q ↦ (η q - 1) * cylTimeDeriv v q +
          cylTimeDeriv (fun p ↦ η p - 1) q * v q) =
        fun q ↦ (η q - 1) * cylTimeDeriv v q + v q * cylTimeDeriv η q := by
      funext q
      have hdt : cylTimeDeriv (fun p ↦ η p - 1) q = cylTimeDeriv η q := by
        change deriv (fun s ↦ η (q.1, s) - 1) q.2 = deriv (fun s ↦ η (q.1, s)) q.2
        exact deriv_sub_const 1
      rw [hdt, mul_comm (cylTimeDeriv η q)]
    rwa [hcongr] at hIBP_t1
  have hIBP_t2 := integral_cylinderSet_mul_cylTimeDeriv_eq zero_le_one hu_cd1 hη1_cd
  have hIBP_t2_eq : ∫ q in cylinderSet 1 1, (- witEvolU q * cylTimeDeriv η q) =
      ∫ q in cylinderSet 1 1, (1 - η q) := by
    have hbd2 : (∫ x in unitCube 1, witEvolU (x, 1) * η (x, 1)) -
        ∫ x in unitCube 1, witEvolU (x, 0) * η (x, 0) = -1 := by
      have h_at1 : ∀ x, witEvolU (x, 1) * η (x, 1) = 0 := fun x ↦ by simp [witEvolU]
      have h_at0 : ∀ x, witEvolU (x, 0) * η (x, 0) = 1 := fun x ↦ by simp [witEvolU, hη0 x]
      simp_rw [h_at1, h_at0]
      rw [integral_zero, zero_sub, ← torusMeasure_eq, integral_const, smul_eq_mul, mul_one,
        Measure.real, show torusMeasure 1 Set.univ = 1 by simp, ENNReal.toReal_one]
    rw [hbd2] at hIBP_t2
    have hcon : (fun q ↦ witEvolU q * cylTimeDeriv η q + cylTimeDeriv witEvolU q * η q) =
        fun q ↦ witEvolU q * cylTimeDeriv η q - η q := by
      funext q; rw [cylTimeDeriv_witEvolU]; ring
    rw [hcon] at hIBP_t2
    have hi1 : Integrable (fun q ↦ witEvolU q * cylTimeDeriv η q) (cylinderMeasure 1 1) :=
      (((witEvolU_cd.of_le bot_le).mul hη_dt)).integrable
    have hi2 : Integrable η (cylinderMeasure 1 1) := hη0_cd.integrable
    have hi_one : ∫ _ : Euc 1 × ℝ, (1 : ℝ) ∂cylinderMeasure 1 1 = 1 := by
      rw [integral_const, smul_eq_mul, mul_one,
        Measure.real, cylinderMeasure_univ zero_le_one, ENNReal.toReal_ofReal zero_le_one]
    simp_rw [setIntegral_cylinderSet_eq_cylinder] at hIBP_t2 ⊢
    rw [integral_sub hi1 hi2] at hIBP_t2
    rw [integral_sub (integrable_const 1) hi2, hi_one,
      show (fun q ↦ -witEvolU q * cylTimeDeriv η q) = fun q ↦ -(witEvolU q * cylTimeDeriv η q) by
        funext q; ring,
      integral_neg]
    linarith
  have hIBP_sp : ∫ q in cylinderSet 1 1, ((η q - 1) * cylLaplacian v q -
      (v q - witEvolU q) * cylLaplacian (fun p ↦ 1 * η p) q) = 0 := by
    have hi_sp : Integrable (fun q ↦ (η q - 1) * cylLaplacian v q -
        (v q - witEvolU q) * cylLaplacian (fun p ↦ 1 * η p) q) (cylinderMeasure 1 1) :=
      (((hη0_cd.sub (one_cyl_cd.of_le bot_le)).mul hv_lap).sub
        (((hv0_cd.sub (witEvolU_cd.of_le bot_le)).mul
          (by simpa [one_mul] using hη_lap)))).integrable
    rw [integral_cylinderSet_eq hi_sp]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ ?_
    let fA : Euc 1 → ℝ := fun x ↦
      η (x, t) * Δ (fun y ↦ v (y, t)) x - Δ (fun y ↦ η (y, t)) x * v (x, t)
    let fB : Euc 1 → ℝ := fun x ↦ Δ (fun y ↦ v (y, t)) x
    let fC : Euc 1 → ℝ := fun x ↦ (1 - t) • Δ (fun y ↦ η (y, t)) x
    have hsp_eq : (fun x : Euc 1 ↦ (η (x, t) - 1) * cylLaplacian v (x, t) -
          (v (x, t) - witEvolU (x, t)) * cylLaplacian (fun p ↦ 1 * η p) (x, t)) =
        fun x ↦ (fA x - fB x) + fC x := by
      funext x
      have h1e : cylLaplacian (fun p ↦ 1 * η p) (x, t) = Δ (fun y ↦ η (y, t)) x := by
        simp [cylLaplacian]
      rw [h1e]; dsimp only [cylLaplacian, witEvolU, smul_eq_mul, fA, fB, fC]; ring
    rw [hsp_eq]
    have hηt : IsPeriodicContDiff 2 (fun y ↦ η (y, t)) := hη2_cd.slice t
    have hvt : IsPeriodicContDiff 2 (fun y ↦ v (y, t)) := hv2_cd.slice t
    have hηt02 : IsPeriodicContDiff (0 + 2) (fun y ↦ η (y, t)) := by simpa using hηt
    have hvt02 : IsPeriodicContDiff (0 + 2) (fun y ↦ v (y, t)) := by simpa using hvt
    have hiA : Integrable fA (torusMeasure 1) :=
      (((hηt.of_le bot_le).mul hvt02.laplacian_periodic).sub
        (hηt02.laplacian_periodic.mul (hvt.of_le bot_le))).integrable
    have hiB : Integrable fB (torusMeasure 1) :=
      hvt02.laplacian_periodic.integrable
    have hiC : Integrable fC (torusMeasure 1) :=
      (hηt02.laplacian_periodic.integrable).smul (1 - t)
    have hiAB : Integrable (fun x ↦ fA x - fB x) (torusMeasure 1) := hiA.sub hiB
    simp_rw [← torusMeasure_eq]
    rw [integral_add hiAB hiC, integral_sub hiA hiB]
    have h0A : ∫ x, fA x ∂torusMeasure 1 = 0 := by
      have hi1 := ((hηt.of_le bot_le).mul hvt02.laplacian_periodic).integrable
      have hi2 := (hηt02.laplacian_periodic.mul (hvt.of_le bot_le)).integrable
      dsimp only [fA]
      rw [integral_sub hi1 hi2]
      simp_rw [torusMeasure_eq]
      rw [integral_mul_laplacian_comm hηt hvt,
        show (fun x ↦ Δ (fun y ↦ η (y, t)) x * v (x, t)) =
          fun x ↦ v (x, t) * Δ (fun y ↦ η (y, t)) x by funext x; ring]
      exact sub_self _
    have h0B : ∫ x, fB x ∂torusMeasure 1 = 0 := by
      rw [torusMeasure_eq]; exact integral_laplacian_unitCube_eq_zero hvt
    have h0C : ∫ x, fC x ∂torusMeasure 1 = 0 := by
      dsimp only [fC]
      rw [integral_smul, torusMeasure_eq, integral_laplacian_unitCube_eq_zero hηt, smul_zero]
    rw [h0A, h0B, h0C]; norm_num
  have hdiff_w12 : MemCylinderSpaceW1p 1 (ENNReal.ofReal 2) (fun q ↦ v q - witEvolU q) :=
    (hv1_cd.sub hu_cd1).memCylinderSpaceW1p _
  have hIBP_div := memCylinderSpaceW1p_integral_inner_eq_neg_mul_cylSpatialDiv zero_lt_one
    (by norm_num : (1 : ℝ) < 2) hdiff_w12 hF_cd
  have hwg_diff : cylWeakGrad 1 (fun q ↦ v q - witEvolU q) =ᵐ[cylinderMeasure 1 1]
      cylGrad v := by
    have hg0 : cylWeakGrad 1 (fun q ↦ v q - witEvolU q) =ᵐ[cylinderMeasure 1 1]
        cylGrad (fun q ↦ v q - witEvolU q) :=
      (hv1_cd.sub hu_cd1).hasCylinderWeakGrad.cylWeakGrad_ae_eq zero_lt_one
    refine hg0.mono fun q hq ↦ ?_
    rw [hq]
    change ∇ (fun y ↦ v (y, q.2) - (1 - q.2)) q.1 = ∇ (fun y ↦ v (y, q.2)) q.1
    simp [gradient, fderiv_sub_const]
  have hdiv_eq : ∫ q in cylinderSet 1 1,
      (-(v q - witEvolU q) * cylSpatialDiv (fun p ↦ η p • cylGrad v p) q) =
      ∫ q in cylinderSet 1 1, η q * ‖cylGrad v q‖ ^ 2 := by
    have heq1 : ∫ q in cylinderSet 1 1, ⟪cylWeakGrad 1 (fun q ↦ v q - witEvolU q) q,
          η q • cylGrad v q⟫_ℝ =
        ∫ q in cylinderSet 1 1, η q * ‖cylGrad v q‖ ^ 2 := by
      simp_rw [setIntegral_cylinderSet_eq_cylinder]
      refine integral_congr_ae (hwg_diff.mono fun q hq ↦ ?_)
      dsimp only
      rw [hq, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hneg : (fun q ↦ -(v q - witEvolU q) * cylSpatialDiv (fun p ↦ η p • cylGrad v p) q) =
        fun q ↦ -((v q - witEvolU q) * cylSpatialDiv (fun p ↦ η p • cylGrad v p) q) := by
      funext q; ring
    rw [hneg, setIntegral_cylinderSet_eq_cylinder, integral_neg,
      ← setIntegral_cylinderSet_eq_cylinder, ← hIBP_div]
    exact heq1
  have hv_grad_cd : IsCylinderContDiff 1 0 (cylGrad v) := hv.grad_of_top.of_le bot_le
  have hRHS_pos : 0 ≤ ∫ q in cylinderSet 1 1,
      ((η q - 1) ^ 2 + ((η q + 1) / 2) * ‖cylGrad v q‖ ^ 2) := by
    refine setIntegral_nonneg (measurableSet_cylinderSet 1 1) fun q hq ↦ ?_
    have hq_pos : 0 < η q := hη_mem q (Set.Ioo_subset_Icc_self hq.2)
    positivity
  have h_tot : ∫ q in cylinderSet 1 1,
      ((η q - 1) * (cylTimeDeriv v q + witEvolProb.a q.1 * cylLaplacian v q -
          witEvolProb.H q.1 (cylGrad v q) (η q)) +
        (v q - witEvolU q) * (cylTimeDeriv η q - cylLaplacian (fun p ↦ witEvolProb.a p.1 * η p) q -
          cylSpatialDiv (fun p ↦ η p • witEvolProb.toStationary.gradP p.1 (cylGrad v p) (η p))
            q)) =
      ∫ q in cylinderSet 1 1, ((η q - 1) ^ 2 + ((η q + 1) / 2) * ‖cylGrad v q‖ ^ 2) := by
    let t1 : Euc 1 × ℝ → ℝ := fun q ↦ (η q - 1) * cylTimeDeriv v q + v q * cylTimeDeriv η q
    let t2 : Euc 1 × ℝ → ℝ := fun q ↦ -witEvolU q * cylTimeDeriv η q
    let tsp : Euc 1 × ℝ → ℝ := fun q ↦ (η q - 1) * cylLaplacian v q -
      (v q - witEvolU q) * cylLaplacian (fun p ↦ 1 * η p) q
    let tpot : Euc 1 × ℝ → ℝ := fun q ↦ (η q - 1) * η q
    let tq1 : Euc 1 × ℝ → ℝ := fun q ↦ -(η q - 1) * (‖cylGrad v q‖ ^ 2 / 2)
    let tdiv : Euc 1 × ℝ → ℝ := fun q ↦
      -(v q - witEvolU q) * cylSpatialDiv (fun p ↦ η p • cylGrad v p) q
    have hcd_neg : ∀ {f : Euc 1 × ℝ → ℝ}, IsCylinderContDiff 1 0 f →
        IsCylinderContDiff 1 0 (fun q ↦ -f q) := fun hf ↦
      ⟨hf.1.neg, fun x t k ↦ by dsimp only; rw [hf.2 x t k]⟩
    have hcd_norm_sq : IsCylinderContDiff 1 0 (fun q ↦ ‖cylGrad v q‖ ^ 2) := by
      refine ⟨?_, fun x t k ↦ by dsimp only; rw [hv_grad_cd.2 x t k]⟩
      have heq : (fun q ↦ ‖cylGrad v q‖ ^ 2) = fun q ↦ ⟪cylGrad v q, cylGrad v q⟫_ℝ := by
        funext q; rw [real_inner_self_eq_norm_sq]
      rw [heq]; exact hv_grad_cd.1.inner ℝ hv_grad_cd.1
    have hi_t1 : Integrable t1 (cylinderMeasure 1 1) :=
      (((hη0_cd.sub (one_cyl_cd.of_le bot_le)).mul hv_dt).add (hv0_cd.mul hη_dt)).integrable
    have hi_t2 : Integrable t2 (cylinderMeasure 1 1) :=
      ((hcd_neg (witEvolU_cd.of_le bot_le)).mul hη_dt).integrable
    have hi_sp : Integrable tsp (cylinderMeasure 1 1) :=
      (((hη0_cd.sub (one_cyl_cd.of_le bot_le)).mul hv_lap).sub
        (((hv0_cd.sub (witEvolU_cd.of_le bot_le)).mul
          (by simpa [one_mul] using hη_lap)))).integrable
    have hi_pot : Integrable tpot (cylinderMeasure 1 1) :=
      ((hη0_cd.sub (one_cyl_cd.of_le bot_le)).mul hη0_cd).integrable
    have hi_quad1 : Integrable tq1 (cylinderMeasure 1 1) := by
      have hn : IsCylinderContDiff 1 0 (fun q ↦ ‖cylGrad v q‖ ^ 2 / 2) :=
        ⟨hcd_norm_sq.1.div_const 2, fun x t k ↦ by
          have hper := hcd_norm_sq.2 x t k
          dsimp only at hper ⊢
          rw [hper]⟩
      exact ((hcd_neg (hη0_cd.sub (one_cyl_cd.of_le bot_le))).mul hn).integrable
    have hi_div : Integrable tdiv (cylinderMeasure 1 1) :=
      ((hcd_neg (hv0_cd.sub (witEvolU_cd.of_le bot_le))).mul hF_div).integrable
    have hsplit_L : ∀ q, (η q - 1) * (cylTimeDeriv v q + witEvolProb.a q.1 * cylLaplacian v q -
          witEvolProb.H q.1 (cylGrad v q) (η q)) +
        (v q - witEvolU q) * (cylTimeDeriv η q - cylLaplacian (fun p ↦ witEvolProb.a p.1 * η p) q -
          cylSpatialDiv (fun p ↦ η p • witEvolProb.toStationary.gradP p.1 (cylGrad v p) (η p))
            q) = ((t1 q + t2 q + tsp q) + tpot q) + (tq1 q + tdiv q) := by
      intro q
      have hg_all : (fun p ↦ η p • witEvolProb.toStationary.gradP p.1 (cylGrad v p) (η p)) =
          fun p ↦ η p • cylGrad v p := by
        funext p; rw [witEvol_gradP]
      change (η q - 1) * (cylTimeDeriv v q + 1 * cylLaplacian v q - (‖cylGrad v q‖ ^ 2 / 2 - η q)) +
        (v q - witEvolU q) * (cylTimeDeriv η q - cylLaplacian (fun p ↦ 1 * η p) q -
          cylSpatialDiv (fun p ↦ η p • witEvolProb.toStationary.gradP p.1 (cylGrad v p) (η p))
            q) = _
      rw [hg_all]; dsimp only [t1, t2, tsp, tpot, tq1, tdiv]; ring
    let toneη : Euc 1 × ℝ → ℝ := fun q ↦ 1 - η q
    let tgn : Euc 1 × ℝ → ℝ := fun q ↦ η q * ‖cylGrad v q‖ ^ 2
    have hi_oneη : Integrable toneη (cylinderMeasure 1 1) :=
      ((one_cyl_cd.of_le bot_le).sub hη0_cd).integrable
    have hi_n2 : Integrable tgn (cylinderMeasure 1 1) :=
      (hη0_cd.mul hcd_norm_sq).integrable
    have hi12 : Integrable (fun q ↦ t1 q + t2 q) (cylinderMeasure 1 1) := hi_t1.add hi_t2
    have hi123 : Integrable (fun q ↦ t1 q + t2 q + tsp q) (cylinderMeasure 1 1) := hi12.add hi_sp
    have hi1234 : Integrable (fun q ↦ t1 q + t2 q + tsp q + tpot q) (cylinderMeasure 1 1) :=
      hi123.add hi_pot
    have hi56 : Integrable (fun q ↦ tq1 q + tdiv q) (cylinderMeasure 1 1) := hi_quad1.add hi_div
    have hi_lhs1 : Integrable (fun q ↦ toneη q + tpot q) (cylinderMeasure 1 1) :=
      hi_oneη.add hi_pot
    have hi_lhs2 : Integrable (fun q ↦ tq1 q + tgn q) (cylinderMeasure 1 1) := hi_quad1.add hi_n2
    simp_rw [setIntegral_cylinderSet_eq_cylinder]
    rw [integral_congr_ae (ae_of_all _ hsplit_L), integral_add hi1234 hi56,
      integral_add hi123 hi_pot, integral_add hi12 hi_sp, integral_add hi_t1 hi_t2,
      integral_add hi_quad1 hi_div]
    simp_rw [← setIntegral_cylinderSet_eq_cylinder]
    dsimp only [t1, t2, tsp, tdiv]
    rw [hIBP_t1_0, zero_add, hIBP_t2_eq, hIBP_sp, add_zero, hdiv_eq]
    change (∫ q in cylinderSet 1 1, toneη q) + (∫ q in cylinderSet 1 1, tpot q) +
        ((∫ q in cylinderSet 1 1, tq1 q) + (∫ q in cylinderSet 1 1, tgn q)) = _
    simp_rw [setIntegral_cylinderSet_eq_cylinder]
    rw [← integral_add hi_oneη hi_pot, ← integral_add hi_quad1 hi_n2,
      ← integral_add hi_lhs1 hi_lhs2]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only [toneη, tpot, tq1, tgn]
    ring
  linarith [hRHS_pos, h_tot]

end EvolutionaryWitness

end Papers.arxiv_2604_00681
