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
public import Papers.arxiv_2604_00681.TorusEllipticFourier

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Second-Order Estimates & Uniform `W^{1,2}` Bounds (`Lemma 5.4` & `Corollary 5.6`)

This module formalizes Lemma 5.4 (`\label{Lemma:SOE}`) and Corollary 5.6 (`\label{cor1}`) for
classical solutions `(m_σ, u_σ) ∈ C^∞_per(𝕋^d; ℝ⁺) × C^∞_per(𝕋^d)` of the regularized
logarithmic quadratic MFG system `\eqref{Rmfg}` from:

* *Weak-Strong Uniqueness for Second-Order Mean-Field Games*
  (Rita Ferreira, Diogo A. Gomes, and Bashayer H. Majrashi).

## Main declarations

* `partialDeriv_comp_log`, `partialDeriv_comp_beta`, `partialDeriv_comp_sqrt`: scalar chain rules.
* `second_order_coord_identity`: coordinate-wise IBP identity `\eqref{E8}` + `\eqref{E8a}`.
* `lemma_5_4_second_order_estimates` (`\label{Lemma:SOE}`): `σ`-independent estimates on
  `∫ m |D^2 u|^2`, `∫ |Dm|^2 / m`, `∫ β'(m) |Dm|^2`, and `σ`-weighted `H^{k+1}` norms under
  `‖∇ a‖_{L^∞} < 1`.
* `corollary_5_6_uniform_W12_bounds` (`\label{cor1}`): uniform `σ`-independent bound on
  `‖√m‖_{W^{1,2}} + ‖u‖_{W^{1,2}}`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PaperLib.Analysis.PDE Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal Pointwise Real

namespace Papers.arxiv_2604_00681

/-! ### 2. Coordinate Second-Order Identity (`\eqref{E8}` + `\eqref{E8a}`) -/

section SecondOrderIdentity

private lemma partialDeriv2_eq1_zero {d k : ℕ} {P : LogQuadraticProblem d}
    {σ q : ℝ} {β : ℝ → ℝ} {m u : Euc d → ℝ}
    (hβ : IsAdmissiblePenalty σ q β)
    (hsol : IsRegularizedClassicalSol P k σ β m u) (j : Fin d) (x : Euc d) :
    -partialDeriv j (partialDeriv j u) x +
      spatialDiv (fun y ↦
        partialDeriv j (partialDeriv j P.a) y • ∇ u y +
          (2 * partialDeriv j P.a y) • ∇ (partialDeriv j u) y +
          P.a y • ∇ (partialDeriv j (partialDeriv j u)) y) x -
      (⟪partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
        2 * ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ +
        ⟪P.b x, ∇ (partialDeriv j (partialDeriv j u)) x⟫_ℝ) -
      (‖∇ (partialDeriv j u) x‖ ^ 2 +
        ⟪∇ u x, ∇ (partialDeriv j (partialDeriv j u)) x⟫_ℝ) -
      partialDeriv j (partialDeriv j P.V) x +
      σ * (partialDeriv j (partialDeriv j m) x +
        iterLaplacian (2 * k) (partialDeriv j (partialDeriv j m)) x) +
      partialDeriv j (partialDeriv j (fun y ↦ β (m y))) x +
      partialDeriv j (partialDeriv j (fun y ↦ Real.log (m y))) x = 0 := by
  let mj := partialDeriv j m
  let uj := partialDeriv j u
  let mjj := partialDeriv j mj
  let ujj := partialDeriv j uj
  let aj := partialDeriv j P.a
  let ajj := partialDeriv j aj
  let bj := partialDeriv j P.b
  let bjj := partialDeriv j bj
  rcases hsol with ⟨hm, hu, hm_pos, heq1, _⟩
  have hgu := isPer_top_gradient hu
  have haDu := isPer_top_smul_vec P.ha hgu
  have hdiv := isPer_top_spatialDiv haDu
  have hbDu := P.hb.inner hgu
  have hDu2 := isPer_top_normSq hgu
  have hdkm := isPer_top_iterLaplacian (2 * k) hm
  have hlog := isPer_top_log hm hm_pos
  have hbeta := isPer_top_beta hβ hm hm_pos
  have hhalf : IsPeriodicContDiff ∞ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) := by
    have h := hDu2.smul (2⁻¹ : ℝ)
    have hfun : (fun y ↦ (2⁻¹ : ℝ) • ‖∇ u y‖ ^ 2) = fun y ↦ ‖∇ u y‖ ^ 2 / 2 :=
      funext fun y ↦ by rw [smul_eq_mul]; ring
    exact hfun ▸ h
  have hs_m : IsPeriodicContDiff ∞ (fun y ↦ σ * (m y + iterLaplacian (2 * k) m y)) := by
    have h := (hm.add hdkm).smul σ
    have hfun : (fun y ↦ σ • (m y + iterLaplacian (2 * k) m y)) =
        fun y ↦ σ * (m y + iterLaplacian (2 * k) m y) := funext fun y ↦ by rw [smul_eq_mul]
    exact hfun ▸ h
  have hlin2 : ∀ {f g : Euc d → ℝ}, IsPeriodicContDiff ∞ f → IsPeriodicContDiff ∞ g →
      ∀ y, partialDeriv j (partialDeriv j (fun z ↦ f z + g z)) y =
        partialDeriv j (partialDeriv j f) y + partialDeriv j (partialDeriv j g) y := by
    intro f g hf hg y
    have h1 : partialDeriv j (fun z ↦ f z + g z) =
        fun z ↦ partialDeriv j f z + partialDeriv j g z := funext fun z ↦
      partialDeriv_add j (hf.1.differentiable (by simp) z) (hg.1.differentiable (by simp) z)
    rw [h1, partialDeriv_add j ((isPer_top_partialDeriv hf j).1.differentiable (by simp) y)
      ((isPer_top_partialDeriv hg j).1.differentiable (by simp) y)]
  have hsub2 : ∀ {f g : Euc d → ℝ}, IsPeriodicContDiff ∞ f → IsPeriodicContDiff ∞ g →
      ∀ y, partialDeriv j (partialDeriv j (fun z ↦ f z - g z)) y =
        partialDeriv j (partialDeriv j f) y - partialDeriv j (partialDeriv j g) y := by
    intro f g hf hg y
    have h1 : partialDeriv j (fun z ↦ f z - g z) =
        fun z ↦ partialDeriv j f z - partialDeriv j g z := funext fun z ↦
      partialDeriv_sub j (hf.1.differentiable (by simp) z) (hg.1.differentiable (by simp) z)
    rw [h1, partialDeriv_sub j ((isPer_top_partialDeriv hf j).1.differentiable (by simp) y)
      ((isPer_top_partialDeriv hg j).1.differentiable (by simp) y)]
  have hneg2 : ∀ {f : Euc d → ℝ}, IsPeriodicContDiff ∞ f →
      ∀ y, partialDeriv j (partialDeriv j (fun z ↦ -f z)) y =
        -partialDeriv j (partialDeriv j f) y := by
    intro f hf y
    have h1 : partialDeriv j (fun z ↦ -f z) = fun z ↦ -partialDeriv j f z := funext fun z ↦
      partialDeriv_neg j f z
    rw [h1, partialDeriv_neg j (partialDeriv j f) y]
  let E₁ : Euc d → ℝ := fun y ↦
    -u y + spatialDiv (fun z ↦ P.a z • ∇ u z) y - ⟪P.b y, ∇ u y⟫_ℝ - ‖∇ u y‖ ^ 2 / 2 -
      P.V y + σ * (m y + iterLaplacian (2 * k) m y) + β (m y) + Real.log (m y)
  have hE10 : E₁ = fun _ ↦ 0 := funext fun y ↦ by
    dsimp only [E₁]; linarith [heq1 y]
  have hdd0 : partialDeriv j (partialDeriv j E₁) x = 0 := by
    have h1 : partialDeriv j E₁ = fun _ ↦ 0 := funext fun y ↦ by
      rw [hE10, partialDeriv_const]
    rw [h1, partialDeriv_const]
  have h1 := hlin2
    ((((((hu.neg.add hdiv).sub hbDu).sub hhalf).sub P.hV).add hs_m).add hbeta) hlog x
  have h2 := hlin2
    (((((hu.neg.add hdiv).sub hbDu).sub hhalf).sub P.hV).add hs_m) hbeta x
  have h3 := hlin2 ((((hu.neg.add hdiv).sub hbDu).sub hhalf).sub P.hV) hs_m x
  have h4 := hsub2 (((hu.neg.add hdiv).sub hbDu).sub hhalf) P.hV x
  have h5 := hsub2 ((hu.neg.add hdiv).sub hbDu) hhalf x
  have h6 := hsub2 (hu.neg.add hdiv) hbDu x
  have h7 := hlin2 hu.neg hdiv x
  have hneg_u := hneg2 hu x
  have hdiv_pd : partialDeriv j (partialDeriv j (spatialDiv (fun z ↦ P.a z • ∇ u z))) x =
      spatialDiv (fun y ↦ ajj y • ∇ u y + (2 * aj y) • ∇ uj y + P.a y • ∇ ujj y) x := by
    rw [partialDeriv_spatialDiv haDu j, partialDeriv_spatialDiv (isPer_top_partialDeriv haDu j) j,
      partialDeriv2_smul_grad P.ha hu j]
  have hb_pd : partialDeriv j (partialDeriv j (fun y ↦ ⟪P.b y, ∇ u y⟫_ℝ)) x =
      ⟪bjj x, ∇ u x⟫_ℝ + 2 * ⟪bj x, ∇ uj x⟫_ℝ + ⟪P.b x, ∇ ujj x⟫_ℝ :=
    congrFun (partialDeriv2_inner_grad P.hb hu j) x
  have hhalf_pd : partialDeriv j (partialDeriv j (fun y ↦ ‖∇ u y‖ ^ 2 / 2)) x =
      ‖∇ uj x‖ ^ 2 + ⟪∇ u x, ∇ ujj x⟫_ℝ :=
    congrFun (partialDeriv2_half_normSq_grad hu j) x
  have hs_m_pd : partialDeriv j (partialDeriv j (fun y ↦ σ * (m y + iterLaplacian (2 * k) m y))) x =
      σ * (mjj x + iterLaplacian (2 * k) mjj x) := by
    have hd1 : partialDeriv j (fun y ↦ σ * (m y + iterLaplacian (2 * k) m y)) =
        fun y ↦ σ * (mj y + iterLaplacian (2 * k) mj y) := funext fun y ↦ by
      have hfun : (fun z ↦ σ * (m z + iterLaplacian (2 * k) m z)) =
          fun z ↦ σ • (m z + iterLaplacian (2 * k) m z) := funext fun z ↦ by rw [smul_eq_mul]
      rw [hfun, partialDeriv_const_smul j σ ((hm.add hdkm).1.differentiable (by simp) y),
        smul_eq_mul, partialDeriv_add j (hm.1.differentiable (by simp) y)
          (hdkm.1.differentiable (by simp) y), partialDeriv_iterLaplacian (2 * k) hm j]
    rw [hd1]
    have hfun2 : (fun z ↦ σ * (mj z + iterLaplacian (2 * k) mj z)) =
        fun z ↦ σ • (mj z + iterLaplacian (2 * k) mj z) := funext fun z ↦ by rw [smul_eq_mul]
    have hdkmj := isPer_top_iterLaplacian (2 * k) (isPer_top_partialDeriv hm j)
    rw [hfun2, partialDeriv_const_smul j σ
      (((isPer_top_partialDeriv hm j).add hdkmj).1.differentiable (by simp) x),
      smul_eq_mul, partialDeriv_add j ((isPer_top_partialDeriv hm j).1.differentiable (by simp) x)
        (hdkmj.1.differentiable (by simp) x), partialDeriv_iterLaplacian (2 * k)
          (isPer_top_partialDeriv hm j) j]
  change partialDeriv j (partialDeriv j (fun y ↦
      ((((((-u y + spatialDiv (fun z ↦ P.a z • ∇ u z) y) - ⟪P.b y, ∇ u y⟫_ℝ) -
        ‖∇ u y‖ ^ 2 / 2) - P.V y) + σ * (m y + iterLaplacian (2 * k) m y)) + β (m y)) +
      Real.log (m y))) x = 0 at hdd0
  rw [h1, h2, h3, h4, h5, h6, h7, hneg_u, hdiv_pd, hb_pd, hhalf_pd, hs_m_pd] at hdd0
  exact hdd0

theorem second_order_coord_identity {d k : ℕ} (_hk : 1 ≤ k) {P : LogQuadraticProblem d}
    {σ q : ℝ} {β : ℝ → ℝ} {m u : Euc d → ℝ}
    (hβ : IsAdmissiblePenalty σ q β)
    (hsol : IsRegularizedClassicalSol P k σ β m u) (j : Fin d) :
    (∫ x in unitCube d,
      (partialDeriv j (partialDeriv j P.a) x * ⟪∇ u x, ∇ m x⟫_ℝ +
        2 * partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ +
        m x * ⟪partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
        2 * m x * ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ +
        m x * ‖∇ (partialDeriv j u) x‖ ^ 2 -
        partialDeriv j P.V x * partialDeriv j m x +
        σ * (partialDeriv j u x ^ 2 + (iterLaplacian k (partialDeriv j u) x) ^ 2 +
          partialDeriv j m x ^ 2 + (iterLaplacian k (partialDeriv j m) x) ^ 2) +
        deriv β (m x) * partialDeriv j m x ^ 2 +
        partialDeriv j m x ^ 2 / m x)) = 0 := by
  have hdd := partialDeriv2_eq1_zero hβ hsol j
  rcases hsol with ⟨hm, hu, hm_pos, _, heq2⟩
  let mj := partialDeriv j m
  let uj := partialDeriv j u
  let mjj := partialDeriv j mj
  let ujj := partialDeriv j uj
  let aj := partialDeriv j P.a
  let ajj := partialDeriv j aj
  let bj := partialDeriv j P.b
  let bjj := partialDeriv j bj
  let Vj := partialDeriv j P.V
  let Vjj := partialDeriv j Vj
  have hmj := isPer_top_partialDeriv hm j
  have huj := isPer_top_partialDeriv hu j
  have hmjj := isPer_top_partialDeriv hmj j
  have hujj := isPer_top_partialDeriv huj j
  have haj := isPer_top_partialDeriv P.ha j
  have hajj := isPer_top_partialDeriv haj j
  have hbj := isPer_top_partialDeriv P.hb j
  have hbjj := isPer_top_partialDeriv hbj j
  have hVj := isPer_top_partialDeriv P.hV j
  have hVjj := isPer_top_partialDeriv hVj j
  have hgm := isPer_top_gradient hm
  have hgu := isPer_top_gradient hu
  have hguj := isPer_top_gradient huj
  have hgujj := isPer_top_gradient hujj
  have hbeta := isPer_top_beta hβ hm hm_pos
  have hlog := isPer_top_log hm hm_pos
  have hbetaj := isPer_top_partialDeriv hbeta j
  have hbetajj := isPer_top_partialDeriv hbetaj j
  have hlogj := isPer_top_partialDeriv hlog j
  have hlogjj := isPer_top_partialDeriv hlogj j
  have haDm := isPer_top_smul_vec P.ha hgm
  have hmb := isPer_top_smul_vec hm P.hb
  have hmDu := isPer_top_smul_vec hm hgu
  have hdkm := isPer_top_iterLaplacian (2 * k) hm
  have hdkmj := isPer_top_iterLaplacian (2 * k) hmj
  have hdkmj_k := isPer_top_iterLaplacian k hmj
  have hdkm_k := isPer_top_iterLaplacian k hm
  have hdku := isPer_top_iterLaplacian (2 * k) hu
  have hdku_k := isPer_top_iterLaplacian k hu
  have hdku_kj := isPer_top_iterLaplacian k huj
  let gA : Euc d → Euc d := fun y ↦ ajj y • ∇ u y + (2 * aj y) • ∇ uj y + P.a y • ∇ ujj y
  have hgA : IsPeriodicContDiff ∞ gA := by
    have ha2 : IsPeriodicContDiff ∞ (fun y ↦ 2 * aj y) := isPer_top_mul_scalar 2 haj
    exact ((isPer_top_smul_vec hajj hgu).add (isPer_top_smul_vec ha2 hguj)).add
      (isPer_top_smul_vec P.ha hgujj)
  let Z : Euc d → ℝ := fun x ↦
    -(m x * (-ujj x + spatialDiv gA x -
        (⟪bjj x, ∇ u x⟫_ℝ + 2 * ⟪bj x, ∇ uj x⟫_ℝ + ⟪P.b x, ∇ ujj x⟫_ℝ) -
        (‖∇ uj x‖ ^ 2 + ⟪∇ u x, ∇ ujj x⟫_ℝ) - Vjj x +
        σ * (mjj x + iterLaplacian (2 * k) mjj x) +
        partialDeriv j (partialDeriv j (fun y ↦ β (m y))) x +
        partialDeriv j (partialDeriv j (fun y ↦ Real.log (m y))) x) +
      ujj x * (m x - spatialDiv (fun y ↦ P.a y • ∇ m y) x -
        spatialDiv (fun y ↦ m y • P.b y) x -
        spatialDiv (fun y ↦ m y • ∇ u y) x + σ * (u x + iterLaplacian (2 * k) u x) - 1))
  have hZ0 : ∀ x, Z x = 0 := fun x ↦ by
    have h1 := hdd x
    have h2 : m x - spatialDiv (fun y ↦ P.a y • ∇ m y) x -
        spatialDiv (fun y ↦ m y • P.b y) x - spatialDiv (fun y ↦ m y • ∇ u y) x +
        σ * (u x + iterLaplacian (2 * k) u x) - 1 = 0 := by linarith [heq2 x]
    dsimp only [Z, mj, uj, mjj, ujj, aj, ajj, bj, bjj, Vjj, gA]
    rw [h1, h2]
    ring
  let T1 : Euc d → ℝ := fun x ↦ m x * spatialDiv gA x + ⟪∇ m x, gA x⟫_ℝ
  let T2 : Euc d → ℝ := fun x ↦
    -(ujj x * spatialDiv (fun y ↦ P.a y • ∇ m y) x + ⟪∇ ujj x, P.a x • ∇ m x⟫_ℝ)
  let T3 : Euc d → ℝ := fun x ↦
    -(ujj x * spatialDiv (fun y ↦ m y • P.b y) x + ⟪∇ ujj x, m x • P.b x⟫_ℝ)
  let T4 : Euc d → ℝ := fun x ↦
    -(ujj x * spatialDiv (fun y ↦ m y • ∇ u y) x + ⟪∇ ujj x, m x • ∇ u x⟫_ℝ)
  let T5 : Euc d → ℝ := fun x ↦
    -(m x * Vjj x + mj x * Vj x) + σ * (m x * mjj x + mj x ^ 2) +
      σ * (ujj x * u x + uj x ^ 2) - ujj x
  let T6 : Euc d → ℝ := fun x ↦
    σ * (m x * iterLaplacian (2 * k) mjj x + (iterLaplacian k mj x) ^ 2 +
      ujj x * iterLaplacian (2 * k) u x + (iterLaplacian k uj x) ^ 2)
  let T7 : Euc d → ℝ := fun x ↦
    (m x * partialDeriv j (partialDeriv j (fun y ↦ β (m y))) x +
      partialDeriv j (fun y ↦ β (m y)) x * mj x) +
    (m x * partialDeriv j (partialDeriv j (fun y ↦ Real.log (m y))) x +
      partialDeriv j (fun y ↦ Real.log (m y)) x * mj x)
  have hT1_cd : IsPeriodicContDiff 0 T1 :=
    isPer_coe 0 ((hm.mul (isPer_top_spatialDiv hgA)).add (hgm.inner hgA))
  have hT2_cd : IsPeriodicContDiff 0 T2 :=
    isPer_coe 0 ((hujj.mul (isPer_top_spatialDiv haDm)).add (hgujj.inner haDm)).neg
  have hT3_cd : IsPeriodicContDiff 0 T3 :=
    isPer_coe 0 ((hujj.mul (isPer_top_spatialDiv hmb)).add (hgujj.inner hmb)).neg
  have hT4_cd : IsPeriodicContDiff 0 T4 :=
    isPer_coe 0 ((hujj.mul (isPer_top_spatialDiv hmDu)).add (hgujj.inner hmDu)).neg
  have hT5_cd : IsPeriodicContDiff 0 T5 := isPer_coe 0 <| by
    have h := ((((hm.mul hVjj).add (hmj.mul hVj)).neg.add
      (((hm.mul hmjj).add (hmj.mul hmj)).smul σ)).add
      (((hujj.mul hu).add (huj.mul huj)).smul σ)).sub hujj
    have hfun : (fun x ↦ -(m x * Vjj x + mj x * Vj x) + σ • (m x * mjj x + mj x * mj x) +
        σ • (ujj x * u x + uj x * uj x) - ujj x) = T5 := funext fun x ↦ by
      dsimp only [T5]; simp only [smul_eq_mul, sq]
    exact hfun ▸ h
  have hT6_cd : IsPeriodicContDiff 0 T6 := isPer_coe 0 <| by
    have h := ((((hm.mul (isPer_top_iterLaplacian (2 * k) hmjj)).add
      (hdkmj_k.mul hdkmj_k)).add (hujj.mul hdku)).add (hdku_kj.mul hdku_kj)).smul σ
    have hfun : (fun x ↦ σ • (m x * iterLaplacian (2 * k) mjj x +
        iterLaplacian k mj x * iterLaplacian k mj x + ujj x * iterLaplacian (2 * k) u x +
        iterLaplacian k uj x * iterLaplacian k uj x)) = T6 := funext fun x ↦ by
      dsimp only [T6]; simp only [smul_eq_mul, sq]
    exact hfun ▸ h
  have hT7_cd : IsPeriodicContDiff 0 T7 :=
    isPer_coe 0 (((hm.mul hbetajj).add (hbetaj.mul hmj)).add ((hm.mul hlogjj).add (hlogj.mul hmj)))
  have hT10 : (∫ x in unitCube d, T1 x) = 0 := by
    have h1 := integral_mul_spatialDiv_eq_neg (isPer_coe 1 hm) (isPer_coe 1 hgA)
    rw [show T1 = fun x ↦ m x * spatialDiv gA x + ⟪∇ m x, gA x⟫_ℝ from rfl,
      integral_add_unitCube (isPer_coe 0 (hm.mul (isPer_top_spatialDiv hgA))).integrable
        (isPer_coe 0 (hgm.inner hgA)).integrable, h1, neg_add_cancel]
  have hT20 : (∫ x in unitCube d, T2 x) = 0 := by
    have h1 := integral_mul_spatialDiv_eq_neg (isPer_coe 1 hujj) (isPer_coe 1 haDm)
    rw [show T2 = fun x ↦ -(ujj x * spatialDiv (fun y ↦ P.a y • ∇ m y) x +
        ⟪∇ ujj x, P.a x • ∇ m x⟫_ℝ) from rfl,
      integral_neg_unitCube,
      integral_add_unitCube (isPer_coe 0 (hujj.mul (isPer_top_spatialDiv haDm))).integrable
        (isPer_coe 0 (hgujj.inner haDm)).integrable, h1, neg_add_cancel, neg_zero]
  have hT30 : (∫ x in unitCube d, T3 x) = 0 := by
    have h1 := integral_mul_spatialDiv_eq_neg (isPer_coe 1 hujj) (isPer_coe 1 hmb)
    rw [show T3 = fun x ↦ -(ujj x * spatialDiv (fun y ↦ m y • P.b y) x +
        ⟪∇ ujj x, m x • P.b x⟫_ℝ) from rfl,
      integral_neg_unitCube,
      integral_add_unitCube (isPer_coe 0 (hujj.mul (isPer_top_spatialDiv hmb))).integrable
        (isPer_coe 0 (hgujj.inner hmb)).integrable, h1, neg_add_cancel, neg_zero]
  have hT40 : (∫ x in unitCube d, T4 x) = 0 := by
    have h1 := integral_mul_spatialDiv_eq_neg (isPer_coe 1 hujj) (isPer_coe 1 hmDu)
    rw [show T4 = fun x ↦ -(ujj x * spatialDiv (fun y ↦ m y • ∇ u y) x +
        ⟪∇ ujj x, m x • ∇ u x⟫_ℝ) from rfl,
      integral_neg_unitCube,
      integral_add_unitCube (isPer_coe 0 (hujj.mul (isPer_top_spatialDiv hmDu))).integrable
        (isPer_coe 0 (hgujj.inner hmDu)).integrable, h1, neg_add_cancel, neg_zero]
  have hT50 : (∫ x in unitCube d, T5 x) = 0 := by
    have hV_ibp := integral_mul_partialDeriv2_eq_neg (isPer_coe 1 hm) (isPer_coe 2 P.hV) j
    have hm_ibp := integral_mul_partialDeriv2_eq_neg (isPer_coe 1 hm) (isPer_coe 2 hm) j
    have hu_ibp := integral_mul_partialDeriv2_eq_neg (isPer_coe 1 hu) (isPer_coe 2 hu) j
    have hujj0 := integral_partialDeriv_unitCube_eq_zero (isPer_coe 1 huj) j
    have hi_V : Integrable (fun x ↦ -(m x * Vjj x + mj x * Vj x)) (torusMeasure d) :=
      (isPer_coe 0 ((hm.mul hVjj).add (hmj.mul hVj)).neg).integrable
    have hmj_sq : IsPeriodicContDiff ∞ (fun x ↦ mj x ^ 2) :=
      (funext fun x ↦ (sq (mj x)).symm) ▸ hmj.mul hmj
    have huj_sq : IsPeriodicContDiff ∞ (fun x ↦ uj x ^ 2) :=
      (funext fun x ↦ (sq (uj x)).symm) ▸ huj.mul huj
    have hi_m : Integrable (fun x ↦ σ * (m x * mjj x + mj x ^ 2)) (torusMeasure d) :=
      (isPer_coe 0 ((hm.mul hmjj).add hmj_sq)).integrable.const_mul σ
    have hi_u : Integrable (fun x ↦ σ * (ujj x * u x + uj x ^ 2)) (torusMeasure d) :=
      (isPer_coe 0 ((hujj.mul hu).add huj_sq)).integrable.const_mul σ
    have hi_V_a : Integrable (fun x ↦ -(m x * Vjj x + mj x * Vj x) +
        σ * (m x * mjj x + mj x ^ 2)) (torusMeasure d) :=
      (isPer_coe 0 (((hm.mul hVjj).add (hmj.mul hVj)).neg.add
        (isPer_top_mul_scalar σ ((hm.mul hmjj).add hmj_sq)))).integrable
    have hi_Vu : Integrable (fun x ↦ -(m x * Vjj x + mj x * Vj x) +
        σ * (m x * mjj x + mj x ^ 2) + σ * (ujj x * u x + uj x ^ 2)) (torusMeasure d) :=
      (isPer_coe 0 (((((hm.mul hVjj).add (hmj.mul hVj)).neg.add
        (isPer_top_mul_scalar σ ((hm.mul hmjj).add hmj_sq))).add
        (isPer_top_mul_scalar σ ((hujj.mul hu).add huj_sq))))).integrable
    have hV0 : (∫ x in unitCube d, -(m x * Vjj x + mj x * Vj x)) = 0 := by
      rw [integral_neg_unitCube,
        integral_add_unitCube (isPer_coe 0 (hm.mul hVjj)).integrable
          (isPer_coe 0 (hmj.mul hVj)).integrable,
        hV_ibp, setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _,
        neg_add_cancel, neg_zero]
    have hm0 : (∫ x in unitCube d, σ * (m x * mjj x + mj x ^ 2)) = 0 := by
      rw [integral_const_mul_unitCube σ,
        integral_add_unitCube (isPer_coe 0 (hm.mul hmjj)).integrable
          (isPer_coe 0 hmj_sq).integrable,
        hm_ibp, setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ (sq (mj _)).symm,
        neg_add_cancel, mul_zero]
    have hu0 : (∫ x in unitCube d, σ * (ujj x * u x + uj x ^ 2)) = 0 := by
      rw [integral_const_mul_unitCube σ,
        integral_add_unitCube (isPer_coe 0 (hujj.mul hu)).integrable
          (isPer_coe 0 huj_sq).integrable,
        setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _, hu_ibp,
        setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ (sq (uj _)).symm,
        neg_add_cancel, mul_zero]
    rw [show T5 = fun x ↦ (-(m x * Vjj x + mj x * Vj x) + σ * (m x * mjj x + mj x ^ 2) +
        σ * (ujj x * u x + uj x ^ 2)) - ujj x from rfl,
      integral_sub_unitCube hi_Vu (isPer_coe 0 hujj).integrable,
      integral_add_unitCube hi_V_a hi_u, integral_add_unitCube hi_V hi_m, hV0, hm0, hu0, hujj0,
      add_zero, add_zero, sub_zero]
  have hT60 : (∫ x in unitCube d, T6 x) = 0 := by
    have hm_dk := integral_iterLaplacian_two_mul k hm hmjj
    have hm_ibp := integral_mul_partialDeriv2_eq_neg
      (isPer_coe 1 hdkm_k) (isPer_coe 2 hdkm_k) j
    have hm_lap_eq : (∫ x in unitCube d, m x * iterLaplacian (2 * k) mjj x) =
        -(∫ x in unitCube d, (iterLaplacian k mj x) ^ 2) := by
      have hcomm : (∫ x in unitCube d, m x * iterLaplacian (2 * k) mjj x) =
          (∫ x in unitCube d, iterLaplacian (2 * k) mjj x * m x) :=
        setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _
      rw [hcomm, integral_iterLaplacian_two_mul k hmjj hm,
        setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _,
        show iterLaplacian k mjj = fun x ↦ partialDeriv j (partialDeriv j (iterLaplacian k m)) x
          from funext fun x ↦ by
            rw [show mjj = partialDeriv j (partialDeriv j m) from rfl,
              ← partialDeriv_iterLaplacian k hmj j, ← partialDeriv_iterLaplacian k hm j],
        hm_ibp]
      congr 1
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      rw [← partialDeriv_iterLaplacian k hm j, sq]
    have hu_ibp := integral_mul_partialDeriv2_eq_neg
      (isPer_coe 1 hdku_k) (isPer_coe 2 hdku_k) j
    have hu_lap_eq : (∫ x in unitCube d, ujj x * iterLaplacian (2 * k) u x) =
        -(∫ x in unitCube d, (iterLaplacian k uj x) ^ 2) := by
      have hcomm : (∫ x in unitCube d, ujj x * iterLaplacian (2 * k) u x) =
          (∫ x in unitCube d, iterLaplacian (2 * k) u x * ujj x) :=
        setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _
      rw [hcomm, integral_iterLaplacian_two_mul k hu hujj,
        show iterLaplacian k ujj = fun x ↦ partialDeriv j (partialDeriv j (iterLaplacian k u)) x
          from funext fun x ↦ by
            rw [show ujj = partialDeriv j (partialDeriv j u) from rfl,
              ← partialDeriv_iterLaplacian k huj j, ← partialDeriv_iterLaplacian k hu j],
        hu_ibp]
      congr 1
      refine setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_
      rw [← partialDeriv_iterLaplacian k hu j, sq]
    have hdkmj_sq : IsPeriodicContDiff ∞ (fun x ↦ (iterLaplacian k mj x) ^ 2) :=
      (funext fun x ↦ (sq (iterLaplacian k mj x)).symm) ▸ hdkmj_k.mul hdkmj_k
    have hdku_sq : IsPeriodicContDiff ∞ (fun x ↦ (iterLaplacian k uj x) ^ 2) :=
      (funext fun x ↦ (sq (iterLaplacian k uj x)).symm) ▸ hdku_kj.mul hdku_kj
    have hi_m1 := (isPer_coe 0 (hm.mul (isPer_top_iterLaplacian (2 * k) hmjj))).integrable
    have hi_m2 := (isPer_coe 0 hdkmj_sq).integrable
    have hi_m12 :=
      (isPer_coe 0 ((hm.mul (isPer_top_iterLaplacian (2 * k) hmjj)).add hdkmj_sq)).integrable
    have hi_u1 := (isPer_coe 0 (hujj.mul hdku)).integrable
    have hi_u2 := (isPer_coe 0 hdku_sq).integrable
    have hi_u12 := (isPer_coe 0 ((hujj.mul hdku).add hdku_sq)).integrable
    rw [show T6 = fun x ↦ σ * ((m x * iterLaplacian (2 * k) mjj x +
          (iterLaplacian k mj x) ^ 2) +
          (ujj x * iterLaplacian (2 * k) u x + (iterLaplacian k uj x) ^ 2)) from funext fun x ↦ by
        dsimp only [T6]; ring,
      integral_const_mul_unitCube σ, integral_add_unitCube hi_m12 hi_u12,
      integral_add_unitCube hi_m1 hi_m2, integral_add_unitCube hi_u1 hi_u2,
      hm_lap_eq, hu_lap_eq, neg_add_cancel, neg_add_cancel, add_zero, mul_zero]
  have hT70 : (∫ x in unitCube d, T7 x) = 0 := by
    have hb_ibp := integral_mul_partialDeriv2_eq_neg (isPer_coe 1 hm) (isPer_coe 2 hbeta) j
    have hl_ibp := integral_mul_partialDeriv2_eq_neg (isPer_coe 1 hm) (isPer_coe 2 hlog) j
    have hb0 : (∫ x in unitCube d,
        (m x * partialDeriv j (partialDeriv j (fun y ↦ β (m y))) x +
          partialDeriv j (fun y ↦ β (m y)) x * mj x)) = 0 := by
      rw [integral_add_unitCube (isPer_coe 0 (hm.mul hbetajj)).integrable
          (isPer_coe 0 (hbetaj.mul hmj)).integrable, hb_ibp,
        setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _,
        neg_add_cancel]
    have hl0 : (∫ x in unitCube d,
        (m x * partialDeriv j (partialDeriv j (fun y ↦ Real.log (m y))) x +
          partialDeriv j (fun y ↦ Real.log (m y)) x * mj x)) = 0 := by
      rw [integral_add_unitCube (isPer_coe 0 (hm.mul hlogjj)).integrable
          (isPer_coe 0 (hlogj.mul hmj)).integrable, hl_ibp,
        setIntegral_congr_fun (measurableSet_unitCube d) fun _ _ ↦ mul_comm _ _,
        neg_add_cancel]
    rw [show T7 = fun x ↦
        (m x * partialDeriv j (partialDeriv j (fun y ↦ β (m y))) x +
          partialDeriv j (fun y ↦ β (m y)) x * mj x) +
        (m x * partialDeriv j (partialDeriv j (fun y ↦ Real.log (m y))) x +
          partialDeriv j (fun y ↦ Real.log (m y)) x * mj x) from rfl,
      integral_add_unitCube (isPer_coe 0 ((hm.mul hbetajj).add (hbetaj.mul hmj))).integrable
        (isPer_coe 0 ((hm.mul hlogjj).add (hlogj.mul hmj))).integrable,
      hb0, hl0, add_zero]
  let L_j : Euc d → ℝ := fun x ↦
    partialDeriv j (partialDeriv j P.a) x * ⟪∇ u x, ∇ m x⟫_ℝ +
      2 * partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ +
      m x * ⟪partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
      2 * m x * ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ +
      m x * ‖∇ (partialDeriv j u) x‖ ^ 2 -
      partialDeriv j P.V x * partialDeriv j m x +
      σ * (partialDeriv j u x ^ 2 + (iterLaplacian k (partialDeriv j u) x) ^ 2 +
        partialDeriv j m x ^ 2 + (iterLaplacian k (partialDeriv j m) x) ^ 2) +
      deriv β (m x) * partialDeriv j m x ^ 2 +
      partialDeriv j m x ^ 2 / m x
  have hsplit : ∀ x, L_j x = T1 x + T2 x + T3 x + T4 x + T5 x + T6 x + T7 x + Z x := fun x ↦ by
    have hb_chain : deriv β (m x) * mj x = partialDeriv j (fun y ↦ β (m y)) x :=
      (partialDeriv_comp_beta hβ (hm_pos x) (hm.1.differentiable (by simp) x) j).symm
    have hl_chain : mj x / m x = partialDeriv j (fun y ↦ Real.log (m y)) x :=
      (partialDeriv_comp_log (hm_pos x) (hm.1.differentiable (by simp) x) j).symm
    have hL_eq : L_j x =
        ajj x * ⟪∇ u x, ∇ m x⟫_ℝ + 2 * aj x * ⟪∇ uj x, ∇ m x⟫_ℝ +
          m x * ⟪bjj x, ∇ u x⟫_ℝ + 2 * m x * ⟪bj x, ∇ uj x⟫_ℝ +
          m x * ‖∇ uj x‖ ^ 2 - Vj x * mj x +
          σ * (uj x ^ 2 + (iterLaplacian k uj x) ^ 2 + mj x ^ 2 +
            (iterLaplacian k mj x) ^ 2) +
          partialDeriv j (partialDeriv j (fun y ↦ β (m y))) x * 0 +
          partialDeriv j (fun y ↦ β (m y)) x * mj x +
          partialDeriv j (fun y ↦ Real.log (m y)) x * mj x := by
      dsimp only [L_j]
      rw [show deriv β (m x) * partialDeriv j m x ^ 2 =
          (deriv β (m x) * partialDeriv j m x) * partialDeriv j m x by ring, hb_chain,
        show partialDeriv j m x ^ 2 / m x = (partialDeriv j m x / m x) * partialDeriv j m x by ring,
        hl_chain]
      ring
    have hgA_in : ⟪∇ m x, gA x⟫_ℝ =
        ajj x * ⟪∇ m x, ∇ u x⟫_ℝ + (2 * aj x) * ⟪∇ m x, ∇ uj x⟫_ℝ +
          P.a x * ⟪∇ m x, ∇ ujj x⟫_ℝ := by
      dsimp only [gA]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right]
    have ha_in : ⟪∇ ujj x, P.a x • ∇ m x⟫_ℝ = P.a x * ⟪∇ m x, ∇ ujj x⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm]
    have hb_in : ⟪∇ ujj x, m x • P.b x⟫_ℝ = m x * ⟪P.b x, ∇ ujj x⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm]
    have hu_in : ⟪∇ ujj x, m x • ∇ u x⟫_ℝ = m x * ⟪∇ u x, ∇ ujj x⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm]
    have h_um : ⟪∇ m x, ∇ u x⟫_ℝ = ⟪∇ u x, ∇ m x⟫_ℝ := real_inner_comm _ _
    have h_ujm : ⟪∇ m x, ∇ uj x⟫_ℝ = ⟪∇ uj x, ∇ m x⟫_ℝ := real_inner_comm _ _
    rw [hL_eq]
    dsimp only [T1, T2, T3, T4, T5, T6, T7, Z]
    rw [hgA_in, ha_in, hb_in, hu_in, h_um, h_ujm]
    ring
  have hsum : ∀ x, L_j x = T1 x + T2 x + T3 x + T4 x + T5 x + T6 x + T7 x := fun x ↦ by
    rw [hsplit x, hZ0 x, add_zero]
  have h01 := integral_add_eq_zero hT1_cd hT2_cd hT10 hT20
  have h02 := integral_add_eq_zero (hT1_cd.add hT2_cd) hT3_cd h01 hT30
  have h03 := integral_add_eq_zero ((hT1_cd.add hT2_cd).add hT3_cd) hT4_cd h02 hT40
  have h04 := integral_add_eq_zero
    (((hT1_cd.add hT2_cd).add hT3_cd).add hT4_cd) hT5_cd h03 hT50
  have h05 := integral_add_eq_zero
    ((((hT1_cd.add hT2_cd).add hT3_cd).add hT4_cd).add hT5_cd) hT6_cd h04 hT60
  have h06 := integral_add_eq_zero
    (((((hT1_cd.add hT2_cd).add hT3_cd).add hT4_cd).add hT5_cd).add hT6_cd) hT7_cd h05 hT70
  rw [setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ hsum x]
  exact h06

end SecondOrderIdentity

/-! ### 3. Second-Order A Priori Estimates (`Lemma 5.4` / `\label{Lemma:SOE}`) -/

section SecondOrderEstimates

private lemma bounded_norm_grad_lt_one {d : ℕ} {a : Euc d → ℝ}
    (ha : IsPeriodicContDiff ∞ a) (hDa : ∀ x : Euc d, ‖∇ a x‖ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ L < 1 ∧ ∀ x : Euc d, ‖∇ a x‖ ≤ L := by
  have hga := isPer_top_gradient ha
  have hne : (closure (unitCube d)).Nonempty := ⟨0, by rw [closure_unitCube]; intro i; norm_num⟩
  have hcont : Continuous fun x : Euc d ↦ ‖∇ a x‖ := hga.1.continuous.norm
  obtain ⟨x₀, _, hmax⟩ :=
    (isCompact_closure_unitCube (d := d)).exists_isMaxOn hne hcont.continuousOn
  refine ⟨‖∇ a x₀‖, norm_nonneg _, hDa x₀, fun x ↦ ?_⟩
  let k : Fin d → ℤ := fun i ↦ -⌊x i + 1 / 2⌋
  have hk : x + intVec k ∈ closure (unitCube d) := by
    rw [closure_unitCube]
    intro i
    have hfl := Int.floor_le (x i + 1 / 2)
    have hlt := Int.lt_floor_add_one (x i + 1 / 2)
    simp only [PiLp.add_apply, intVec_apply, k, Int.cast_neg, Set.mem_Icc]
    constructor <;> linarith
  calc ‖∇ a x‖ = ‖∇ a (x + intVec k)‖ := by rw [hga.2 x k]
    _ ≤ ‖∇ a x₀‖ := hmax hk

private lemma second_order_scalar_finish
    {τ A B C₀ S Rhs : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC₀ : 0 ≤ C₀) (hS : 0 ≤ S)
    (hineq : (3 * τ / 4) * A + (τ / 2) * B + C₀ + S ≤ Rhs) :
    A + (1 / 2) * B + C₀ + S ≤ (4 / (3 * τ) + 1 / τ + 1) * Rhs := by
  have h3 : 0 ≤ (3 * τ / 4) * A := mul_nonneg (by positivity) hA
  have h4 : 0 ≤ (τ / 2) * B := mul_nonneg (by positivity) hB
  have hA' : A ≤ (4 / (3 * τ)) * Rhs := by
    have h1 : (3 * τ / 4) * A ≤ Rhs := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / (3 * τ) by positivity)
    calc A = (4 / (3 * τ)) * ((3 * τ / 4) * A) := by field_simp
      _ ≤ (4 / (3 * τ)) * Rhs := hmul
  have hB' : (1 / 2) * B ≤ (1 / τ) * Rhs := by
    have h1 : (τ / 2) * B ≤ Rhs := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / τ by positivity)
    calc (1 / 2) * B = (1 / τ) * ((τ / 2) * B) := by field_simp
      _ ≤ (1 / τ) * Rhs := hmul
  have hCS' : C₀ + S ≤ 1 * Rhs := by linarith
  linarith

/-- **Lemma 5.4 (`\label{Lemma:SOE}`)**: under `‖∇ a‖_{L^∞} < 1`, classical solutions
`(m_σ, u_σ)` of `\eqref{Rmfg}` (`σ ∈ (0, 1)`, `k ≥ 1`) satisfy uniform `σ`-independent
second-order a priori bounds. -/
private theorem integrable_finset_sum_torus {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Euc d → ℝ) (hf : ∀ i ∈ s, Integrable (f i) (torusMeasure d)) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) (torusMeasure d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_const_unitCube 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_unitCube {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Euc d → ℝ) (hf : ∀ i ∈ s, Integrable (f i) (torusMeasure d)) :
    (∫ x in unitCube d, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in unitCube d, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) (torusMeasure d) := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) (torusMeasure d) :=
      integrable_finset_sum_torus s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add_unitCube ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem lemma_5_4_second_order_estimates {d : ℕ} (P : LogQuadraticProblem d)
    (hDa : ∀ x : Euc d, ‖∇ P.a x‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ {q σ : ℝ}, σ ∈ Ioo (0 : ℝ) 1 →
      ∀ {β : ℝ → ℝ}, IsAdmissiblePenalty σ q β →
      ∀ {m u : Euc d → ℝ}, IsRegularizedClassicalSol P k σ β m u →
        (∫ x in unitCube d, m x * hessNormSq u x) +
          (1 / 2) * (∫ x in unitCube d, ‖∇ m x‖ ^ 2 / m x) +
          (∫ x in unitCube d, deriv β (m x) * ‖∇ m x‖ ^ 2) +
          σ * (∫ x in unitCube d,
            (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
              ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2))) ≤ C := by
  obtain ⟨L, hL0, hL1, hLa⟩ := bounded_norm_grad_lt_one P.ha hDa
  let τ : ℝ := 1 - L
  have hτ : 0 < τ := by linarith
  let δ : ℝ := τ / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨C₀, hC₀0, hFOE⟩ := lemma_5_3_first_order_estimates P
  obtain ⟨CE, hCE0, hEnt⟩ := entropy_inequality (d := d) (show (0 : ℝ) < 1 by norm_num)
  let Cm : ℝ := CE + C₀
  have hCm : 0 < Cm := by positivity
  obtain ⟨MV', hMV'0, hMV'⟩ := (isPer_coe 0 (isPer_top_gradient P.hV)).bounded
  obtain ⟨Ma₂, hMa₂0, hMa₂⟩ := (isPer_coe 0 (isPer_top_laplacian P.ha)).bounded
  obtain ⟨Mb₁, hMb₁0, hMb₁⟩ :=
    (isPer_coe 0 (isPer_top_finset_sum Finset.univ fun j _ ↦
      isPer_top_normSq (isPer_top_partialDeriv P.hb j))).bounded
  obtain ⟨Mb₂, hMb₂0, hMb₂⟩ :=
    (isPer_coe 0 (isPer_top_finset_sum Finset.univ fun j _ ↦
      isPer_top_partialDeriv (isPer_top_partialDeriv P.hb j) j)).bounded
  let Rhs : ℝ :=
    (MV' ^ 2 / (2 * δ) + 2 * Mb₁ / δ + Mb₂ ^ 2 / 2) * Cm +
    (Ma₂ ^ 2 / (2 * δ) + 1 / 2) * (2 * C₀)
  have hRhs : 0 ≤ Rhs := by positivity
  let C : ℝ := (4 / (3 * τ) + 1 / τ + 1) * Rhs + 1
  refine ⟨C, by positivity, fun k hk q σ hσ β hβ m u hsol ↦ ?_⟩
  obtain ⟨h1st1, hml_abs, _⟩ := hFOE k hk hσ hβ hsol
  have ⟨hm, hu, hm_pos, _, _⟩ := hsol
  have hm_int : Integrable m (torusMeasure d) := (isPer_coe 0 hm).integrable
  have hm_bd : (∫ x in unitCube d, m x) ≤ Cm := by
    have hmax := hEnt (isPer_coe 0 hm) hm_pos
    have h1 := le_trans (le_max_left _ _) hmax
    have h2 := (abs_le.mp hml_abs).2
    dsimp only [Cm]
    linarith
  have hmDu_bd : (∫ x in unitCube d, m x * ‖∇ u x‖ ^ 2) ≤ 2 * C₀ := by
    have hgu_sq := isPer_top_normSq (isPer_top_gradient hu)
    have hDu_mix : (∫ x in unitCube d, m x * ‖∇ u x‖ ^ 2) ≤
        (∫ x in unitCube d, ‖∇ u x‖ ^ 2 * (m x + 1)) :=
      setIntegral_mono_unitCube (isPer_coe 0 (hm.mul hgu_sq)).integrable
        (isPer_coe 0 (hgu_sq.mul (hm.add ⟨contDiff_const, IsUnitPeriodic.const 1⟩))).integrable
        fun x _ ↦ by
          have := mul_nonneg (hm_pos x).le (sq_nonneg ‖∇ u x‖)
          nlinarith [sq_nonneg ‖∇ u x‖]
    have hnn1 : 0 ≤ (∫ x in unitCube d, (-β (m x))) :=
      setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ neg_nonneg.mpr (hβ.2.1 _ (hm_pos x))
    have hnn2 : 0 ≤ (∫ x in unitCube d, β (m x) * (m x - σ)) :=
      setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ by
        by_cases hcmp : σ ≤ m x
        · simp [hβ.2.2.2.2 _ hcmp]
        · exact mul_nonneg_of_nonpos_of_nonpos
            (hβ.2.1 _ (hm_pos x)) (by linarith [lt_of_not_ge hcmp])
    have hnn3 : 0 ≤ σ * (∫ x in unitCube d,
        ((iterLaplacian k u x) ^ 2 + u x ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2)) :=
      mul_nonneg hσ.1.le (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ by positivity)
    linarith
  -- Sum coordinate second-order identity over j : Fin d
  let F_j : Fin d → Euc d → ℝ := fun j x ↦
    partialDeriv j (partialDeriv j P.a) x * ⟪∇ u x, ∇ m x⟫_ℝ +
      2 * partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ +
      m x * ⟪partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
      2 * m x * ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ +
      m x * ‖∇ (partialDeriv j u) x‖ ^ 2 -
      partialDeriv j P.V x * partialDeriv j m x +
      σ * (partialDeriv j u x ^ 2 + (iterLaplacian k (partialDeriv j u) x) ^ 2 +
        partialDeriv j m x ^ 2 + (iterLaplacian k (partialDeriv j m) x) ^ 2) +
      deriv β (m x) * partialDeriv j m x ^ 2 +
      partialDeriv j m x ^ 2 / m x
  have hF_cd : ∀ j : Fin d, IsPeriodicContDiff ∞ (F_j j) := fun j ↦ by
    have hajj := isPer_top_partialDeriv (isPer_top_partialDeriv P.ha j) j
    have haj := isPer_top_partialDeriv P.ha j
    have hbjj := isPer_top_partialDeriv (isPer_top_partialDeriv P.hb j) j
    have hbj := isPer_top_partialDeriv P.hb j
    have hgu := isPer_top_gradient hu
    have hgm := isPer_top_gradient hm
    have huj := isPer_top_partialDeriv hu j
    have hmj := isPer_top_partialDeriv hm j
    have hguj := isPer_top_gradient huj
    have hVj := isPer_top_partialDeriv P.hV j
    have hbetaj := isPer_top_partialDeriv (isPer_top_beta hβ hm hm_pos) j
    have hlogj := isPer_top_partialDeriv (isPer_top_log hm hm_pos) j
    have ht1 := hajj.mul (hgu.inner hgm)
    have ht2 := (isPer_top_mul_scalar 2 haj).mul (hguj.inner hgm)
    have ht3 := hm.mul (hbjj.inner hgu)
    have ht4 := (isPer_top_mul_scalar 2 hm).mul (hbj.inner hguj)
    have ht5 := hm.mul (isPer_top_normSq hguj)
    have ht6 := hVj.mul hmj
    have hs1 := (isPer_top_sq huj).add (isPer_top_sq (isPer_top_iterLaplacian k huj))
    have hs2 := (isPer_top_sq hmj).add (isPer_top_sq (isPer_top_iterLaplacian k hmj))
    have ht7 := isPer_top_mul_scalar σ (hs1.add hs2)
    have ht8 := hbetaj.mul hmj
    have ht9 := hlogj.mul hmj
    have hsum_cd :=
      (((((((ht1.add ht2).add ht3).add ht4).add ht5).sub ht6).add ht7).add ht8).add ht9
    have heq_f : (fun x ↦ partialDeriv j (partialDeriv j P.a) x * ⟪∇ u x, ∇ m x⟫_ℝ +
        2 * partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ +
        m x * ⟪partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
        2 * m x * ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ +
        m x * ‖∇ (partialDeriv j u) x‖ ^ 2 -
        partialDeriv j P.V x * partialDeriv j m x +
        σ * ((partialDeriv j u x ^ 2 + (iterLaplacian k (partialDeriv j u) x) ^ 2) +
          (partialDeriv j m x ^ 2 + (iterLaplacian k (partialDeriv j m) x) ^ 2)) +
        partialDeriv j (fun y ↦ β (m y)) x * partialDeriv j m x +
        partialDeriv j (fun y ↦ Real.log (m y)) x * partialDeriv j m x) = F_j j :=
      funext fun x ↦ by
        have hb_c := partialDeriv_comp_beta hβ (hm_pos x) (hm.1.differentiable (by simp) x) j
        have hl_c := partialDeriv_comp_log (hm_pos x) (hm.1.differentiable (by simp) x) j
        dsimp only [F_j]
        rw [hb_c, hl_c]
        ring
    exact heq_f ▸ hsum_cd
  have hsum_eq : (fun x ↦ ∑ j : Fin d, F_j j x) = fun x ↦
      Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ +
        2 * (∑ j : Fin d, partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ) +
        m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
        2 * m x * (∑ j : Fin d, ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ) +
        m x * hessNormSq u x -
        ⟪∇ P.V x, ∇ m x⟫_ℝ +
        σ * (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
          ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2)) +
        deriv β (m x) * ‖∇ m x‖ ^ 2 +
        ‖∇ m x‖ ^ 2 / m x := funext fun x ↦ by
    dsimp only [F_j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, ← norm_sq_grad_eq_sum, sum_norm_sq_grad_partialDeriv_eq_hessNormSq]
    have hlap_a : Δ P.a x = ∑ j : Fin d, partialDeriv j (partialDeriv j P.a) x :=
      laplacian_eq_sum_partialDeriv
        ((P.ha.1.fderiv_right (m := 1) (by simp)).differentiable (by simp) x)
    have ha_sum : Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ =
        ∑ j : Fin d, partialDeriv j (partialDeriv j P.a) x * ⟪∇ u x, ∇ m x⟫_ℝ := by
      rw [hlap_a, Finset.sum_mul]
    have hin_Vm :
        ⟪∇ P.V x, ∇ m x⟫_ℝ = ∑ j : Fin d, partialDeriv j P.V x * partialDeriv j m x := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv,
        RCLike.inner_apply, conj_trivial]
      ring
    have hb_sum : m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ =
        ∑ j : Fin d, m x * ⟪partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ := by
      rw [sum_inner, Finset.mul_sum]
    have ha_2 : (∑ j : Fin d, 2 * partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ) =
        2 * ∑ j : Fin d, partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    have hb_lhs :
        (m x * ∑ j : Fin d, ⟪partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ) =
        ∑ j : Fin d, m x * ⟪partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ :=
      Finset.mul_sum _ _ _
    rw [ha_sum, hin_Vm, hb_sum, ha_2, hb_lhs]
  have hsum_id : (∫ x in unitCube d,
      (Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ +
        2 * (∑ j : Fin d, partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ) +
        m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
        2 * m x * (∑ j : Fin d, ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ) +
        m x * hessNormSq u x -
        ⟪∇ P.V x, ∇ m x⟫_ℝ +
        σ * (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
          ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2)) +
        deriv β (m x) * ‖∇ m x‖ ^ 2 +
        ‖∇ m x‖ ^ 2 / m x)) = 0 := by
    have htot : (∫ x in unitCube d, ∑ j : Fin d, F_j j x) = 0 := by
      rw [integral_finset_sum_unitCube Finset.univ F_j
        fun j _ ↦ (isPer_coe 0 (hF_cd j)).integrable]
      refine Finset.sum_eq_zero fun j _ ↦ second_order_coord_identity hk hβ hsol j
    exact hsum_eq ▸ htot
  -- Pointwise Young absorption
  have hpt : ∀ x : Euc d,
      (3 * τ / 4) * (m x * hessNormSq u x) + (τ / 2) * (‖∇ m x‖ ^ 2 / m x) +
        deriv β (m x) * ‖∇ m x‖ ^ 2 +
        σ * (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
          ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2)) ≤
      (MV' ^ 2 / (2 * δ) + 2 * Mb₁ / δ + Mb₂ ^ 2 / 2) * m x +
        (Ma₂ ^ 2 / (2 * δ) + 1 / 2) * (m x * ‖∇ u x‖ ^ 2) +
      (Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ +
        2 * (∑ j : Fin d, partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ) +
        m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
        2 * m x * (∑ j : Fin d, ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ) +
        m x * hessNormSq u x -
        ⟪∇ P.V x, ∇ m x⟫_ℝ +
        σ * (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
          ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2)) +
        deriv β (m x) * ‖∇ m x‖ ^ 2 +
        ‖∇ m x‖ ^ 2 / m x) := fun x ↦ by
    have hm_pos_x : 0 < m x := hm_pos x
    have hsm := Real.sqrt_pos.mpr hm_pos_x
    let X : ℝ := Real.sqrt (m x * hessNormSq u x)
    let Y : ℝ := ‖∇ m x‖ / Real.sqrt (m x)
    let Zgrad : ℝ := Real.sqrt (m x) * ‖∇ u x‖
    have hX2 : X ^ 2 = m x * hessNormSq u x :=
      Real.sq_sqrt (mul_nonneg hm_pos_x.le (hessNormSq_nonneg u x))
    have hY2 : Y ^ 2 = ‖∇ m x‖ ^ 2 / m x := by
      dsimp only [Y]; rw [div_pow, Real.sq_sqrt hm_pos_x.le]
    have hZ2 : Zgrad ^ 2 = m x * ‖∇ u x‖ ^ 2 := by
      dsimp only [Zgrad]; rw [mul_pow, Real.sq_sqrt hm_pos_x.le]
    have h_m_mul : Real.sqrt (m x) * Real.sqrt (m x) = m x := Real.mul_self_sqrt hm_pos_x.le
    -- 1. ⟪∇ P.V x, ∇ m x⟫ ≤ (MV'^2 / (2δ)) m + (δ/2) |Dm|^2 / m
    have hyV : ⟪∇ P.V x, ∇ m x⟫_ℝ ≤ (MV' ^ 2 / (2 * δ)) * m x + (δ / 2) * Y ^ 2 := by
      have hcs : ⟪∇ P.V x, ∇ m x⟫_ℝ ≤ MV' * ‖∇ m x‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hMV' x) (norm_nonneg _))
      have heq : MV' * ‖∇ m x‖ = (MV' / Real.sqrt δ * Real.sqrt (m x)) * (Real.sqrt δ * Y) := by
        dsimp only [Y]; field_simp [hδ.ne', hsm.ne']
      have hsq : 0 ≤ (MV' / Real.sqrt δ * Real.sqrt (m x) - Real.sqrt δ * Y) ^ 2 := sq_nonneg _
      have h1 : (MV' / Real.sqrt δ * Real.sqrt (m x)) ^ 2 = (MV' ^ 2 / δ) * m x := by
        rw [mul_pow, div_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hm_pos_x.le]
      have h2 : (Real.sqrt δ * Y) ^ 2 = δ * Y ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ.le]
      have h2x : 2 * ⟪∇ P.V x, ∇ m x⟫_ℝ ≤ (MV' ^ 2 / δ) * m x + δ * Y ^ 2 := by
        nlinarith only [hcs, heq, hsq, h1, h2]
      have hdiv : (MV' ^ 2 / δ) * m x + δ * Y ^ 2 =
          2 * ((MV' ^ 2 / (2 * δ)) * m x + (δ / 2) * Y ^ 2) := by
        field_simp [hδ.ne']
      linarith only [h2x, hdiv]
    -- 2. - Δ a ⟪∇ u, ∇ m⟫ ≤ (Ma₂^2 / (2δ)) m |Du|^2 + (δ/2) |Dm|^2 / m
    have hya : -(Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ) ≤
        (Ma₂ ^ 2 / (2 * δ)) * Zgrad ^ 2 + (δ / 2) * Y ^ 2 := by
      have habs : |Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ| ≤ Ma₂ * (‖∇ u x‖ * ‖∇ m x‖) := by
        rw [abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMa₂ x)
          (abs_real_inner_le_norm _ _) (abs_nonneg _) hMa₂0
      have h1 : -(Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ) ≤ Ma₂ * (‖∇ u x‖ * ‖∇ m x‖) :=
        (neg_le_abs _).trans habs
      have heq : Ma₂ * (‖∇ u x‖ * ‖∇ m x‖) =
          (Ma₂ / Real.sqrt δ * Zgrad) * (Real.sqrt δ * Y) := by
        dsimp only [Zgrad, Y]; field_simp [hδ.ne', hsm.ne']
      have hsq : 0 ≤ (Ma₂ / Real.sqrt δ * Zgrad - Real.sqrt δ * Y) ^ 2 := sq_nonneg _
      have ha1 : (Ma₂ / Real.sqrt δ * Zgrad) ^ 2 = (Ma₂ ^ 2 / δ) * Zgrad ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hδ.le]
      have ha2 : (Real.sqrt δ * Y) ^ 2 = δ * Y ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ.le]
      have h2x : 2 * -(Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ) ≤ (Ma₂ ^ 2 / δ) * Zgrad ^ 2 + δ * Y ^ 2 := by
        nlinarith only [h1, heq, hsq, ha1, ha2]
      have hdiv : (Ma₂ ^ 2 / δ) * Zgrad ^ 2 + δ * Y ^ 2 =
          2 * ((Ma₂ ^ 2 / (2 * δ)) * Zgrad ^ 2 + (δ / 2) * Y ^ 2) := by
        field_simp [hδ.ne']
      linarith only [h2x, hdiv]
    -- 3. - m ⟪Δ b, ∇ u⟫ ≤ (Mb₂^2 / 2) m + (1/2) m |Du|^2
    have hyb2 : -(m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ) ≤
        (Mb₂ ^ 2 / 2) * m x + (1 / 2) * Zgrad ^ 2 := by
      have hnb := hMb₂ x
      have hcs : |⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ| ≤
          Mb₂ * ‖∇ u x‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnb (norm_nonneg _))
      have h1 : -(m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ) ≤
          (Real.sqrt (m x) * Mb₂) * Zgrad := by
        have hle := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hcs) hm_pos_x.le
        dsimp only [Zgrad]
        calc -(m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ)
            = m x * (-⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ) := by ring
          _ ≤ m x * (Mb₂ * ‖∇ u x‖) := hle
          _ = (Real.sqrt (m x) * Real.sqrt (m x)) * (Mb₂ * ‖∇ u x‖) := by rw [h_m_mul]
          _ = (Real.sqrt (m x) * Mb₂) * (Real.sqrt (m x) * ‖∇ u x‖) := by ring
      have hsq : 0 ≤ (Real.sqrt (m x) * Mb₂ - Zgrad) ^ 2 := sq_nonneg _
      have hs1 : (Real.sqrt (m x) * Mb₂) ^ 2 = Mb₂ ^ 2 * m x := by
        rw [mul_pow, Real.sq_sqrt hm_pos_x.le]; ring
      have h2x : 2 * -(m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ) ≤
          Mb₂ ^ 2 * m x + Zgrad ^ 2 := by
        nlinarith only [h1, hsq, hs1]
      have hdiv : Mb₂ ^ 2 * m x + Zgrad ^ 2 =
          2 * ((Mb₂ ^ 2 / 2) * m x + (1 / 2) * Zgrad ^ 2) := by ring
      linarith only [h2x, hdiv]
    -- 4. - 2 m ∑ j ⟪∂_j b, ∇ (∂_j u)⟫ ≤ (2 Mb₁ / δ) m + (δ/2) m |D^2 u|^2
    have hyb1 : -(2 * m x * ∑ j : Fin d, ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ) ≤
        (2 * Mb₁ / δ) * m x + (δ / 2) * X ^ 2 := by
      have hcs1 : |∑ j : Fin d, ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ| ≤
          ∑ j : Fin d, ‖partialDeriv j P.b x‖ * ‖∇ (partialDeriv j u) x‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ abs_real_inner_le_norm _ _)
      have hcs2 := cauchy_schwarz_finset_abs Finset.univ
        (fun j ↦ ‖partialDeriv j P.b x‖) (fun j ↦ ‖∇ (partialDeriv j u) x‖)
      have hnn : 0 ≤ ∑ j : Fin d, ‖partialDeriv j P.b x‖ * ‖∇ (partialDeriv j u) x‖ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [abs_of_nonneg hnn] at hcs2
      have hbd1 : (∑ j : Fin d, ‖partialDeriv j P.b x‖ ^ 2) ≤ Mb₁ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMb₁ x)
      have hbd1_sq : Real.sqrt (∑ j : Fin d, ‖partialDeriv j P.b x‖ ^ 2) ≤ Real.sqrt Mb₁ :=
        Real.sqrt_le_sqrt hbd1
      have hhes : Real.sqrt (∑ j : Fin d, ‖∇ (partialDeriv j u) x‖ ^ 2) =
          Real.sqrt (hessNormSq u x) := by
        rw [sum_norm_sq_grad_partialDeriv_eq_hessNormSq]
      have h2 : -(2 * m x * ∑ j : Fin d, ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ) ≤
          2 * m x * (Real.sqrt Mb₁ * Real.sqrt (hessNormSq u x)) := by
        have hsum_le := hcs1.trans hcs2
        rw [hhes] at hsum_le
        have hsum_le' := hsum_le.trans (mul_le_mul_of_nonneg_right hbd1_sq (Real.sqrt_nonneg _))
        have h1' := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hsum_le')
          (show 0 ≤ 2 * m x by positivity)
        linarith only [h1']
      have hprod : 2 * m x * (Real.sqrt Mb₁ * Real.sqrt (hessNormSq u x)) =
          (2 * Real.sqrt Mb₁ / Real.sqrt δ * Real.sqrt (m x)) * (Real.sqrt δ * X) := by
        dsimp only [X]
        rw [Real.sqrt_mul hm_pos_x.le]
        field_simp [hδ.ne', hsm.ne']
        rw [Real.sq_sqrt hm_pos_x.le]
        ring
      have hsq : 0 ≤ (2 * Real.sqrt Mb₁ / Real.sqrt δ * Real.sqrt (m x) - Real.sqrt δ * X) ^ 2 :=
        sq_nonneg _
      have hb1 : (2 * Real.sqrt Mb₁ / Real.sqrt δ * Real.sqrt (m x)) ^ 2 =
          (4 * Mb₁ / δ) * m x := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hMb₁0, Real.sq_sqrt hδ.le,
          Real.sq_sqrt hm_pos_x.le]; ring
      have hb2 : (Real.sqrt δ * X) ^ 2 = δ * X ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ.le]
      have h2x : 2 * -(2 * m x * ∑ j : Fin d, ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ) ≤
          (4 * Mb₁ / δ) * m x + δ * X ^ 2 := by
        nlinarith only [h2, hprod, hsq, hb1, hb2]
      have hdiv : (4 * Mb₁ / δ) * m x + δ * X ^ 2 =
          2 * ((2 * Mb₁ / δ) * m x + (δ / 2) * X ^ 2) := by
        field_simp [hδ.ne']; ring
      linarith only [h2x, hdiv]
    -- 5. - 2 ∑ j ∂_j a ⟪∇(∂_j u), ∇ m⟫ ≤ L m |D^2 u|^2 + L |Dm|^2 / m
    have hyDa : -(2 * ∑ j : Fin d, partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ) ≤
        L * X ^ 2 + L * Y ^ 2 := by
      have hcs1 : |∑ j : Fin d, partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ| ≤
          ‖∇ m x‖ * ∑ j : Fin d, |partialDeriv j P.a x| * ‖∇ (partialDeriv j u) x‖ := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        calc |partialDeriv j P.a x| * |⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ|
            ≤ |partialDeriv j P.a x| * (‖∇ (partialDeriv j u) x‖ * ‖∇ m x‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ = ‖∇ m x‖ * (|partialDeriv j P.a x| * ‖∇ (partialDeriv j u) x‖) := by ring
      have hcs2 := cauchy_schwarz_finset_abs Finset.univ
        (fun j ↦ |partialDeriv j P.a x|) (fun j ↦ ‖∇ (partialDeriv j u) x‖)
      have hnn : 0 ≤ ∑ j : Fin d, |partialDeriv j P.a x| * ‖∇ (partialDeriv j u) x‖ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
      rw [abs_of_nonneg hnn] at hcs2
      have hDa_sq : Real.sqrt (∑ j : Fin d, |partialDeriv j P.a x| ^ 2) = ‖∇ P.a x‖ := by
        have h1 : (∑ j : Fin d, |partialDeriv j P.a x| ^ 2) = ‖∇ P.a x‖ ^ 2 := by
          rw [norm_sq_grad_eq_sum]
          exact Finset.sum_congr rfl fun j _ ↦ sq_abs _
        rw [h1, Real.sqrt_sq (norm_nonneg _)]
      have hhes : Real.sqrt (∑ j : Fin d, ‖∇ (partialDeriv j u) x‖ ^ 2) =
          Real.sqrt (hessNormSq u x) := by
        rw [sum_norm_sq_grad_partialDeriv_eq_hessNormSq]
      rw [hDa_sq, hhes] at hcs2
      have hbd : |∑ j : Fin d, partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ| ≤
          L * (X * Y) := by
        have h1 := hcs1.trans (mul_le_mul_of_nonneg_left hcs2 (norm_nonneg _))
        have h2 := h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hLa x) (Real.sqrt_nonneg _)) (norm_nonneg _))
        have hXY : ‖∇ m x‖ * (L * Real.sqrt (hessNormSq u x)) = L * (X * Y) := by
          dsimp only [X, Y]
          rw [Real.sqrt_mul hm_pos_x.le]
          field_simp [hsm.ne']
        linarith
      have hneg := (neg_le_abs _).trans hbd
      have hsq : 0 ≤ L * (X - Y) ^ 2 := mul_nonneg hL0 (sq_nonneg _)
      have hid : 2 * (L * (X * Y)) + L * (X - Y) ^ 2 = L * X ^ 2 + L * Y ^ 2 := by ring
      linarith only [hneg, hsq, hid]
    have hcoeff_X : (3 * τ / 4) * X ^ 2 = (1 - L - δ / 2) * X ^ 2 := by
      dsimp only [δ, τ]; ring
    have hcoeff_Y : (τ / 2) * Y ^ 2 = (1 - L - δ / 2 - δ / 2) * Y ^ 2 := by
      dsimp only [δ, τ]; ring
    rw [← hX2, ← hY2, ← hZ2] at *
    linarith only [hyV, hya, hyb2, hyb1, hyDa, hcoeff_X, hcoeff_Y]
  -- Integrate hpt over unitCube d
  have hgu := isPer_top_gradient hu
  have hgm := isPer_top_gradient hm
  have hhess : IsPeriodicContDiff ∞ (hessNormSq u) := by
    have hsum : hessNormSq u =
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (partialDeriv j u) x) ^ 2 :=
      funext fun x ↦ hessNormSq_def u x
    exact hsum ▸ isPer_top_finset_sum Finset.univ fun i _ ↦
      isPer_top_finset_sum Finset.univ fun j _ ↦
        isPer_top_sq (isPer_top_partialDeriv (isPer_top_partialDeriv hu j) i)
  have hinv_m : IsPeriodicContDiff ∞ (fun x ↦ ‖∇ m x‖ ^ 2 / m x) := by
    have hsum : (fun x ↦ ‖∇ m x‖ ^ 2 / m x) =
        fun x ↦ ∑ j : Fin d, partialDeriv j (fun y ↦ Real.log (m y)) x * partialDeriv j m x :=
      funext fun x ↦ by
        rw [norm_sq_grad_eq_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [partialDeriv_comp_log (hm_pos x) (hm.1.differentiable (by simp) x) j]
        ring
    have hlog := isPer_top_log hm hm_pos
    exact hsum ▸ isPer_top_finset_sum Finset.univ fun j _ ↦
      (isPer_top_partialDeriv hlog j).mul (isPer_top_partialDeriv hm j)
  have hbm : IsPeriodicContDiff ∞ (fun x ↦ deriv β (m x) * ‖∇ m x‖ ^ 2) := by
    have hsum : (fun x ↦ deriv β (m x) * ‖∇ m x‖ ^ 2) =
        fun x ↦ ∑ j : Fin d, partialDeriv j (fun y ↦ β (m y)) x * partialDeriv j m x :=
      funext fun x ↦ by
        rw [norm_sq_grad_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [partialDeriv_comp_beta hβ (hm_pos x) (hm.1.differentiable (by simp) x) j]
        ring
    have hbeta := isPer_top_beta hβ hm hm_pos
    exact hsum ▸ isPer_top_finset_sum Finset.univ fun j _ ↦
      (isPer_top_partialDeriv hbeta j).mul (isPer_top_partialDeriv hm j)
  have hdku_sum : IsPeriodicContDiff ∞
      (fun x ↦ ∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) :=
    isPer_top_finset_sum Finset.univ fun j _ ↦
      isPer_top_sq (isPer_top_iterLaplacian k (isPer_top_partialDeriv hu j))
  have hdkm_sum : IsPeriodicContDiff ∞
      (fun x ↦ ∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2) :=
    isPer_top_finset_sum Finset.univ fun j _ ↦
      isPer_top_sq (isPer_top_iterLaplacian k (isPer_top_partialDeriv hm j))
  have hsig_cd : IsPeriodicContDiff ∞ (fun x ↦
      ‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
        ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2)) :=
    (((isPer_top_normSq hgu).add hdku_sum).add (isPer_top_normSq hgm)).add hdkm_sum
  have hh_m_cd : IsPeriodicContDiff ∞ (fun x ↦ m x * hessNormSq u x) := hm.mul hhess
  have hh_int : Integrable (fun x ↦ m x * hessNormSq u x) (torusMeasure d) :=
    (isPer_coe 0 hh_m_cd).integrable
  have hinv_int : Integrable (fun x ↦ ‖∇ m x‖ ^ 2 / m x) (torusMeasure d) :=
    (isPer_coe 0 hinv_m).integrable
  have hb_int : Integrable (fun x ↦ deriv β (m x) * ‖∇ m x‖ ^ 2) (torusMeasure d) :=
    (isPer_coe 0 hbm).integrable
  have hsig_int : Integrable (fun x ↦
      ‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
        ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2))
      (torusMeasure d) := (isPer_coe 0 hsig_cd).integrable
  have hmDu_cd : IsPeriodicContDiff ∞ (fun x ↦ m x * ‖∇ u x‖ ^ 2) :=
    hm.mul (isPer_top_normSq hgu)
  have hpos_cd : IsPeriodicContDiff ∞ (fun x ↦
      (3 * τ / 4) * (m x * hessNormSq u x) + (τ / 2) * (‖∇ m x‖ ^ 2 / m x) +
        deriv β (m x) * ‖∇ m x‖ ^ 2 +
        σ * (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
          ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2))) :=
    (((isPer_top_mul_scalar (3 * τ / 4) hh_m_cd).add
      (isPer_top_mul_scalar (τ / 2) hinv_m)).add hbm).add (isPer_top_mul_scalar σ hsig_cd)
  have hbound_cd : IsPeriodicContDiff ∞ (fun x ↦
      (MV' ^ 2 / (2 * δ) + 2 * Mb₁ / δ + Mb₂ ^ 2 / 2) * m x +
        (Ma₂ ^ 2 / (2 * δ) + 1 / 2) * (m x * ‖∇ u x‖ ^ 2)) :=
    (isPer_top_mul_scalar (MV' ^ 2 / (2 * δ) + 2 * Mb₁ / δ + Mb₂ ^ 2 / 2) hm).add
      (isPer_top_mul_scalar (Ma₂ ^ 2 / (2 * δ) + 1 / 2) hmDu_cd)
  have hid_cd : IsPeriodicContDiff ∞ (fun x ↦
      Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ +
        2 * (∑ j : Fin d, partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ) +
        m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
        2 * m x * (∑ j : Fin d, ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ) +
        m x * hessNormSq u x -
        ⟪∇ P.V x, ∇ m x⟫_ℝ +
        σ * (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
          ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2)) +
        deriv β (m x) * ‖∇ m x‖ ^ 2 +
        ‖∇ m x‖ ^ 2 / m x) :=
    hsum_eq ▸ isPer_top_finset_sum Finset.univ fun j _ ↦ hF_cd j
  have hrhs_cd := hbound_cd.add hid_cd
  have hmono := setIntegral_mono_unitCube (isPer_coe 0 hpos_cd).integrable
    (isPer_coe 0 hrhs_cd).integrable fun x _ ↦ hpt x
  have hsplit_lhs : (∫ x in unitCube d,
      ((3 * τ / 4) * (m x * hessNormSq u x) + (τ / 2) * (‖∇ m x‖ ^ 2 / m x) +
        deriv β (m x) * ‖∇ m x‖ ^ 2 +
        σ * (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
          ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2)))) =
      (3 * τ / 4) * (∫ x in unitCube d, m x * hessNormSq u x) +
        (τ / 2) * (∫ x in unitCube d, ‖∇ m x‖ ^ 2 / m x) +
        (∫ x in unitCube d, deriv β (m x) * ‖∇ m x‖ ^ 2) +
        σ * (∫ x in unitCube d,
          (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
            ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2))) := by
    have hi1 : Integrable (fun x ↦
        (3 * τ / 4) * (m x * hessNormSq u x) + (τ / 2) * (‖∇ m x‖ ^ 2 / m x))
        (torusMeasure d) :=
      (isPer_coe 0 ((isPer_top_mul_scalar (3 * τ / 4) hh_m_cd).add
        (isPer_top_mul_scalar (τ / 2) hinv_m))).integrable
    have hi2 : Integrable (fun x ↦
        (3 * τ / 4) * (m x * hessNormSq u x) + (τ / 2) * (‖∇ m x‖ ^ 2 / m x) +
          deriv β (m x) * ‖∇ m x‖ ^ 2) (torusMeasure d) :=
      (isPer_coe 0 (((isPer_top_mul_scalar (3 * τ / 4) hh_m_cd).add
        (isPer_top_mul_scalar (τ / 2) hinv_m)).add hbm)).integrable
    rw [integral_add_unitCube hi2 (hsig_int.const_mul σ),
      integral_add_unitCube hi1 hb_int,
      integral_add_unitCube (hh_int.const_mul (3 * τ / 4)) (hinv_int.const_mul (τ / 2)),
      integral_const_mul_unitCube, integral_const_mul_unitCube, integral_const_mul_unitCube]
  have hsplit_rhs : (∫ x in unitCube d,
      (((MV' ^ 2 / (2 * δ) + 2 * Mb₁ / δ + Mb₂ ^ 2 / 2) * m x +
          (Ma₂ ^ 2 / (2 * δ) + 1 / 2) * (m x * ‖∇ u x‖ ^ 2)) +
        (Δ P.a x * ⟪∇ u x, ∇ m x⟫_ℝ +
          2 * (∑ j : Fin d, partialDeriv j P.a x * ⟪∇ (partialDeriv j u) x, ∇ m x⟫_ℝ) +
          m x * ⟪∑ j : Fin d, partialDeriv j (partialDeriv j P.b) x, ∇ u x⟫_ℝ +
          2 * m x * (∑ j : Fin d, ⟪partialDeriv j P.b x, ∇ (partialDeriv j u) x⟫_ℝ) +
          m x * hessNormSq u x -
          ⟪∇ P.V x, ∇ m x⟫_ℝ +
          σ * (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
            ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2)) +
          deriv β (m x) * ‖∇ m x‖ ^ 2 +
          ‖∇ m x‖ ^ 2 / m x))) =
      (MV' ^ 2 / (2 * δ) + 2 * Mb₁ / δ + Mb₂ ^ 2 / 2) * (∫ x in unitCube d, m x) +
        (Ma₂ ^ 2 / (2 * δ) + 1 / 2) * (∫ x in unitCube d, m x * ‖∇ u x‖ ^ 2) := by
    rw [integral_add_unitCube (isPer_coe 0 hbound_cd).integrable (isPer_coe 0 hid_cd).integrable,
      hsum_id, add_zero,
      integral_add_unitCube (hm_int.const_mul _) ((isPer_coe 0 hmDu_cd).integrable.const_mul _),
      integral_const_mul_unitCube, integral_const_mul_unitCube]
  have hle_rhs : (3 * τ / 4) * (∫ x in unitCube d, m x * hessNormSq u x) +
      (τ / 2) * (∫ x in unitCube d, ‖∇ m x‖ ^ 2 / m x) +
      (∫ x in unitCube d, deriv β (m x) * ‖∇ m x‖ ^ 2) +
      σ * (∫ x in unitCube d,
        (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
          ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2))) ≤ Rhs := by
    have h1 : (MV' ^ 2 / (2 * δ) + 2 * Mb₁ / δ + Mb₂ ^ 2 / 2) * (∫ x in unitCube d, m x) ≤
        (MV' ^ 2 / (2 * δ) + 2 * Mb₁ / δ + Mb₂ ^ 2 / 2) * Cm :=
      mul_le_mul_of_nonneg_left hm_bd (by positivity)
    have h2 : (Ma₂ ^ 2 / (2 * δ) + 1 / 2) * (∫ x in unitCube d, m x * ‖∇ u x‖ ^ 2) ≤
        (Ma₂ ^ 2 / (2 * δ) + 1 / 2) * (2 * C₀) :=
      mul_le_mul_of_nonneg_left hmDu_bd (by positivity)
    dsimp only [Rhs]
    linarith [hmono, hsplit_lhs, hsplit_rhs]
  have hA : 0 ≤ (∫ x in unitCube d, m x * hessNormSq u x) :=
    setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦
      mul_nonneg (hm_pos x).le (hessNormSq_nonneg u x)
  have hB : 0 ≤ (∫ x in unitCube d, ‖∇ m x‖ ^ 2 / m x) :=
    setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦
      div_nonneg (sq_nonneg _) (hm_pos x).le
  have hC₀' : 0 ≤ (∫ x in unitCube d, deriv β (m x) * ‖∇ m x‖ ^ 2) :=
    setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦
      mul_nonneg (hβ.2.2.1 _ (hm_pos x)) (sq_nonneg _)
  have hS : 0 ≤ σ * (∫ x in unitCube d,
      (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
        ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2))) :=
    mul_nonneg hσ.1.le (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦
      add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hfin := second_order_scalar_finish hτ hA hB hC₀' hS hle_rhs
  dsimp only [C]
  linarith

end SecondOrderEstimates

/-! ### 4. Uniform `W^{1,2}` Bounds (`Corollary 5.6` / `\label{cor1}`) -/

section CorollaryW12

/-- **Corollary 5.6 (`\label{cor1}`)**: under `‖∇ a‖_{L^∞} < 1`, classical solutions
`(m_σ, u_σ)` of `\eqref{Rmfg}` (`σ ∈ (0, 1)`, `k ≥ 1`) satisfy uniform `σ`-independent
`W^{1,2}(𝕋^d)` bounds `‖√m_σ‖_{W^{1,2}} + ‖u_σ‖_{W^{1,2}} ≤ C`. -/
theorem corollary_5_6_uniform_W12_bounds {d : ℕ} (P : LogQuadraticProblem d)
    (hDa : ∀ x : Euc d, ‖∇ P.a x‖ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ {q σ : ℝ}, σ ∈ Ioo (0 : ℝ) 1 →
      ∀ {β : ℝ → ℝ}, IsAdmissiblePenalty σ q β →
      ∀ {m u : Euc d → ℝ}, IsRegularizedClassicalSol P k σ β m u →
        MemPeriodicW1p 2 (fun x ↦ Real.sqrt (m x)) ∧
          MemPeriodicW1p 2 u ∧
          periodicW1pNorm d 2 (fun x ↦ Real.sqrt (m x)) + periodicW1pNorm d 2 u ≤ C := by
  obtain ⟨C₁, hC₁0, hFOE⟩ := lemma_5_3_first_order_estimates P
  obtain ⟨C₂, hC₂0, hSOE⟩ := lemma_5_4_second_order_estimates P hDa
  obtain ⟨CE, hCE0, hEnt⟩ := entropy_inequality (d := d) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨MV, hMV0, hMV⟩ := (isPer_coe 0 P.hV).bounded
  obtain ⟨Mb, hMb0, hMb⟩ := (isPer_coe 0 P.hb).bounded
  let Cm : ℝ := CE + C₁
  let Cu_mean : ℝ := Mb * (1 / 2 + C₁) + C₁ + MV + Cm + C₁ + (CE + C₁)
  let C : ℝ :=
    Real.sqrt Cm + Real.sqrt (C₂ / 2) +
    ((2 * Real.pi)⁻¹ + 1) * Real.sqrt (2 * C₁) + Cu_mean + 1
  refine ⟨C, by positivity, fun k hk q σ hσ β hβ m u hsol ↦ ?_⟩
  obtain ⟨h1st1, hml_abs, hlog_lb⟩ := hFOE k hk hσ hβ hsol
  have hsoe := hSOE k hk hσ hβ hsol
  rcases hsol with ⟨hm, hu, hm_pos, heq1, _⟩
  have hsqrt_cd := isPer_top_sqrt hm hm_pos
  have hsqrt_w12 : MemPeriodicW1p 2 (fun x ↦ Real.sqrt (m x)) :=
    (isPer_coe 1 hsqrt_cd).memPeriodicW1p 2
  have hu_w12 : MemPeriodicW1p 2 u := (isPer_coe 1 hu).memPeriodicW1p 2
  -- Bound ‖√m‖_{L^2}
  have hm_bd : (∫ x in unitCube d, m x) ≤ Cm := by
    have hmax := hEnt (isPer_coe 0 hm) hm_pos
    have h1 := le_trans (le_max_left _ _) hmax
    have h2 := (abs_le.mp hml_abs).2
    dsimp only [Cm]
    linarith
  have hsqrt_L2 : (eLpNorm (fun x ↦ Real.sqrt (m x)) 2 (torusMeasure d)).toReal ≤ Real.sqrt Cm := by
    refine eLpNorm_two_toReal_le_sqrt hsqrt_w12.memLp (by positivity) ?_
    have heq : (∫ x in unitCube d, ‖Real.sqrt (m x)‖ ^ 2) = ∫ x in unitCube d, m x :=
      setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ by
        rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hm_pos x).le]
    rw [heq]
    exact hm_bd
  -- Bound ‖∇(√m)‖_{L^2}
  have hsqrt_grad_L2 :
      (eLpNorm (periodicWeakGrad (fun x ↦ Real.sqrt (m x))) 2 (torusMeasure d)).toReal ≤
        Real.sqrt (C₂ / 2) := by
    have hae := (isPer_coe 1 hsqrt_cd).periodicWeakGrad_ae_eq
    rw [eLpNorm_congr_ae hae]
    have hg_mem : MemLp (∇ (fun x ↦ Real.sqrt (m x))) 2 (torusMeasure d) :=
      (isPer_coe 0 (isPer_top_gradient hsqrt_cd)).memLp 2
    refine eLpNorm_two_toReal_le_sqrt hg_mem (by positivity) ?_
    have h12 : (1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ m x‖ ^ 2 / m x) ≤ C₂ := by
      have hnn1 : 0 ≤ (∫ x in unitCube d, m x * hessNormSq u x) :=
        setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦
          mul_nonneg (hm_pos x).le (hessNormSq_nonneg u x)
      have hnn2 : 0 ≤ (∫ x in unitCube d, deriv β (m x) * ‖∇ m x‖ ^ 2) :=
        setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦
          mul_nonneg (hβ.2.2.1 _ (hm_pos x)) (sq_nonneg _)
      have hnn3 : 0 ≤ σ * (∫ x in unitCube d,
          (‖∇ u x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j u) x) ^ 2) +
            ‖∇ m x‖ ^ 2 + (∑ j : Fin d, (iterLaplacian k (partialDeriv j m) x) ^ 2))) :=
        mul_nonneg hσ.1.le (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦
          add_nonneg (add_nonneg (add_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg _))
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      linarith
    have heq : (∫ x in unitCube d, ‖∇ (fun x ↦ Real.sqrt (m x)) x‖ ^ 2) =
        (1 / 4 : ℝ) * (∫ x in unitCube d, ‖∇ m x‖ ^ 2 / m x) := by
      have hfn : (fun x ↦ ‖∇ (fun y ↦ Real.sqrt (m y)) x‖ ^ 2) =
          fun x ↦ (1 / 4 : ℝ) * (‖∇ m x‖ ^ 2 / m x) := funext fun x ↦ by
        rw [norm_sq_grad_sqrt_eq hm hm_pos x]; ring
      rw [hfn, integral_const_mul_unitCube]
    rw [heq]
    linarith
  -- Bound ‖∇ u‖_{L^2}
  have hDu_bd : (∫ x in unitCube d, ‖∇ u x‖ ^ 2) ≤ 2 * C₁ := by
    have hgu := isPer_top_gradient hu
    have hmono := setIntegral_mono_unitCube (isPer_coe 0 (isPer_top_normSq hgu)).integrable
      (isPer_coe 0 ((isPer_top_normSq hgu).mul
        (hm.add ⟨contDiff_const, IsUnitPeriodic.const 1⟩))).integrable
      fun x _ ↦ by
        have := mul_nonneg (hm_pos x).le (sq_nonneg ‖∇ u x‖)
        nlinarith [sq_nonneg ‖∇ u x‖]
    have hnn1 : 0 ≤ (∫ x in unitCube d, (-β (m x))) :=
      setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ neg_nonneg.mpr (hβ.2.1 _ (hm_pos x))
    have hnn2 : 0 ≤ (∫ x in unitCube d, β (m x) * (m x - σ)) :=
      setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ by
        by_cases hcmp : σ ≤ m x
        · simp [hβ.2.2.2.2 _ hcmp]
        · exact mul_nonneg_of_nonpos_of_nonpos
            (hβ.2.1 _ (hm_pos x)) (by linarith [lt_of_not_ge hcmp])
    have hnn3 : 0 ≤ σ * (∫ x in unitCube d,
        ((iterLaplacian k u x) ^ 2 + u x ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2)) :=
      mul_nonneg hσ.1.le (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ by positivity)
    linarith
  have hDu_L2 : (eLpNorm (periodicWeakGrad u) 2 (torusMeasure d)).toReal ≤ Real.sqrt (2 * C₁) := by
    rw [eLpNorm_congr_ae (isPer_coe 1 hu).periodicWeakGrad_ae_eq]
    refine eLpNorm_two_toReal_le_sqrt
      ((isPer_coe 0 (isPer_top_gradient hu)).memLp 2) (by positivity) hDu_bd
  -- Bound |∫ u| by integrating first equation of (Rmfg)
  have hu_mean_abs : |(∫ x in unitCube d, u x)| ≤ Cu_mean := by
    have hgu := isPer_top_gradient hu
    have haDu := isPer_top_smul_vec P.ha hgu
    have hdkm := isPer_top_iterLaplacian (2 * k) hm
    have hlog := isPer_top_log hm hm_pos
    have hbeta := isPer_top_beta hβ hm hm_pos
    have hdiv0 := integral_spatialDiv_unitCube_eq_zero (isPer_coe 1 haDu)
    have hdk0 := integral_iterLaplacian_eq_zero (by omega : 1 ≤ 2 * k) hm
    have hhalf_cd : IsPeriodicContDiff ∞ (fun y ↦ ‖∇ u y‖ ^ 2 / 2) := by
      have h := isPer_top_mul_scalar (2⁻¹ : ℝ) (isPer_top_normSq hgu)
      simpa only [div_eq_inv_mul] using h
    have hsm_cd : IsPeriodicContDiff ∞ (fun y ↦ σ * m y) := isPer_top_mul_scalar σ hm
    have hsplit_u : ∀ x, u x =
        (-⟪P.b x, ∇ u x⟫_ℝ - ‖∇ u x‖ ^ 2 / 2 - P.V x + σ * m x +
          β (m x) + Real.log (m x)) +
        (spatialDiv (fun y ↦ P.a y • ∇ u y) x + σ * iterLaplacian (2 * k) m x) := fun x ↦ by
      linarith [heq1 x]
    have hzero_int : (∫ x in unitCube d,
        (spatialDiv (fun y ↦ P.a y • ∇ u y) x + σ * iterLaplacian (2 * k) m x)) = 0 := by
      rw [integral_add_unitCube (isPer_coe 0 (isPer_top_spatialDiv haDu)).integrable
        ((isPer_coe 0 hdkm).integrable.const_mul σ), hdiv0, integral_const_mul_unitCube, hdk0,
        mul_zero, add_zero]
    have hrhs_cd : IsPeriodicContDiff 0 (fun x ↦
        -⟪P.b x, ∇ u x⟫_ℝ - ‖∇ u x‖ ^ 2 / 2 - P.V x + σ * m x +
          β (m x) + Real.log (m x)) :=
      isPer_coe 0 ((((((P.hb.inner hgu).neg.sub hhalf_cd).sub P.hV).add hsm_cd).add hbeta).add
        hlog)
    have hzero_cd : IsPeriodicContDiff 0 (fun x ↦
        spatialDiv (fun y ↦ P.a y • ∇ u y) x + σ * iterLaplacian (2 * k) m x) :=
      isPer_coe 0 ((isPer_top_spatialDiv haDu).add (isPer_top_mul_scalar σ hdkm))
    have hu_eq : (∫ x in unitCube d, u x) = ∫ x in unitCube d,
        (-⟪P.b x, ∇ u x⟫_ℝ - ‖∇ u x‖ ^ 2 / 2 - P.V x + σ * m x +
          β (m x) + Real.log (m x)) := by
      rw [setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ hsplit_u x,
        integral_add_unitCube hrhs_cd.integrable hzero_cd.integrable, hzero_int, add_zero]
    have htri : |(∫ x in unitCube d, (-⟪P.b x, ∇ u x⟫_ℝ - ‖∇ u x‖ ^ 2 / 2 - P.V x +
          σ * m x + β (m x) + Real.log (m x)))| ≤
        |(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ)| + (1 / 2) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2) +
          MV + (∫ x in unitCube d, m x) + (∫ x in unitCube d, (-β (m x))) +
          |(∫ x in unitCube d, Real.log (m x))| := by
      have hi1 := (isPer_coe 0 ((P.hb.inner hgu).neg.sub hhalf_cd)).integrable
      have hi2 := (isPer_coe 0 (((P.hb.inner hgu).neg.sub hhalf_cd).sub P.hV)).integrable
      have hi3 :=
        (isPer_coe 0 ((((P.hb.inner hgu).neg.sub hhalf_cd).sub P.hV).add hsm_cd)).integrable
      have hi4 := (isPer_coe 0 (((((P.hb.inner hgu).neg.sub hhalf_cd).sub P.hV).add hsm_cd).add
        hbeta)).integrable
      rw [integral_add_unitCube hi4 (isPer_coe 0 hlog).integrable,
        integral_add_unitCube hi3 (isPer_coe 0 hbeta).integrable,
        integral_add_unitCube hi2 (isPer_coe 0 hsm_cd).integrable,
        integral_sub_unitCube hi1 (isPer_coe 0 P.hV).integrable,
        integral_sub_unitCube (isPer_coe 0 (P.hb.inner hgu).neg).integrable
          (isPer_coe 0 hhalf_cd).integrable,
        integral_neg_unitCube]
      have hdu_half : (∫ x in unitCube d, ‖∇ u x‖ ^ 2 / 2) =
          (1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2) := by
        rw [show (fun x ↦ ‖∇ u x‖ ^ 2 / 2) = fun x ↦ (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2 by
          funext _; ring, integral_const_mul_unitCube]
      have hm_int_nn : 0 ≤ (∫ x in unitCube d, m x) :=
        setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ (hm_pos x).le
      have hb_sm : |(∫ x in unitCube d, σ * m x)| ≤ (∫ x in unitCube d, m x) := by
        rw [integral_const_mul_unitCube, abs_of_nonneg (mul_nonneg hσ.1.le hm_int_nn)]
        nlinarith only [hm_int_nn, hσ.2]
      have hV_int : |(∫ x in unitCube d, P.V x)| ≤ MV := by
        rw [← torusMeasure_eq]
        calc |∫ x, P.V x ∂torusMeasure d|
            ≤ ∫ x, |P.V x| ∂torusMeasure d := abs_integral_le_integral_abs
          _ ≤ ∫ _ : Euc d, MV ∂torusMeasure d :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                (integrable_const_unitCube _)
                (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hMV x)
          _ = MV := by rw [torusMeasure_eq, integral_const_unitCube]
      have hnb : |(∫ x in unitCube d, β (m x))| = (∫ x in unitCube d, (-β (m x))) := by
        rw [← abs_neg, ← integral_neg_unitCube, abs_of_nonneg
          (setIntegral_nonneg (measurableSet_unitCube d)
            fun x _ ↦ neg_nonneg.mpr (hβ.2.1 _ (hm_pos x)))]
      have hdu_nn' : |(1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2)| =
          (1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2) :=
        abs_of_nonneg (mul_nonneg (by norm_num)
          (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ sq_nonneg _))
      have t1 := abs_add_le (-(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) -
        (∫ x in unitCube d, ‖∇ u x‖ ^ 2 / 2) - (∫ x in unitCube d, P.V x) +
        (∫ x in unitCube d, σ * m x) + (∫ x in unitCube d, β (m x)))
        (∫ x in unitCube d, Real.log (m x))
      have t2 := abs_add_le (-(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) -
        (∫ x in unitCube d, ‖∇ u x‖ ^ 2 / 2) - (∫ x in unitCube d, P.V x) +
        (∫ x in unitCube d, σ * m x)) (∫ x in unitCube d, β (m x))
      have t3 := abs_add_le (-(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) -
        (∫ x in unitCube d, ‖∇ u x‖ ^ 2 / 2) - (∫ x in unitCube d, P.V x))
        (∫ x in unitCube d, σ * m x)
      have t4 := abs_sub (-(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ) -
        (∫ x in unitCube d, ‖∇ u x‖ ^ 2 / 2)) (∫ x in unitCube d, P.V x)
      have t5 := abs_sub (-(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ))
        (∫ x in unitCube d, ‖∇ u x‖ ^ 2 / 2)
      rw [abs_neg] at t5
      rw [hdu_half]
      rw [hdu_half] at t1 t2 t3 t4 t5
      rw [hdu_nn'] at t5
      linarith only [t1, t2, t3, t4, t5, hb_sm, hV_int, hnb]
    have hb_bd : |(∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ)| ≤ Mb * (1 / 2 + C₁) := by
      have h1 : |∫ x in unitCube d, ⟪P.b x, ∇ u x⟫_ℝ| ≤
          ∫ x in unitCube d, (Mb * (1 / 2 + ‖∇ u x‖ ^ 2 / 2)) := by
        rw [← torusMeasure_eq]
        have hi_c : Integrable (fun x ↦ Mb * (1 / 2 + ‖∇ u x‖ ^ 2 / 2)) (torusMeasure d) := by
          have hhalf : IsPeriodicContDiff ∞ (fun x ↦ ‖∇ u x‖ ^ 2 / 2) := by
            simpa only [div_eq_inv_mul] using isPer_top_mul_scalar (2⁻¹ : ℝ) (isPer_top_normSq hgu)
          have hc : IsPeriodicContDiff ∞ (fun _ : Euc d ↦ (1 / 2 : ℝ)) :=
            ⟨contDiff_const, IsUnitPeriodic.const (1 / 2 : ℝ)⟩
          exact (isPer_coe 0 (isPer_top_mul_scalar Mb (hc.add hhalf))).integrable
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ abs_nonneg _) hi_c (ae_of_all _ fun x ↦ ?_))
        have hcs := (abs_real_inner_le_norm (P.b x) (∇ u x)).trans
          (mul_le_mul_of_nonneg_right (hMb x) (norm_nonneg _))
        have hsq : ‖∇ u x‖ ≤ 1 / 2 + ‖∇ u x‖ ^ 2 / 2 := by nlinarith [sq_nonneg (‖∇ u x‖ - 1)]
        exact hcs.trans (mul_le_mul_of_nonneg_left hsq hMb0)
      have h2 : (∫ x in unitCube d, Mb * (1 / 2 + ‖∇ u x‖ ^ 2 / 2)) =
          Mb * (1 / 2 + (1 / 2) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2)) := by
        rw [integral_const_mul_unitCube Mb,
          integral_add_unitCube (integrable_const_unitCube _)
            (((isPer_coe 0 (isPer_top_normSq hgu)).integrable).const_mul (1 / 2 : ℝ) |>.congr
              (ae_of_all _ fun x ↦ by dsimp only; ring)),
          integral_const_unitCube, show (fun x ↦ ‖∇ u x‖ ^ 2 / 2) =
            fun x ↦ (1 / 2 : ℝ) * ‖∇ u x‖ ^ 2 from funext fun _ ↦ by ring,
          integral_const_mul_unitCube]
      have h3 : Mb * (1 / 2 + (1 / 2) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2)) ≤ Mb * (1 / 2 + C₁) :=
        mul_le_mul_of_nonneg_left (by linarith) hMb0
      linarith
    have hnb_bd : (∫ x in unitCube d, (-β (m x))) ≤ C₁ := by
      have hnn_a : 0 ≤ (1 / 2 : ℝ) * (∫ x in unitCube d, ‖∇ u x‖ ^ 2 * (m x + 1)) :=
        mul_nonneg (by norm_num) (setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦
          mul_nonneg (sq_nonneg _) (by linarith [(hm_pos x).le]))
      have hnn_b : 0 ≤ (∫ x in unitCube d, β (m x) * (m x - σ)) :=
        setIntegral_nonneg (measurableSet_unitCube d) fun x _ ↦ by
          by_cases hcmp : σ ≤ m x
          · simp [hβ.2.2.2.2 _ hcmp]
          · exact mul_nonneg_of_nonpos_of_nonpos (hβ.2.1 _ (hm_pos x))
              (by linarith [lt_of_not_ge hcmp])
      have hnn_c : 0 ≤ σ * (∫ x in unitCube d,
          ((iterLaplacian k u x) ^ 2 + u x ^ 2 + (iterLaplacian k m x) ^ 2 + m x ^ 2)) :=
        mul_nonneg hσ.1.le (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ by positivity)
      linarith
    have hlog_bd : |(∫ x in unitCube d, Real.log (m x))| ≤ CE + C₁ := by
      have hmax := hEnt (isPer_coe 0 hm) hm_pos
      have hup : (∫ x in unitCube d, Real.log (m x)) ≤ CE + C₁ := by
        have h1 := le_trans (le_max_right _ _) hmax
        have h2 := (abs_le.mp hml_abs).2
        linarith
      refine abs_le.mpr ⟨by linarith [hlog_lb, hCE0], hup⟩
    rw [hu_eq]
    dsimp only [Cu_mean]
    linarith
  have hu_L2 : (eLpNorm u 2 (torusMeasure d)).toReal ≤
      (2 * Real.pi)⁻¹ * Real.sqrt (2 * C₁) + Cu_mean := by
    have hpw := torus_poincare_wirtinger_norm_le hu_w12
    let uLp := hu_w12.memLp.toLp u
    have hnorm_eq : (eLpNorm u 2 (torusMeasure d)).toReal = ‖uLp‖ := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hu_w12.memLp.coeFn_toLp.symm)
    have hgrad_pw : (∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2) =
        (∫ x in unitCube d, ‖∇ u x‖ ^ 2) := by
      rw [← torusMeasure_eq, integral_congr_ae ?_, torusMeasure_eq]
      filter_upwards [(isPer_coe 1 hu).periodicWeakGrad_ae_eq] with x hx
      rw [hx]
    have hsqrt_le : Real.sqrt (∫ x in unitCube d, ‖periodicWeakGrad u x‖ ^ 2) ≤
        Real.sqrt (2 * C₁) := by
      rw [hgrad_pw]; exact Real.sqrt_le_sqrt hDu_bd
    have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    rw [hnorm_eq]
    nlinarith [mul_le_mul_of_nonneg_left hsqrt_le hpi, hu_mean_abs, hpw]
  refine ⟨hsqrt_w12, hu_w12, ?_⟩
  rw [periodicW1pNorm_def, periodicW1pNorm_def]
  dsimp only [C]
  linarith

end CorollaryW12

end Papers.arxiv_2604_00681
