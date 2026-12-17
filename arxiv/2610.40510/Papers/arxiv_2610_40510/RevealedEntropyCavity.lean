module
/- Source paper attribution: Formalization of: Zejia Chen, Chunyang Wang, and Xinyuan Zhang,
"Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking Threshold",
arXiv:2610.40510v2, https://arxiv.org/abs/2610.40510 (author-contributed under the Google CLA and
Apache-2.0). -/

public import Papers.arxiv_2610_40510.RevealedEntropyEmpirical
public import Papers.arxiv_2610_40510.RevealedEntropySmoothed
public import Papers.arxiv_2610_40510.RevealedEntropyCompare

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Revealed Entropy — Cavity Telescoping and Complete-Pairing Limit (Steps 3–4)

This file completes **Steps 3 and 4** of the proof of **Lemma 4.20 (`lem:revealed-entropy-bound`)**
in Appendix E.3 of Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold* (arXiv:2610.40510v2):

1. `Step3CavityUpperBound`: pointwise comparison of the empirical cavity increment to
   `cavityIncrementFunctional`, and telescoping of `smoothedFreeEnergy d n bk t s θ / n` using
   `smoothed_cavity_increment` (`eventually_smoothedFreeEnergy_div_le`).
2. `Step4CompletePairingAndLimit`: comparing `gFreeEnergy d n (d * n / 2) bk t s` to
   `smoothedFreeEnergy d n bk t s θ` via `abs_planted_pinnedFreeEnergy_sub_le` at fixed `θ₀ = 1/4`,
   sending `θ ↑ 1`, and extending from `s ∈ (0, 1)` to all `s ∈ [0, 1]` via
   `pinnedLogLik_expectation_mono_and_lip` (`eventually_planted_pinnedFreeEnergy_le`).
-/

open scoped BigOperators Finset ENNReal
open MeasureTheory ProbabilityTheory Filter Topology

public section

namespace Papers.arxiv_2610_40510

/-! ### 1. Step 3: Cavity Increment Upper Bound and Telescoping `f_n / n` -/

section Step3CavityUpperBound

private lemma cavity_edge_pointwise_approx {d n j : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {t θ₀ ε K_lip : ℝ}
    (hk : SafeBetheKernel bk t) (hθ₀ : 0 < θ₀) (hK : 0 < K_lip)
    {g : RegPairing d n} (hg : IsPartialPairingJ g j)
    (hhi : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀)
    (hd_small : 2 * (d : ℝ) + 4 ≤ θ₀ * ((d * n : ℕ) : ℝ))
    (hLip : ∀ x y : ℝ, 0 ≤ x → x ≤ kernelMax bk t ^ d → 0 ≤ y → y ≤ kernelMax bk t ^ d →
      |x * Real.log x - y * Real.log y| ≤ ε + K_lip * |x - y|)
    (σ : Fin n → Ω) (ξ : Fin n → Bool) (hS : (unmatchedHalfEdges g).Nonempty) :
    let Mmax := kernelMax bk t
    let B_e := 1 + Mmax ^ 2
    |(#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2,
        edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e) -
      ∫ p : Simplex Ω × Simplex Ω,
        cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
        ∂((empSimplexMeasure (unmatchedHalfEdges g) hS
            (fun e => pinnedSiteMarginal hk g σ ξ e.1) : Measure (Simplex Ω)).prod
          (empSimplexMeasure (unmatchedHalfEdges g) hS
            (fun e => pinnedSiteMarginal hk g σ ξ e.1) : Measure (Simplex Ω)))| ≤
      ε + 2 * K_lip * Mmax * (2 / θ₀) ^ 2 * avgKPointTV (pinnedGibbsProb bk g t σ ξ) 2 +
        8 * B_e / (θ₀ * ((d * n : ℕ) : ℝ)) := by
  intro Mmax B_e
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn)
  have h2j_le : 2 * j ≤ d * n := by
    have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
    have h2 : 2 * (j : ℝ) ≤ ((d * n : ℕ) : ℝ) := by nlinarith only [h1, hθ₀, hdn_pos]
    exact_mod_cast h2
  have hU_ge : θ₀ * ((d * n : ℕ) : ℝ) ≤ ((d * n - 2 * j : ℕ) : ℝ) := by
    have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
    rw [Nat.cast_sub h2j_le]
    push_cast at h1 ⊢
    linarith only [h1]
  let S := unmatchedHalfEdges g
  have hcardS : #S = d * n - 2 * j := card_unmatchedHalfEdges hg
  have h2_le_S : 2 ≤ #S := by
    have : (2 : ℝ) ≤ (#S : ℝ) := by rw [hcardS]; linarith only [hd_small, hU_ge]
    exact_mod_cast this
  let Ψ : Simplex Ω × Simplex Ω → ℝ := fun p =>
    cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
  have hΨ_cont : Continuous Ψ := Real.continuous_mul_log.comp
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (((continuous_simplex_coord a).comp continuous_fst).mul continuous_const).mul
        ((continuous_simplex_coord b).comp continuous_snd))
  rw [empSimplexMeasure_integral_prod S hS _ hΨ_cont]
  let F_e : (Fin 2 → RegHalfEdge d n) → ℝ := fun e =>
    Ψ (pinnedSiteMarginal hk g σ ξ (e 0).1, pinnedSiteMarginal hk g σ ξ (e 1).1)
  have hFe_bd : ∀ e : Fin 2 → RegHalfEdge d n, (∀ i, e i ∈ S) → |F_e e| ≤ B_e := fun e _ => by
    have hnn : 0 ≤ cavityEdgeFactor bk t (pinnedSiteMarginal hk g σ ξ (e 0).1)
        (pinnedSiteMarginal hk g σ ξ (e 1).1) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg ((pinnedSiteMarginal hk g σ ξ (e 0).1).2.1 a) (hk.M_nonneg a b))
          ((pinnedSiteMarginal hk g σ ξ (e 1).1).2.1 b)
    have hle : cavityEdgeFactor bk t (pinnedSiteMarginal hk g σ ξ (e 0).1)
        (pinnedSiteMarginal hk g σ ξ (e 1).1) ≤ Mmax := by
      calc ∑ a : Ω, ∑ b : Ω, (pinnedSiteMarginal hk g σ ξ (e 0).1).1 a *
              (bk.M (t : ℂ) a b).re * (pinnedSiteMarginal hk g σ ξ (e 1).1).1 b
          ≤ ∑ a : Ω, ∑ b : Ω, (pinnedSiteMarginal hk g σ ξ (e 0).1).1 a *
              Mmax * (pinnedSiteMarginal hk g σ ξ (e 1).1).1 b :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (M_re_le_kernelMax hk a b)
                ((pinnedSiteMarginal hk g σ ξ (e 0).1).2.1 a))
                ((pinnedSiteMarginal hk g σ ξ (e 1).1).2.1 b)
        _ = Mmax := by
            simp_rw [← Finset.mul_sum, (pinnedSiteMarginal hk g σ ξ (e 1).1).2.2, mul_one,
              ← Finset.sum_mul, (pinnedSiteMarginal hk g σ ξ (e 0).1).2.2, one_mul]
    exact abs_mul_log_le hnn hle
  have hiid := abs_inj_tuples_avg_sub_iid_le S 2 hS.card_pos h2_le_S (by positivity) hFe_bd
  have hiid' : 2 * B_e * ((2 : ℝ) ^ 2 / (#S : ℝ)) ≤ 8 * B_e / (θ₀ * ((d * n : ℕ) : ℝ)) := by
    have hS_ge : θ₀ * ((d * n : ℕ) : ℝ) ≤ (#S : ℝ) := by rw [hcardS]; exact hU_ge
    rw [show 2 * B_e * ((2 : ℝ) ^ 2 / (#S : ℝ)) = 8 * B_e / (#S : ℝ) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hS_ge
  have htv_part : |(#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2,
        edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e) -
      (#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2, F_e e| ≤
      ε + 2 * K_lip * Mmax * (2 / θ₀) ^ 2 * avgKPointTV (pinnedGibbsProb bk g t σ ξ) 2 := by
    have hcard_pos : (0 : ℝ) < (#(unmatchedTuples g 2) : ℝ) := by
      rw [card_unmatchedTuples]; exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr h2_le_S)
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    have heach : ∀ e ∈ unmatchedTuples g 2,
        |edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e) - F_e e| ≤
        ε + 2 * K_lip * Mmax * tvDist (marginalK (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1))
          (prodMarginal1 (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1)) := fun e _ => by
      have h1 := edgeCondMean_nonneg_and_le hk g σ ξ e
      have h2nn : 0 ≤ cavityEdgeFactor bk t (pinnedSiteMarginal hk g σ ξ (e 0).1)
          (pinnedSiteMarginal hk g σ ξ (e 1).1) :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (mul_nonneg ((pinnedSiteMarginal hk g σ ξ (e 0).1).2.1 a) (hk.M_nonneg a b))
            ((pinnedSiteMarginal hk g σ ξ (e 1).1).2.1 b)
      have h2le : cavityEdgeFactor bk t (pinnedSiteMarginal hk g σ ξ (e 0).1)
          (pinnedSiteMarginal hk g σ ξ (e 1).1) ≤ Mmax ^ d := by
        have hle1 : cavityEdgeFactor bk t (pinnedSiteMarginal hk g σ ξ (e 0).1)
            (pinnedSiteMarginal hk g σ ξ (e 1).1) ≤ Mmax := by
          calc _ ≤ ∑ a : Ω, ∑ b : Ω, (pinnedSiteMarginal hk g σ ξ (e 0).1).1 a *
                  Mmax * (pinnedSiteMarginal hk g σ ξ (e 1).1).1 b :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (M_re_le_kernelMax hk a b)
                    ((pinnedSiteMarginal hk g σ ξ (e 0).1).2.1 a))
                    ((pinnedSiteMarginal hk g σ ξ (e 1).1).2.1 b)
            _ = Mmax := by
                simp_rw [← Finset.mul_sum, (pinnedSiteMarginal hk g σ ξ (e 1).1).2.2, mul_one,
                  ← Finset.sum_mul, (pinnedSiteMarginal hk g σ ξ (e 0).1).2.2, one_mul]
        exact hle1.trans (le_self_pow₀ hMmax1 (by omega))
      refine (hLip _ _ h1.1 (h1.2.trans (le_self_pow₀ hMmax1 (by omega))) h2nn h2le).trans ?_
      have hdiff := abs_edgeCondMean_sub_cavityEdgeFactor_le hk g σ ξ e
      have hmul := mul_le_mul_of_nonneg_left hdiff hK.le
      linarith only [hmul]
    calc (#(unmatchedTuples g 2) : ℝ)⁻¹ * |∑ e ∈ unmatchedTuples g 2, _|
        ≤ (#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2,
            (ε + 2 * K_lip * Mmax * tvDist (marginalK (pinnedGibbsProb bk g t σ ξ)
              (fun i => (e i).1))
              (prodMarginal1 (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1))) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum heach)) (inv_pos.mpr hcard_pos).le
      _ = ε + 2 * K_lip * Mmax * ((#(unmatchedTuples g 2) : ℝ)⁻¹ *
            ∑ e ∈ unmatchedTuples g 2, tvDist (marginalK (pinnedGibbsProb bk g t σ ξ)
              (fun i => (e i).1))
              (prodMarginal1 (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            mul_add, inv_mul_cancel_left₀ hcard_pos.ne']; ring
      _ ≤ ε + 2 * K_lip * Mmax * ((2 / θ₀) ^ 2 * avgKPointTV (pinnedGibbsProb bk g t σ ξ) 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (unmatchedTuples_avg_tv_le hd hn hθ₀ hg hhi (by
              have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              have hds := hd_small
              rw [Nat.cast_mul] at hds
              norm_num; linarith only [hds, hd_nn]) _)
            (by positivity))
      _ = _ := by ring
  have htri := abs_sub_le
    ((#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2,
      edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e))
    ((#(unmatchedTuples g 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g 2, F_e e)
    (((#S : ℝ) ^ 2)⁻¹ * ∑ e ∈ Finset.univ.filter (fun e : Fin 2 → RegHalfEdge d n =>
      ∀ i, e i ∈ S), F_e e)
  have hEq_unm : unmatchedTuples g 2 = injTuples S 2 := rfl
  rw [hEq_unm] at htv_part htri
  change |(#(injTuples S 2) : ℝ)⁻¹ * ∑ e ∈ injTuples S 2,
      edgeCondMean bk g t σ ξ e * Real.log (edgeCondMean bk g t σ ξ e) -
    ((#S : ℝ) ^ 2)⁻¹ * ∑ e ∈ Finset.univ.filter (fun e : Fin 2 → RegHalfEdge d n =>
      ∀ i, e i ∈ S), F_e e| ≤ _
  linarith only [htri, htv_part, hiid, hiid']

private lemma cavity_vertex_pointwise_approx {d n j l : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hld : l ≤ d) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {bk : BetheKernel Ω} {t s θ₀ ε K_lip : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hθ₀ : 0 < θ₀) (hK : 0 < K_lip)
    {g : RegPairing d n} (hg : IsPartialPairingJ g j)
    (hhi : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀)
    (hd_small : 2 * (d : ℝ) + 4 ≤ θ₀ * ((d * n : ℕ) : ℝ))
    (hLip : ∀ x y : ℝ, 0 ≤ x → x ≤ kernelMax bk t ^ d → 0 ≤ y → y ≤ kernelMax bk t ^ d →
      |x * Real.log x - y * Real.log y| ≤ ε + K_lip * |x - y|)
    (σ : Fin n → Ω) (ξ : Fin n → Bool) (hS : (unmatchedHalfEdges g).Nonempty) :
    let Mmax := kernelMax bk t
    let B_v := 1 + Mmax ^ (2 * d)
    |(#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
        ((1 - s) * (vertexCondMeanUnrev bk g t σ ξ 0 l e *
            Real.log (vertexCondMeanUnrev bk g t σ ξ 0 l e)) +
          s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
            (vertexCondMeanRev bk g t σ ξ 0 l e a *
              Real.log (vertexCondMeanRev bk g t σ ξ 0 l e a))) -
      ((1 - s) * (∫ μ : Fin l → Simplex Ω,
          cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ)
          ∂Measure.pi (fun _ : Fin l => (empSimplexMeasure (unmatchedHalfEdges g) hS
            (fun e => pinnedSiteMarginal hk g σ ξ e.1) : Measure (Simplex Ω)))) +
        s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
          ∫ μ : Fin l → Simplex Ω,
            (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) *
              Real.log (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b)
            ∂Measure.pi (fun _ : Fin l => (empSimplexMeasure (unmatchedHalfEdges g) hS
              (fun e => pinnedSiteMarginal hk g σ ξ e.1) : Measure (Simplex Ω))))| ≤
      ε + 2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d * avgKPointTV (pinnedGibbsProb bk g t σ ξ) l +
        2 * B_v * (d : ℝ) ^ 2 / (θ₀ * ((d * n : ℕ) : ℝ)) := by
  intro Mmax B_v
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn)
  have h2j_le : 2 * j ≤ d * n := by
    have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
    have h2 : 2 * (j : ℝ) ≤ ((d * n : ℕ) : ℝ) := by nlinarith only [h1, hθ₀, hdn_pos]
    exact_mod_cast h2
  have hU_ge : θ₀ * ((d * n : ℕ) : ℝ) ≤ ((d * n - 2 * j : ℕ) : ℝ) := by
    have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
    rw [Nat.cast_sub h2j_le]
    push_cast at h1 ⊢
    linarith only [h1]
  let S := unmatchedHalfEdges g
  have hcardS : #S = d * n - 2 * j := card_unmatchedHalfEdges hg
  have hl_le_S : l ≤ #S := by
    have : (l : ℝ) ≤ (#S : ℝ) := by
      rw [hcardS]; have : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast hld
      linarith only [this, hd_small, hU_ge]
    exact_mod_cast this
  let Φ_V : (Fin l → Simplex Ω) → ℝ := fun μ =>
    cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ)
  let Φ_T : Ω → (Fin l → Simplex Ω) → ℝ := fun a μ =>
    (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) *
      Real.log (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b)
  have hΦV_cont : Continuous Φ_V :=
    Real.continuous_mul_log.comp (continuous_finsetSum _ fun a _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ =>
        continuous_finsetSum _ fun b _ =>
          continuous_const.mul ((continuous_simplex_coord b).comp (continuous_apply i))))
  have hΦT_cont : ∀ a : Ω, Continuous (Φ_T a) := fun a =>
    Real.continuous_mul_log.comp (continuous_finsetProd _ fun i _ =>
      continuous_finsetSum _ fun b _ =>
        continuous_const.mul ((continuous_simplex_coord b).comp (continuous_apply i)))
  let F_l : (Fin l → RegHalfEdge d n) → ℝ := fun e =>
    (1 - s) * Φ_V (fun i => pinnedSiteMarginal hk g σ ξ (e i).1) +
      s * ∑ a : Ω, (bk.π (t : ℂ) a).re * Φ_T a (fun i => pinnedSiteMarginal hk g σ ξ (e i).1)
  have hrhs_eq : (1 - s) * (∫ μ : Fin l → Simplex Ω, Φ_V μ
        ∂Measure.pi (fun _ : Fin l => (empSimplexMeasure S hS
          (fun e => pinnedSiteMarginal hk g σ ξ e.1) : Measure (Simplex Ω)))) +
      s * ∑ a : Ω, (bk.π (t : ℂ) a).re * ∫ μ : Fin l → Simplex Ω, Φ_T a μ
        ∂Measure.pi (fun _ : Fin l => (empSimplexMeasure S hS
          (fun e => pinnedSiteMarginal hk g σ ξ e.1) : Measure (Simplex Ω))) =
      ((#S : ℝ) ^ l)⁻¹ * ∑ e ∈ Finset.univ.filter (fun e : Fin l → RegHalfEdge d n =>
        ∀ i, e i ∈ S), F_l e := by
    rw [empSimplexMeasure_integral_pi S hS _ l hΦV_cont]
    simp_rw [empSimplexMeasure_integral_pi S hS _ l (hΦT_cont _),
      mul_left_comm _ ((#S : ℝ) ^ l)⁻¹, ← Finset.mul_sum]
    rw [mul_left_comm s ((#S : ℝ) ^ l)⁻¹, ← mul_add]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by
      dsimp only [F_l]; rw [Finset.mul_sum]
  change |(#(unmatchedTuples g l) : ℝ)⁻¹ * _ - ((1 - s) * ∫ μ, Φ_V μ ∂_ +
    s * ∑ a : Ω, (bk.π (t : ℂ) a).re * ∫ μ, Φ_T a μ ∂_)| ≤ _
  rw [hrhs_eq]
  have hT_pt : ∀ a : Ω, ∀ e : Fin l → RegHalfEdge d n,
      0 ≤ (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re *
        (pinnedSiteMarginal hk g σ ξ (e i).1).1 b) ∧
      (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re *
        (pinnedSiteMarginal hk g σ ξ (e i).1).1 b) ≤ Mmax ^ d := fun a e => by
    refine ⟨Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (hk.M_nonneg a b) ((pinnedSiteMarginal hk g σ ξ (e i).1).2.1 b), ?_⟩
    have hprod_le : ∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re *
          (pinnedSiteMarginal hk g σ ξ (e i).1).1 b ≤ Mmax ^ l := by
      calc ∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re *
              (pinnedSiteMarginal hk g σ ξ (e i).1).1 b
          ≤ ∏ _i : Fin l, Mmax := Finset.prod_le_prod₀
            (fun i _ => Finset.sum_nonneg fun b _ =>
              mul_nonneg (hk.M_nonneg a b) ((pinnedSiteMarginal hk g σ ξ (e i).1).2.1 b))
            (fun i _ => by
              calc ∑ b : Ω, (bk.M (t : ℂ) a b).re * (pinnedSiteMarginal hk g σ ξ (e i).1).1 b
                  ≤ ∑ b : Ω, Mmax * (pinnedSiteMarginal hk g σ ξ (e i).1).1 b :=
                    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right
                      (M_re_le_kernelMax hk a b) ((pinnedSiteMarginal hk g σ ξ (e i).1).2.1 b)
                _ = Mmax := by rw [← Finset.mul_sum, (pinnedSiteMarginal hk g σ ξ (e i).1).2.2,
                    mul_one])
        _ = Mmax ^ l := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hprod_le.trans (pow_le_pow_right₀ hMmax1 hld)
  have hV_pt : ∀ e : Fin l → RegHalfEdge d n,
      0 ≤ cavityVertexFactor bk l t (fun i => pinnedSiteMarginal hk g σ ξ (e i).1) ∧
      cavityVertexFactor bk l t (fun i => pinnedSiteMarginal hk g σ ξ (e i).1) ≤ Mmax ^ d :=
    fun e => ⟨Finset.sum_nonneg fun a _ => mul_nonneg (hk.π_nonneg a) (hT_pt a e).1, by
      calc _ ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * Mmax ^ d := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (hT_pt a e).2 (hk.π_nonneg a)
        _ = Mmax ^ d := by rw [← Finset.sum_mul, hk.π_sum, one_mul]⟩
  have hFl_bd : ∀ e : Fin l → RegHalfEdge d n, (∀ i, e i ∈ S) → |F_l e| ≤ B_v := fun e _ => by
    have h1 : |Φ_V (fun i => pinnedSiteMarginal hk g σ ξ (e i).1)| ≤ B_v :=
      (abs_mul_log_le (hV_pt e).1 (hV_pt e).2).trans_eq (by rw [← pow_mul, mul_comm])
    have h2 : |∑ a : Ω, (bk.π (t : ℂ) a).re *
        Φ_T a (fun i => pinnedSiteMarginal hk g σ ξ (e i).1)| ≤ B_v := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * B_v := Finset.sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg (hk.π_nonneg a)]
            exact mul_le_mul_of_nonneg_left ((abs_mul_log_le (hT_pt a e).1 (hT_pt a e).2).trans_eq
              (by rw [← pow_mul, mul_comm])) (hk.π_nonneg a)
        _ = B_v := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
    dsimp only [F_l]
    calc |(1 - s) * _ + s * _| ≤ |(1 - s) * _| + |s * _| := abs_add_le _ _
      _ = (1 - s) * |_| + s * |_| := by
          rw [abs_mul (1 - s), abs_mul s, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
      _ ≤ (1 - s) * B_v + s * B_v := add_le_add
          (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs1))
          (mul_le_mul_of_nonneg_left h2 hs0)
      _ = B_v := by ring
  have hiid := abs_inj_tuples_avg_sub_iid_le S l hS.card_pos hl_le_S (by positivity) hFl_bd
  have hiid' : 2 * B_v * ((l : ℝ) ^ 2 / (#S : ℝ)) ≤
      2 * B_v * (d : ℝ) ^ 2 / (θ₀ * ((d * n : ℕ) : ℝ)) := by
    have hS_ge : θ₀ * ((d * n : ℕ) : ℝ) ≤ (#S : ℝ) := by rw [hcardS]; exact hU_ge
    have hl_le_d : (l : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg l) (by exact_mod_cast hld) 2
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hl_le_d (by positivity))
      (by positivity) hS_ge
  have htv_part : |(#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
        ((1 - s) * (vertexCondMeanUnrev bk g t σ ξ 0 l e *
            Real.log (vertexCondMeanUnrev bk g t σ ξ 0 l e)) +
          s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
            (vertexCondMeanRev bk g t σ ξ 0 l e a *
              Real.log (vertexCondMeanRev bk g t σ ξ 0 l e a))) -
      (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l, F_l e| ≤
      ε + 2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d * avgKPointTV (pinnedGibbsProb bk g t σ ξ) l := by
    have hcard_pos : (0 : ℝ) < (#(unmatchedTuples g l) : ℝ) := by
      rw [card_unmatchedTuples]; exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hl_le_S)
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    have heach : ∀ e ∈ unmatchedTuples g l,
        |((1 - s) * (vertexCondMeanUnrev bk g t σ ξ 0 l e *
            Real.log (vertexCondMeanUnrev bk g t σ ξ 0 l e)) +
          s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
            (vertexCondMeanRev bk g t σ ξ 0 l e a *
              Real.log (vertexCondMeanRev bk g t σ ξ 0 l e a))) - F_l e| ≤
        ε + 2 * K_lip * Mmax ^ d * tvDist (marginalK (pinnedGibbsProb bk g t σ ξ)
          (fun i => (e i).1))
          (prodMarginal1 (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1)) := fun e _ => by
      have hMpow : Mmax ^ l ≤ Mmax ^ d := pow_le_pow_right₀ hMmax1 hld
      have hu := vertexCondMeanUnrev_nonneg_and_le hk g σ ξ 0 l e
      rw [zero_add] at hu
      have hdiff_u : |vertexCondMeanUnrev bk g t σ ξ 0 l e *
          Real.log (vertexCondMeanUnrev bk g t σ ξ 0 l e) -
          Φ_V (fun i => pinnedSiteMarginal hk g σ ξ (e i).1)| ≤
          ε + 2 * K_lip * Mmax ^ d * tvDist (marginalK (pinnedGibbsProb bk g t σ ξ)
            (fun i => (e i).1))
            (prodMarginal1 (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1)) := by
        refine (hLip _ _ hu.1 (hu.2.trans hMpow) (hV_pt e).1 (hV_pt e).2).trans ?_
        have h1 := (abs_vertexCondMeanUnrev_sub_cavityVertexFactor_le hk g σ ξ e).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMpow zero_le_two)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
        have h2 := mul_le_mul_of_nonneg_left h1 hK.le
        linarith only [h2]
      have hdiff_r : |∑ a : Ω, (bk.π (t : ℂ) a).re *
            (vertexCondMeanRev bk g t σ ξ 0 l e a *
              Real.log (vertexCondMeanRev bk g t σ ξ 0 l e a)) -
          ∑ a : Ω, (bk.π (t : ℂ) a).re *
            Φ_T a (fun i => pinnedSiteMarginal hk g σ ξ (e i).1)| ≤
          ε + 2 * K_lip * Mmax ^ d * tvDist (marginalK (pinnedGibbsProb bk g t σ ξ)
            (fun i => (e i).1))
            (prodMarginal1 (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1)) := by
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re *
              (ε + 2 * K_lip * Mmax ^ d * tvDist (marginalK (pinnedGibbsProb bk g t σ ξ)
                (fun i => (e i).1))
                (prodMarginal1 (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1))) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [← mul_sub, abs_mul, abs_of_nonneg (hk.π_nonneg a)]
              refine mul_le_mul_of_nonneg_left ?_ (hk.π_nonneg a)
              have hr := vertexCondMeanRev_nonneg_and_le hk g σ ξ 0 l e a
              rw [zero_add] at hr
              refine (hLip _ _ hr.1 (hr.2.trans hMpow) (hT_pt a e).1 (hT_pt a e).2).trans ?_
              have h1 := (abs_vertexCondMeanRev_sub_prod_le hk g σ ξ e a).trans
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMpow zero_le_two)
                  (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
              have h2 := mul_le_mul_of_nonneg_left h1 hK.le
              linarith only [h2]
          _ = _ := by rw [← Finset.sum_mul, hk.π_sum, one_mul]
      dsimp only [F_l]
      rw [show ∀ a b c d : ℝ, ((1 - s) * a + s * b) - ((1 - s) * c + s * d) =
        (1 - s) * (a - c) + s * (b - d) by intro a b c d; ring]
      calc |(1 - s) * _ + s * _| ≤ (1 - s) * |_| + s * |_| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul (1 - s), abs_mul s, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
        _ ≤ (1 - s) * (ε + 2 * K_lip * Mmax ^ d * _) + s * (ε + 2 * K_lip * Mmax ^ d * _) :=
            add_le_add (mul_le_mul_of_nonneg_left hdiff_u (sub_nonneg.mpr hs1))
              (mul_le_mul_of_nonneg_left hdiff_r hs0)
        _ = _ := by ring
    have h2θ_ge1 : 1 ≤ 2 / θ₀ := by
      have hθ₀_le1 : θ₀ ≤ 1 := by
        have : 0 ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) := by positivity
        linarith only [hhi, this]
      rw [one_le_div hθ₀]; linarith only [hθ₀_le1]
    calc (#(unmatchedTuples g l) : ℝ)⁻¹ * |∑ e ∈ unmatchedTuples g l, _|
        ≤ (#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
            (ε + 2 * K_lip * Mmax ^ d * tvDist (marginalK (pinnedGibbsProb bk g t σ ξ)
              (fun i => (e i).1))
              (prodMarginal1 (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1))) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum heach)) (inv_pos.mpr hcard_pos).le
      _ = ε + 2 * K_lip * Mmax ^ d * ((#(unmatchedTuples g l) : ℝ)⁻¹ *
            ∑ e ∈ unmatchedTuples g l, tvDist (marginalK (pinnedGibbsProb bk g t σ ξ)
              (fun i => (e i).1))
              (prodMarginal1 (pinnedGibbsProb bk g t σ ξ) (fun i => (e i).1))) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
            mul_add, inv_mul_cancel_left₀ hcard_pos.ne']; ring
      _ ≤ ε + 2 * K_lip * Mmax ^ d *
            ((2 / θ₀) ^ d * avgKPointTV (pinnedGibbsProb bk g t σ ξ) l) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have hlt_sm : 2 * (l : ℝ) ≤ θ₀ * ((d * n : ℕ) : ℝ) := by
            have : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast hld
            linarith only [this, hd_small]
          have havg_nn : 0 ≤ avgKPointTV (pinnedGibbsProb bk g t σ ξ) l := by
            unfold avgKPointTV
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          exact (unmatchedTuples_avg_tv_le hd hn hθ₀ hg hhi hlt_sm _).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2θ_ge1 hld) havg_nn)
      _ = _ := by ring
  have htri := abs_sub_le
    ((#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l,
      ((1 - s) * (vertexCondMeanUnrev bk g t σ ξ 0 l e *
          Real.log (vertexCondMeanUnrev bk g t σ ξ 0 l e)) +
        s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
          (vertexCondMeanRev bk g t σ ξ 0 l e a *
            Real.log (vertexCondMeanRev bk g t σ ξ 0 l e a))))
    ((#(unmatchedTuples g l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples g l, F_l e)
    (((#S : ℝ) ^ l)⁻¹ * ∑ e ∈ Finset.univ.filter (fun e : Fin l → RegHalfEdge d n =>
      ∀ i, e i ∈ S), F_l e)
  have hEq_unm : unmatchedTuples g l = injTuples S l := rfl
  rw [hEq_unm] at htv_part htri ⊢
  linarith only [htri, htv_part, hiid, hiid']

private lemma cavity_pointwise_step3_comparison {d n j : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s θ θ₀ ε K_lip : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ₀ : 0 < θ₀) (hε : 0 < ε) (hK : 0 < K_lip)
    (hhi : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀)
    (hd_small : 2 * (d : ℝ) + 4 ≤ θ₀ * ((d * n : ℕ) : ℝ))
    (ha : 0 < partialFirstMoment d n j bk t)
    (hLip : ∀ x y : ℝ, 0 ≤ x → x ≤ kernelMax bk t ^ d → 0 ≤ y → y ≤ kernelMax bk t ^ d →
      |x * Real.log x - y * Real.log y| ≤ ε + K_lip * |x - y|) :
    let P := (plantedPartialMeasure d n j bk t).prod (revealMeasure n s)
    let Mmax := kernelMax bk t
    let B_v := 1 + Mmax ^ (2 * d)
    let B_e := 1 + Mmax ^ 2
    ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * vertexIncTerm d n j bk t s l) -
      (θ * (d : ℝ) / 2) * edgeIncTerm d n j bk t s) -
    ∫ x, (if hS : (unmatchedHalfEdges x.1.1).Nonempty then
        cavityIncrementFunctional bk d t s θ
          (empSimplexMeasure (unmatchedHalfEdges x.1.1) hS
            (fun e => pinnedSiteMarginal hk x.1.1 x.1.2 x.2 e.1)) else 0) ∂P ≤
      (1 + (d : ℝ)) * ε +
      (2 * B_v * (d : ℝ) ^ 2 + 4 * (d : ℝ) * B_e) / (θ₀ * ((d * n : ℕ) : ℝ)) +
      (2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d) *
        (∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) l ∂P) +
      (2 * (d : ℝ) * K_lip * Mmax * (2 / θ₀) ^ 2) *
        ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2 ∂P := by
  intro P Mmax B_v B_e
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn)
  have h2j_le : 2 * j ≤ d * n := by
    have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
    have h2 : 2 * (j : ℝ) ≤ ((d * n : ℕ) : ℝ) := by nlinarith only [h1, hθ₀, hdn_pos]
    exact_mod_cast h2
  have hU_ge : θ₀ * ((d * n : ℕ) : ℝ) ≤ ((d * n - 2 * j : ℕ) : ℝ) := by
    have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
    rw [Nat.cast_sub h2j_le]
    push_cast at h1 ⊢
    linarith only [h1]
  have hq_prob : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have hr_prob : IsProbabilityMeasure (revealMeasure n s) :=
    isProbabilityMeasure_revealMeasure n hs0 hs1
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hpmf_nn : ∀ l : ℕ, 0 ≤ binomPMF d θ l := fun l => by
    unfold binomPMF
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ0.le _))
      (pow_nonneg (sub_nonneg.mpr hθ1.le) _)
  have hlhs_int : ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * vertexIncTerm d n j bk t s l) -
        (θ * (d : ℝ) / 2) * edgeIncTerm d n j bk t s) -
      ∫ x, (if hS : (unmatchedHalfEdges x.1.1).Nonempty then
          cavityIncrementFunctional bk d t s θ
            (empSimplexMeasure (unmatchedHalfEdges x.1.1) hS
              (fun e => pinnedSiteMarginal hk x.1.1 x.1.2 x.2 e.1)) else 0) ∂P =
      ∫ x, (((∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          ((#(unmatchedTuples x.1.1 l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples x.1.1 l,
            ((1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e *
                Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e)) +
              s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
                (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a *
                  Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a))))) -
        (θ * (d : ℝ) / 2) * ((#(unmatchedTuples x.1.1 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples x.1.1 2,
          edgeCondMean bk x.1.1 t x.1.2 x.2 e *
            Real.log (edgeCondMean bk x.1.1 t x.1.2 x.2 e))) -
        (if hS : (unmatchedHalfEdges x.1.1).Nonempty then
          cavityIncrementFunctional bk d t s θ
            (empSimplexMeasure (unmatchedHalfEdges x.1.1) hS
              (fun e => pinnedSiteMarginal hk x.1.1 x.1.2 x.2 e.1)) else 0)) ∂P := by
    unfold vertexIncTerm edgeIncTerm
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun _ _ => Integrable.of_finite),
      ← integral_sub Integrable.of_finite Integrable.of_finite,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
  have hrhs_int : (1 + (d : ℝ)) * ε +
      (2 * B_v * (d : ℝ) ^ 2 + 4 * (d : ℝ) * B_e) / (θ₀ * ((d * n : ℕ) : ℝ)) +
      (2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d) *
        (∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) l ∂P) +
      (2 * (d : ℝ) * K_lip * Mmax * (2 / θ₀) ^ 2) *
        ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2 ∂P =
      ∫ x, ((1 + (d : ℝ)) * ε +
        (2 * B_v * (d : ℝ) ^ 2 + 4 * (d : ℝ) * B_e) / (θ₀ * ((d * n : ℕ) : ℝ)) +
        (2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d) *
          (∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
            avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) l) +
        (2 * (d : ℝ) * K_lip * Mmax * (2 / θ₀) ^ 2) *
          avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2) ∂P := by
    simp_rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite),
      integral_const_mul]
  rw [hlhs_int, hrhs_int]
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [smul_eq_mul, smul_eq_mul]
  by_cases hx0 : P.real {x} = 0
  · simp [hx0]
  · have hxpos : 0 < P.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hx0)
    have hq_pos : 0 < (plantedPartialMeasure d n j bk t).real {x.1} := by
      rw [show ({x} : Set _) = ({x.1} ×ˢ {x.2}) by ext z; simp [Prod.ext_iff],
        Measure.real, Measure.prod_prod, ENNReal.toReal_mul] at hxpos
      by_contra hle; push Not at hle
      have h0 : (plantedPartialMeasure d n j bk t).real {x.1} = 0 :=
        le_antisymm hle measureReal_nonneg
      rw [Measure.real] at h0; simp [h0] at hxpos
    have hgJ : IsPartialPairingJ x.1.1 j :=
      plantedPartialMeasure_supp_isPartialPairingJ hk.π_nonneg hk.M_nonneg ha hq_pos
    have hSne : (unmatchedHalfEdges x.1.1).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [card_unmatchedHalfEdges hgJ]
      have : (1 : ℝ) ≤ ((d * n - 2 * j : ℕ) : ℝ) := by linarith only [hd_small, hU_ge]
      exact_mod_cast this
    refine mul_le_mul_of_nonneg_left ?_ hxpos.le
    simp only [hSne, ↓reduceDIte]
    unfold cavityIncrementFunctional
    rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intro a b c d; ring]
    refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
    let νx := empSimplexMeasure (unmatchedHalfEdges x.1.1) hSne
      (fun e => pinnedSiteMarginal hk x.1.1 x.1.2 x.2 e.1)
    let V1 (l : ℕ) : ℝ := (#(unmatchedTuples x.1.1 l) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples x.1.1 l,
      ((1 - s) * (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e *
          Real.log (vertexCondMeanUnrev bk x.1.1 t x.1.2 x.2 0 l e)) +
        s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
          (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a *
            Real.log (vertexCondMeanRev bk x.1.1 t x.1.2 x.2 0 l e a)))
    let V2 (l : ℕ) : ℝ :=
      (1 - s) * (∫ μ : Fin l → Simplex Ω,
          cavityVertexFactor bk l t μ * Real.log (cavityVertexFactor bk l t μ)
          ∂Measure.pi (fun _ : Fin l => (νx : Measure (Simplex Ω)))) +
        s * ∑ a : Ω, (bk.π (t : ℂ) a).re *
          ∫ μ : Fin l → Simplex Ω,
            (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b) *
              Real.log (∏ i : Fin l, ∑ b : Ω, (bk.M (t : ℂ) a b).re * (μ i).1 b)
            ∂Measure.pi (fun _ : Fin l => (νx : Measure (Simplex Ω)))
    let E1 : ℝ := (#(unmatchedTuples x.1.1 2) : ℝ)⁻¹ * ∑ e ∈ unmatchedTuples x.1.1 2,
      edgeCondMean bk x.1.1 t x.1.2 x.2 e * Real.log (edgeCondMean bk x.1.1 t x.1.2 x.2 e)
    let E2 : ℝ := ∫ p : Simplex Ω × Simplex Ω,
      cavityEdgeFactor bk t p.1 p.2 * Real.log (cavityEdgeFactor bk t p.1 p.2)
      ∂((νx : Measure (Simplex Ω)).prod (νx : Measure (Simplex Ω)))
    change |∑ l ∈ Finset.range (d + 1), binomPMF d θ l * V1 l -
        ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * V2 l| +
      |(θ * (d : ℝ) / 2) * E1 - (θ * (d : ℝ) / 2) * E2| ≤ _
    have h1_bd : |∑ l ∈ Finset.range (d + 1), binomPMF d θ l * V1 l -
        ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * V2 l| ≤
        ε + 2 * B_v * (d : ℝ) ^ 2 / (θ₀ * ((d * n : ℕ) : ℝ)) +
          2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d *
            ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) l := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              (ε + 2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d *
                  avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) l +
                2 * B_v * (d : ℝ) ^ 2 / (θ₀ * ((d * n : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun l hl => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hpmf_nn l)]
            exact mul_le_mul_of_nonneg_left
              (cavity_vertex_pointwise_approx hd hn
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hk hs0 hs1 hθ₀ hK hgJ hhi
                hd_small hLip x.1.2 x.2 hSne)
              (hpmf_nn l)
        _ = (∑ l ∈ Finset.range (d + 1), binomPMF d θ l) *
              (ε + 2 * B_v * (d : ℝ) ^ 2 / (θ₀ * ((d * n : ℕ) : ℝ))) +
            2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d *
              ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
                avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) l := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_binomPMF_eq_one, one_mul]
    have h2_bd : |(θ * (d : ℝ) / 2) * E1 - (θ * (d : ℝ) / 2) * E2| ≤
        (d : ℝ) * ε + 4 * (d : ℝ) * B_e / (θ₀ * ((d * n : ℕ) : ℝ)) +
          2 * (d : ℝ) * K_lip * Mmax * (2 / θ₀) ^ 2 *
            avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θ * (d : ℝ) / 2)]
      have hθd : θ * (d : ℝ) / 2 ≤ (d : ℝ) / 2 := by
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith only [hθ1, hd_nn]
      calc (θ * (d : ℝ) / 2) * |E1 - E2|
          ≤ ((d : ℝ) / 2) * (ε + 2 * K_lip * Mmax * (2 / θ₀) ^ 2 *
              avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2 +
              8 * B_e / (θ₀ * ((d * n : ℕ) : ℝ))) :=
            mul_le_mul hθd
              (cavity_edge_pointwise_approx hd hn hk hθ₀ hK hgJ hhi hd_small hLip x.1.2 x.2 hSne)
              (abs_nonneg _) (by positivity)
        _ ≤ _ := by
            have havg_nn : 0 ≤ avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2 := by
              unfold avgKPointTV
              exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
                mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
            have hMmax_nn : 0 ≤ Mmax := le_trans zero_le_one (one_le_kernelMax hk)
            have h2k_nn : 0 ≤ 2 * (d : ℝ) * K_lip * Mmax * (2 / θ₀) ^ 2 *
                avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2 := by positivity
            have hd_e_nn : 0 ≤ (d : ℝ) * ε := by positivity
            rw [show ((d : ℝ) / 2) * (ε + 2 * K_lip * Mmax * (2 / θ₀) ^ 2 *
                  avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2 +
                  8 * B_e / (θ₀ * ((d * n : ℕ) : ℝ))) =
                ((d : ℝ) * ε) / 2 + (2 * (d : ℝ) * K_lip * Mmax * (2 / θ₀) ^ 2 *
                  avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2) / 2 +
                4 * (d : ℝ) * B_e / (θ₀ * ((d * n : ℕ) : ℝ)) by ring]
            linarith only [h2k_nn, hd_e_nn]
    rw [show (2 * B_v * (d : ℝ) ^ 2 + 4 * (d : ℝ) * B_e) / (θ₀ * ((d * n : ℕ) : ℝ)) =
      2 * B_v * (d : ℝ) ^ 2 / (θ₀ * ((d * n : ℕ) : ℝ)) +
      4 * (d : ℝ) * B_e / (θ₀ * ((d * n : ℕ) : ℝ)) by ring]
    linarith only [h1_bd, h2_bd]

/-- **Step 3 — Smoothed free-energy asymptotic upper bound**: for `s ∈ (0, 1)`, `θ ∈ (0, 1)`,
and `ε > 0`, eventually `smoothedFreeEnergy d n bk t s θ / n ≤ maxRevealedBethe bk d t s +
(1 - θ^d) M_B + ε`, where `M_B` is independent of `θ` and `s`. -/
theorem eventually_smoothedFreeEnergy_div_le {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s θ ε : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 < s) (hs1 : s < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    let Mmax := kernelMax bk t
    let M_B := (1 + Mmax ^ (2 * d)) + (d : ℝ) * (1 + Mmax ^ 2) + (d : ℝ) * (1 + Mmax) ^ 2
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      smoothedFreeEnergy d n bk t s θ / (n : ℝ) ≤
        maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε := by
  intro Mmax M_B
  have : Nonempty Ω := hk.nonempty
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  let θ₀ : ℝ := min θ (1 - θ) / 2
  have hθ₀ : 0 < θ₀ := half_pos (lt_min hθ0 (sub_pos.mpr hθ1))
  let B_v : ℝ := 1 + Mmax ^ (2 * d)
  let B_e : ℝ := 1 + Mmax ^ 2
  let M_H : ℝ := B_v + (d : ℝ) * B_e
  have hMH_pos : 0 < M_H := by dsimp only [M_H, B_v, B_e]; positivity
  let ε₁ : ℝ := ε / (6 * (1 + (d : ℝ)))
  have hε₁ : 0 < ε₁ := by dsimp only [ε₁]; positivity
  obtain ⟨K_lip, hK, hLip⟩ := mul_log_uniform_linear (B := Mmax ^ d) hε₁
  obtain ⟨δ, hδ, hbary_bd⟩ := barycenter_approx_upper_bound
    (continuous_cavityIncrementFunctional bk d t s θ)
    (π := fun a => (bk.π (t : ℂ) a).re) (ε := ε / 6) (by positivity)
  obtain ⟨n₁, _, hadm⟩ := binom_window_admissible hd hθ0 hθ1
  obtain ⟨_, _, _, _, n₂, _, hedge⟩ := edge_insertion_ratio_and_increment hd hk hθ₀
  obtain ⟨C1, hC1, n₃, _, hmom1⟩ := plantedPartial_profile_moment_le hd hk hθ₀ (m := 1) le_rfl
  obtain ⟨C_sm, hCsm, n₄, _, hsm_inc⟩ := smoothed_cavity_increment hd hk hθ0 hθ1
  have hsup_le : sSup (cavityIncrementFunctional bk d t s θ ''
        CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)) ≤
      maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B := by
    let π₀ : Simplex Ω := ⟨fun a => (bk.π (t : ℂ) a).re, hk.π_nonneg, hk.π_sum⟩
    refine csSup_le ⟨_, ⟨diracMessageDist π₀, diracMessageDist_mem π₀, rfl⟩⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact cavityIncrementFunctional_le_on_cavityDist hk hs0.le hs1.le hθ0.le hθ1.le hν
  have hsup_abs : |sSup (cavityIncrementFunctional bk d t s θ ''
      CavityMessageDist (fun a => (bk.π (t : ℂ) a).re))| ≤ M_H := by
    let π₀ : Simplex Ω := ⟨fun a => (bk.π (t : ℂ) a).re, hk.π_nonneg, hk.π_sum⟩
    have hne : (cavityIncrementFunctional bk d t s θ ''
        CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)).Nonempty :=
      ⟨_, ⟨diracMessageDist π₀, diracMessageDist_mem π₀, rfl⟩⟩
    have hbdd : BddAbove (cavityIncrementFunctional bk d t s θ ''
        CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)) :=
      ((isCompact_cavityMessageDist _).image
        (continuous_cavityIncrementFunctional bk d t s θ)).bddAbove
    refine abs_le.mpr ⟨?_, csSup_le hne fun _ ⟨ν, _, hνeq⟩ =>
      hνeq ▸ (abs_le.mp (abs_cavityIncrementFunctional_le hk hs0.le hs1.le hθ0.le hθ1.le ν)).2⟩
    exact (abs_le.mp (abs_cavityIncrementFunctional_le hk hs0.le hs1.le hθ0.le hθ1.le
      (diracMessageDist π₀))).1.trans
      (le_csSup hbdd ⟨diracMessageDist π₀, diracMessageDist_mem π₀, rfl⟩)
  have hH_lin : ∀ ν : ProbabilityMeasure (Simplex Ω),
      cavityIncrementFunctional bk d t s θ ν ≤
        maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε / 6 +
          (2 * M_H / δ) * ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a ∂(ν : Measure (Simplex Ω))) -
            (bk.π (t : ℂ) a).re| := fun ν => by
    by_cases hlt : ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a ∂(ν : Measure (Simplex Ω))) -
        (bk.π (t : ℂ) a).re| < δ
    · have h1 := (hbary_bd ν hlt).trans (add_le_add hsup_le le_rfl)
      have hnn : 0 ≤ (2 * M_H / δ) * ∑ a : Ω,
          |(∫ μ : Simplex Ω, μ.1 a ∂(ν : Measure (Simplex Ω))) - (bk.π (t : ℂ) a).re| :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith only [h1, hnn]
    · push Not at hlt
      have h1 := (abs_le.mp (abs_cavityIncrementFunctional_le (d := d) hk hs0.le hs1.le
        hθ0.le hθ1.le ν)).2
      have h2 := (abs_le.mp hsup_abs).1
      have hmul : 2 * M_H ≤ (2 * M_H / δ) * ∑ a : Ω,
          |(∫ μ : Simplex Ω, μ.1 a ∂(ν : Measure (Simplex Ω))) - (bk.π (t : ℂ) a).re| := by
        calc 2 * M_H = (2 * M_H / δ) * δ := by field_simp [hδ.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hlt (by positivity)
      linarith only [h1, h2, hsup_le, hmul, hε]
  let pinErr (n : ℕ) : ℝ :=
    Real.sqrt (3 * ((max d 2 : ℕ) : ℝ) * (((max d 2 : ℕ) : ℝ) - 1) *
        Real.log (Fintype.card Ω : ℝ) / (4 * Real.sqrt ((n : ℝ) * s * (1 - s)))) +
      ((max d 2 : ℕ) : ℝ) * (((max d 2 : ℕ) : ℝ) - 1) / (2 * (n : ℝ))
  have hpin_tendsto : Tendsto pinErr atTop (𝓝 0) := by
    let A : ℝ := 3 * ((max d 2 : ℕ) : ℝ) * (((max d 2 : ℕ) : ℝ) - 1) *
      Real.log (Fintype.card Ω : ℝ) / (4 * Real.sqrt (s * (1 - s)))
    let B : ℝ := ((max d 2 : ℕ) : ℝ) * (((max d 2 : ℕ) : ℝ) - 1) / 2
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (A / Real.sqrt (n : ℝ)) + B / (n : ℝ))
        atTop (𝓝 (Real.sqrt 0 + 0)) := by
      refine (Real.continuous_sqrt.continuousAt.tendsto.comp ?_).add ?_
      · exact tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [Real.sqrt_zero, add_zero] at h1
    refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    dsimp only [pinErr, A, B]
    have hs1s : 0 < s * (1 - s) := mul_pos hs0 (sub_pos.mpr hs1)
    have hns : Real.sqrt ((n : ℝ) * s * (1 - s)) = Real.sqrt (n : ℝ) * Real.sqrt (s * (1 - s)) := by
      rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
    rw [hns]; congr 1
    · congr 1; ring
    · ring
  have hlog_sq_tendsto : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have hsub : ∀ n : ℕ, 4 ≤ n → 0 ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) ∧
        Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) ≤
          256 / Real.sqrt (Real.sqrt (n : ℝ)) := fun n hn => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have h4_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr hsq_pos
      have h8_pos : 0 < Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := Real.sqrt_pos.mpr h4_pos
      have hlog : Real.log ((n : ℝ) + 1) ≤ 16 * Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by
        have hn2 : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith only [this]
        have hlog_n2 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log (n : ℝ) := by
          have := Real.log_le_log (by positivity) hn2
          rwa [Real.log_pow, Nat.cast_ofNat] at this
        have hlog_n : Real.log (n : ℝ) ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) := by
          have hr' := Real.log_le_sub_one_of_pos h8_pos
          rw [Real.log_sqrt h4_pos.le, Real.log_sqrt hsq_pos.le, Real.log_sqrt hn_pos.le] at hr'
          linarith only [hr']
        linarith only [hlog_n2, hlog_n]
      refine ⟨by positivity, ?_⟩
      have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_nonneg (by linarith only [hn_pos])
      have hsq_log : Real.log ((n : ℝ) + 1) ^ 2 ≤ 256 * Real.sqrt (Real.sqrt (n : ℝ)) := by
        calc Real.log ((n : ℝ) + 1) ^ 2
            ≤ (16 * Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ)))) ^ 2 :=
              pow_le_pow_left₀ hlog_nn hlog 2
          _ = 256 * (Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))) ^ 2) := by ring
          _ = 256 * Real.sqrt (Real.sqrt (n : ℝ)) := by rw [Real.sq_sqrt h4_pos.le]
      calc Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)
          ≤ (256 * Real.sqrt (Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ) :=
            div_le_div_of_nonneg_right hsq_log hsq_pos.le
        _ = 256 / Real.sqrt (Real.sqrt (n : ℝ)) := by
            rw [div_eq_div_iff hsq_pos.ne' h4_pos.ne', mul_assoc, Real.mul_self_sqrt hsq_pos.le]
    exact squeeze_zero' (Filter.eventually_atTop.mpr ⟨4, fun n hn => (hsub n hn).1⟩)
      (Filter.eventually_atTop.mpr ⟨4, fun n hn => (hsub n hn).2⟩)
      (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
  have hlog_div_tendsto : Tendsto (fun n : ℕ => Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun n hn =>
          div_nonneg (Real.log_nonneg (by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith only [this])) (Nat.cast_nonneg n)⟩)
        (Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩) hlog_sq_tendsto
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hlog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
        have hexp4 : Real.exp 1 ≤ 4 := by
          have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
            linarith only [Real.add_one_le_exp (-1 / 2 : ℝ)]
          have hhalf_pos : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
            rw [← Real.exp_neg, neg_div, neg_neg] at hinv
            norm_num at hinv; exact hinv
          have hsq : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
            rw [sq, ← Real.exp_add]; norm_num
          rw [hsq]; nlinarith only [hhalf_pos, Real.exp_pos (1 / 2 : ℝ)]
        have h1 : Real.exp 1 ≤ (n : ℝ) + 1 := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith only [this, hexp4]
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
      have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith only [h1n])
          _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
      calc Real.log ((n : ℝ) + 1) / (n : ℝ)
          ≤ Real.log ((n : ℝ) + 1) / Real.sqrt (n : ℝ) :=
            div_le_div_of_nonneg_left (by linarith only [hlog1]) hsq_pos hsq_le
        _ ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith only [hlog1]) hsq_pos.le
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp h0
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  let C_pin : ℝ := 2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d + 2 * (d : ℝ) * K_lip * Mmax * (2 / θ₀) ^ 2
  let C_bary : ℝ := (2 * M_H / δ) * (C1 / θ₀)
  let C_iid : ℝ := (2 * B_v * (d : ℝ) ^ 2 + 4 * (d : ℝ) * B_e) / (θ₀ * (d : ℝ))
  have htot_tendsto : Tendsto (fun n : ℕ =>
      C_iid / (n : ℝ) + C_pin * pinErr n + C_bary * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) +
        C_sm * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := C_iid)).div_atTop tendsto_natCast_atTop_atTop).add
      (hpin_tendsto.const_mul C_pin)).add
      ((hlog_div_tendsto.const_mul C_bary).add (hlog_sq_tendsto.const_mul C_sm))
    simpa only [mul_zero, add_zero, add_assoc] using h
  obtain ⟨n₅, hn₅⟩ := Filter.eventually_atTop.mp
    (htot_tendsto.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))
  let n_small : ℕ := Nat.ceil ((2 * (d : ℝ) + 4) / (θ₀ * (d : ℝ))) + 4
  let N₁ : ℕ := max n₁ (max n₂ (max n₃ (max n₄ (max n₅ n_small))))
  have hstep_n : ∀ n : ℕ, N₁ ≤ n →
      smoothedFreeEnergy d (n + 1) bk t s θ - smoothedFreeEnergy d n bk t s θ ≤
        maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + 2 * ε / 3 := by
    intro n hn
    have hn_n1 : n₁ ≤ n := by omega
    have hn_n2 : n₂ ≤ n := by omega
    have hn_n3 : n₃ ≤ n := by omega
    have hn_n4 : n₄ ≤ n := by omega
    have hn_n5 : n₅ ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hsm_bd := (abs_le.mp (hsm_inc s hs0.le hs1.le n hn_n4)).2
    have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd hn1)
    have hd_small : 2 * (d : ℝ) + 4 ≤ θ₀ * ((d * n : ℕ) : ℝ) := by
      have hceil : (2 * (d : ℝ) + 4) / (θ₀ * (d : ℝ)) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
          Nat.ceil ((2 * (d : ℝ) + 4) / (θ₀ * (d : ℝ))) ≤ n))
      rw [div_le_iff₀ (by positivity)] at hceil
      rw [Nat.cast_mul]; linarith only [hceil]
    have hterm_j : ∀ j ∈ binomWindow n (d * n) θ,
        (∑ l ∈ Finset.range (d + 1), binomPMF d θ l * vertexIncTerm d n j bk t s l) -
          (θ * (d : ℝ) / 2) * edgeIncTerm d n j bk t s ≤
        maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε / 3 +
          (C_iid / (n : ℝ) + C_pin * pinErr n +
            C_bary * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) := fun j hj => by
      have hA := hadm n (d * n) j 1 hn_n1 le_rfl (by omega) hj (by omega)
      have hlo : θ₀ ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) :=
        hA.2.2.1.trans (div_le_div_of_nonneg_right
          (by exact_mod_cast (by omega : 2 * (j - 1) ≤ 2 * j)) hdn_pos.le)
      have hhi : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀ :=
        (div_le_div_of_nonneg_right
          (by exact_mod_cast (by omega : 2 * j ≤ 2 * (j + 1))) hdn_pos.le).trans hA.2.2.2
      have ha : 0 < partialFirstMoment d n j bk t :=
        (hedge s hs0.le hs1.le n j hn_n2 (by omega) hlo hhi).1
      have hcmp := cavity_pointwise_step3_comparison hd hn1 hk hs0.le hs1.le hθ0 hθ1 hθ₀ hε₁ hK
        hhi hd_small ha hLip
      let P := (plantedPartialMeasure d n j bk t).prod (revealMeasure n s)
      have hq_prob : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
        isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
      have hr_prob : IsProbabilityMeasure (revealMeasure n s) :=
        isProbabilityMeasure_revealMeasure n hs0.le hs1.le
      have hH_int : ∫ x, (if hS : (unmatchedHalfEdges x.1.1).Nonempty then
            cavityIncrementFunctional bk d t s θ
              (empSimplexMeasure (unmatchedHalfEdges x.1.1) hS
                (fun e => pinnedSiteMarginal hk x.1.1 x.1.2 x.2 e.1)) else 0) ∂P ≤
          maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε / 6 +
            C_bary * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
        have hM_nn : 0 ≤ maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε / 6 := by
          have := maxRevealedBethe_nonneg hk d s
          have h1θ : 0 ≤ 1 - θ ^ d := sub_nonneg.mpr (pow_le_one₀ hθ0.le hθ1.le)
          have hMB_nn : 0 ≤ M_B := by dsimp only [M_B]; positivity
          linarith only [this, mul_nonneg h1θ hMB_nn, hε]
        have hpt_int : ∫ x, (if hS : (unmatchedHalfEdges x.1.1).Nonempty then
              cavityIncrementFunctional bk d t s θ
                (empSimplexMeasure (unmatchedHalfEdges x.1.1) hS
                  (fun e => pinnedSiteMarginal hk x.1.1 x.1.2 x.2 e.1)) else 0) ∂P ≤
            ∫ x, (maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε / 6 +
              (2 * M_H / δ) * (if hS : (unmatchedHalfEdges x.1.1).Nonempty then
                ∑ a : Ω, |(∫ μ : Simplex Ω, μ.1 a
                  ∂(empSimplexMeasure (unmatchedHalfEdges x.1.1) hS
                      (fun e => pinnedSiteMarginal hk x.1.1 x.1.2 x.2 e.1) : Measure (Simplex Ω))) -
                  (bk.π (t : ℂ) a).re| else 0)) ∂P := by
          refine integral_mono Integrable.of_finite Integrable.of_finite fun x => ?_
          split_ifs with hS
          · exact hH_lin _
          · simp only [mul_zero, add_zero]; exact hM_nn
        refine hpt_int.trans ?_
        rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
          one_smul, integral_const_mul]
        have h2j_lt : 2 * j < d * n := by
          have h1 : 2 * (j : ℝ) ≤ (1 - θ₀) * ((d * n : ℕ) : ℝ) := (div_le_iff₀ hdn_pos).mp hhi
          have h2 : 2 * (j : ℝ) < ((d * n : ℕ) : ℝ) := by nlinarith only [h1, hθ₀, hdn_pos]
          exact_mod_cast h2
        have hb1 := expected_barycenter_l1_le hd hn1 h2j_lt hk hs0.le hs1.le hθ₀ ha hhi
        have hm1 := hmom1 n j hn_n3 (by omega) hlo
        simp only [pow_one] at hm1
        have hmul := mul_le_mul_of_nonneg_left (hb1.trans (mul_le_mul_of_nonneg_left hm1
          (by positivity))) (by positivity : 0 ≤ 2 * M_H / δ)
        have heq : (2 * M_H / δ) * ((1 / θ₀) *
              (C1 * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)))) =
            C_bary * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by dsimp only [C_bary]; ring
        linarith only [hmul, heq]
      have hpin_l : ∀ l ≤ max d 2,
          ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) l ∂P ≤ pinErr n := fun l hlm => by
        refine (expected_avgKPointTV_plantedPartial_le hn1 (by omega) hk hs0 hs1 ha).trans ?_
        have hprod_le : (l : ℝ) * ((l : ℝ) - 1) ≤
            ((max d 2 : ℕ) : ℝ) * (((max d 2 : ℕ) : ℝ) - 1) := by
          cases l with
          | zero =>
            have h2m : (2 : ℝ) ≤ ((max d 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right d 2
            simp only [Nat.cast_zero, zero_mul]; nlinarith only [h2m]
          | succ r =>
            have hle : ((r + 1 : ℕ) : ℝ) ≤ ((max d 2 : ℕ) : ℝ) := by exact_mod_cast hlm
            have h1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos r)
            nlinarith only [hle, h1]
        have hlog_nn : 0 ≤ Real.log (Fintype.card Ω : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := Ω))
        have hnum_le : 3 * (l : ℝ) * ((l : ℝ) - 1) * Real.log (Fintype.card Ω : ℝ) ≤
            3 * ((max d 2 : ℕ) : ℝ) * (((max d 2 : ℕ) : ℝ) - 1) *
              Real.log (Fintype.card Ω : ℝ) := by
          calc 3 * (l : ℝ) * ((l : ℝ) - 1) * Real.log (Fintype.card Ω : ℝ)
              = 3 * ((l : ℝ) * ((l : ℝ) - 1)) * Real.log (Fintype.card Ω : ℝ) := by ring
            _ ≤ 3 * (((max d 2 : ℕ) : ℝ) * (((max d 2 : ℕ) : ℝ) - 1)) *
                  Real.log (Fintype.card Ω : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) hlog_nn
            _ = _ := by ring
        refine add_le_add
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hnum_le (by positivity)))
          (div_le_div_of_nonneg_right hprod_le (by positivity))
      have hsum_pin : ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
            ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) l ∂P ≤ pinErr n := by
        calc _ ≤ ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * pinErr n :=
              Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
                (hpin_l l
                  (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) (le_max_left d 2)))
                (by unfold binomPMF; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                  (pow_nonneg hθ0.le _)) (pow_nonneg (sub_nonneg.mpr hθ1.le) _))
          _ = pinErr n := by rw [← Finset.sum_mul, sum_binomPMF_eq_one, one_mul]
      have hpin_2 : ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2 ∂P ≤ pinErr n :=
        hpin_l 2 (le_max_right d 2)
      have hε_eq : (1 + (d : ℝ)) * ε₁ = ε / 6 := by
        dsimp only [ε₁]; field_simp [show (1 + (d : ℝ)) ≠ 0 by positivity]
      have hiid_eq : (2 * B_v * (d : ℝ) ^ 2 + 4 * (d : ℝ) * B_e) / (θ₀ * ((d * n : ℕ) : ℝ)) =
          C_iid / (n : ℝ) := by dsimp only [C_iid]; rw [Nat.cast_mul]; ring
      have hpin_comb : (2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d) *
            (∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
              ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) l ∂P) +
          (2 * (d : ℝ) * K_lip * Mmax * (2 / θ₀) ^ 2) *
            ∫ x, avgKPointTV (pinnedGibbsProb bk x.1.1 t x.1.2 x.2) 2 ∂P ≤
          C_pin * pinErr n := by
        have h1 := mul_le_mul_of_nonneg_left hsum_pin
          (by positivity : 0 ≤ 2 * K_lip * Mmax ^ d * (2 / θ₀) ^ d)
        have h2 := mul_le_mul_of_nonneg_left hpin_2
          (by positivity : 0 ≤ 2 * (d : ℝ) * K_lip * Mmax * (2 / θ₀) ^ 2)
        dsimp only [C_pin]; linarith only [h1, h2]
      linarith only [hcmp, hH_int, hε_eq, hiid_eq, hpin_comb]
    have hpmf_s_nn : ∀ j, 0 ≤ binomPMF (d * n) (θ / 2) j := fun j => by
      unfold binomPMF
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hθ0]) _))
        (pow_nonneg (by linarith only [hθ1]) _)
    have hsum_w_le1 : ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j ≤ 1 := by
      rw [← sum_binomPMF_eq_one (d * n) (θ / 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun j _ _ => hpmf_s_nn j
    have hM_rhs_nn : 0 ≤ maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε / 3 +
        (C_iid / (n : ℝ) + C_pin * pinErr n +
          C_bary * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) := by
      have h1 := maxRevealedBethe_nonneg hk d s
      have h2 : 0 ≤ 1 - θ ^ d := sub_nonneg.mpr (pow_le_one₀ hθ0.le hθ1.le)
      have h3 : 0 ≤ M_B := by dsimp only [M_B]; positivity
      have h4 : 0 ≤ pinErr n := by
        dsimp only [pinErr]
        have h2m : (2 : ℝ) ≤ ((max d 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right d 2
        have : 0 ≤ ((max d 2 : ℕ) : ℝ) * (((max d 2 : ℕ) : ℝ) - 1) := by nlinarith only [h2m]
        positivity
      have h5 : 0 ≤ C_iid / (n : ℝ) := by dsimp only [C_iid, B_v, B_e]; positivity
      have h6 : 0 ≤ C_pin * pinErr n := mul_nonneg (by dsimp only [C_pin]; positivity) h4
      have h7 : 0 ≤ C_bary * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
        dsimp only [C_bary]; positivity
      linarith only [h1, mul_nonneg h2 h3, hε, h5, h6, h7]
    have hsum_j : ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
          ((∑ l ∈ Finset.range (d + 1), binomPMF d θ l * vertexIncTerm d n j bk t s l) -
            (θ * (d : ℝ) / 2) * edgeIncTerm d n j bk t s) ≤
        maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε / 3 +
          (C_iid / (n : ℝ) + C_pin * pinErr n +
            C_bary * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) := by
      calc _ ≤ ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j *
              (maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε / 3 +
                (C_iid / (n : ℝ) + C_pin * pinErr n +
                  C_bary * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)))) :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm_j j hj) (hpmf_s_nn j)
        _ = (∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j) * _ := by
            rw [Finset.sum_mul]
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsum_w_le1 hM_rhs_nn
        _ = _ := one_mul _
    have hsm_err := hn₅ n hn_n5
    linarith only [hsm_bd, hsum_j, hsm_err]
  have htele : ∀ k : ℕ, smoothedFreeEnergy d (N₁ + k) bk t s θ ≤
      smoothedFreeEnergy d N₁ bk t s θ +
        (k : ℝ) * (maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + 2 * ε / 3) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hstep_n (N₁ + k) (by omega)
      rw [show N₁ + (k + 1) = (N₁ + k) + 1 by omega, Nat.cast_add, Nat.cast_one]
      linarith only [ih, h1]
  let N₂ : ℕ := max (max N₁ 4) (Nat.ceil (|smoothedFreeEnergy d N₁ bk t s θ| / (ε / 3)) + 1)
  refine ⟨N₂, by omega, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfn := htele (n - N₁)
  rw [show N₁ + (n - N₁) = n by omega] at hfn
  have hM_nn : 0 ≤ maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + 2 * ε / 3 := by
    have h1 := maxRevealedBethe_nonneg hk d s
    have h2 : 0 ≤ 1 - θ ^ d := sub_nonneg.mpr (pow_le_one₀ hθ0.le hθ1.le)
    have h3 : 0 ≤ M_B := by dsimp only [M_B]; positivity
    linarith only [h1, mul_nonneg h2 h3, hε]
  have hk_le : ((n - N₁ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n N₁
  have hf_le : smoothedFreeEnergy d n bk t s θ ≤
      |smoothedFreeEnergy d N₁ bk t s θ| +
        (n : ℝ) * (maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + 2 * ε / 3) := by
    have h1 := le_abs_self (smoothedFreeEnergy d N₁ bk t s θ)
    have h2 := mul_le_mul_of_nonneg_right hk_le hM_nn
    linarith only [hfn, h1, h2]
  have hinit_le : |smoothedFreeEnergy d N₁ bk t s θ| / (n : ℝ) ≤ ε / 3 := by
    have hceil : |smoothedFreeEnergy d N₁ bk t s θ| / (ε / 3) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (|smoothedFreeEnergy d N₁ bk t s θ| / (ε / 3)) ≤ n))
    rw [div_le_iff₀ hn_pos]
    have h1 := (div_le_iff₀ (by positivity : 0 < ε / 3)).mp hceil
    linarith only [h1]
  calc smoothedFreeEnergy d n bk t s θ / (n : ℝ)
      ≤ (|smoothedFreeEnergy d N₁ bk t s θ| +
          (n : ℝ) * (maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + 2 * ε / 3)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hf_le hn_pos.le
    _ = |smoothedFreeEnergy d N₁ bk t s θ| / (n : ℝ) +
          (maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + 2 * ε / 3) := by
        rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
    _ ≤ maxRevealedBethe bk d t s + (1 - θ ^ d) * M_B + ε := by linarith only [hinit_le]

end Step3CavityUpperBound

/-! ### 4. Step 4: Completing the Pairing, Sending `θ ↑ 1`, and Extending to `s ∈ [0, 1]` -/

section Step4CompletePairingAndLimit

private lemma maxRevealedBethe_lip {Ω : Type*} [Fintype Ω] {bk : BetheKernel Ω} {d : ℕ} {t : ℝ}
    (hk : SafeBetheKernel bk t) {s₁ s₂ : ℝ} :
    |maxRevealedBethe bk d t s₁ - maxRevealedBethe bk d t s₂| ≤
      (d : ℝ) * (1 + kernelMax bk t) ^ 2 * |s₁ - s₂| := by
  let Mmax := kernelMax bk t
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  let π₀ : Simplex Ω := ⟨fun a => (bk.π (t : ℂ) a).re, hk.π_nonneg, hk.π_sum⟩
  let Pπ := CavityMessageDist (fun a => (bk.π (t : ℂ) a).re)
  have hpin_bd : ∀ ν : ProbabilityMeasure (Simplex Ω),
      0 ≤ bethePinningTerm bk t ν ∧ bethePinningTerm bk t ν ≤ (1 + Mmax) ^ 2 := fun ν =>
    ⟨integral_nonneg fun μ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (hk.π_nonneg a) (sq_nonneg _), by
      unfold bethePinningTerm
      calc ∫ μ : Simplex Ω, _ ∂(ν : Measure (Simplex Ω))
          ≤ ∫ _μ : Simplex Ω, (1 + Mmax) ^ 2 ∂(ν : Measure (Simplex Ω)) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun a _ =>
              mul_nonneg (hk.π_nonneg a) (sq_nonneg _)) (integrable_const _)
              (ae_of_all _ fun μ => by
                calc ∑ a : Ω, (bk.π (t : ℂ) a).re *
                        ((∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b) - 1) ^ 2
                    ≤ ∑ a : Ω, (bk.π (t : ℂ) a).re * (1 + Mmax) ^ 2 :=
                      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by
                        have hnn : 0 ≤ ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b :=
                          Finset.sum_nonneg fun b _ => mul_nonneg (hk.M_nonneg a b) (μ.2.1 b)
                        have hle : ∑ b : Ω, (bk.M (t : ℂ) a b).re * μ.1 b ≤ Mmax := by
                          calc _ ≤ ∑ b : Ω, Mmax * μ.1 b := Finset.sum_le_sum fun b _ =>
                                mul_le_mul_of_nonneg_right (M_re_le_kernelMax hk a b) (μ.2.1 b)
                            _ = Mmax := by rw [← Finset.mul_sum, μ.2.2, mul_one]
                        nlinarith only [hnn, hle, hMmax1]) (hk.π_nonneg a)
                  _ = (1 + Mmax) ^ 2 := by rw [← Finset.sum_mul, hk.π_sum, one_mul])
        _ = (1 + Mmax) ^ 2 := by rw [integral_const, probReal_univ, one_smul]⟩
  have h1way : ∀ u v : ℝ, maxRevealedBethe bk d t u ≤
      maxRevealedBethe bk d t v + (d : ℝ) * (1 + Mmax) ^ 2 * |u - v| := fun u v => by
    have hbdd_v : BddAbove (revealedBetheFunctional bk d t v '' Pπ) :=
      ((isCompact_cavityMessageDist _).image (continuous_revealedBetheFunctional bk d t v)).bddAbove
    refine csSup_le ⟨_, ⟨diracMessageDist π₀, diracMessageDist_mem π₀, rfl⟩⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    have hle_v : revealedBetheFunctional bk d t v ν ≤ maxRevealedBethe bk d t v :=
      le_csSup hbdd_v ⟨ν, hν, rfl⟩
    have hdiff : revealedBetheFunctional bk d t u ν - revealedBetheFunctional bk d t v ν =
        (d : ℝ) * (u - v) * bethePinningTerm bk t ν := by
      unfold revealedBetheFunctional; ring
    have hbd : (d : ℝ) * (u - v) * bethePinningTerm bk t ν ≤
        (d : ℝ) * (1 + Mmax) ^ 2 * |u - v| := by
      calc (d : ℝ) * (u - v) * bethePinningTerm bk t ν
          ≤ (d : ℝ) * |u - v| * (1 + Mmax) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg d))
              (hpin_bd ν).2 (hpin_bd ν).1 (by positivity)
        _ = _ := by ring
    linarith only [hle_v, hdiff, hbd]
  exact abs_le.mpr ⟨by have := h1way s₂ s₁; rw [abs_sub_comm] at this; linarith only [this],
    by have := h1way s₁ s₂; linarith only [this]⟩

private lemma eventually_planted_pinnedFreeEnergy_le_open {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s ε : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 < s) (hs1 : s < 1) (hε : 0 < ε) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even (d * n) →
      (∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
          ∂((plantedMeasure d n bk t).prod (revealMeasure n s))) / (n : ℝ) ≤
        maxRevealedBethe bk d t s + ε := by
  have : Nonempty Ω := hk.nonempty
  let Mmax := kernelMax bk t
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  let M_B : ℝ := (1 + Mmax ^ (2 * d)) + (d : ℝ) * (1 + Mmax ^ 2) + (d : ℝ) * (1 + Mmax) ^ 2
  have hMB_pos : 0 < M_B := by dsimp only [M_B]; positivity
  obtain ⟨B_g, hBg, hg_abs⟩ := abs_gFreeEnergy_le (d := d) hk
  obtain ⟨C₁, C₂, hC1, hC2, n_cmp, _, hcmp_all⟩ :=
    abs_planted_pinnedFreeEnergy_sub_le hd hk (θ₀ := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨_, _, _, _, _, _, n_E3, _, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t
    (θ₀ := (1 / 4 : ℝ)) (by norm_num) hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum
    hk.quad_le_one hk.exists_switch
  let δ_θ : ℝ := min (1 / 4) (ε / (4 * ((d : ℝ) * M_B + C₁ * (d : ℝ) + 1)))
  have hδθ_pos : 0 < δ_θ := lt_min (by norm_num) (by positivity)
  have hδθ_le : δ_θ ≤ 1 / 4 := min_le_left _ _
  let θ : ℝ := 1 - δ_θ
  have hθ_ge : (3 / 4 : ℝ) ≤ θ := by dsimp only [θ]; linarith only [hδθ_le]
  have hθ0 : 0 < θ := by linarith only [hθ_ge]
  have hθ1 : θ < 1 := by dsimp only [θ]; linarith only [hδθ_pos]
  have h1θd : 1 - θ ^ d ≤ (d : ℝ) * (1 - θ) := by
    suffices h : ∀ k : ℕ, 1 - θ ^ k ≤ (k : ℝ) * (1 - θ) from h d
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith only [ih, pow_le_one₀ (n := k) hθ0.le hθ1.le, hθ0, hθ1]
  have hθ_err : (1 - θ ^ d) * M_B + C₁ * (d : ℝ) * (1 - θ) ≤ ε / 4 := by
    have h1 : (1 - θ) * ((d : ℝ) * M_B + C₁ * (d : ℝ) + 1) ≤ ε / 4 := by
      have h2 : δ_θ ≤ ε / (4 * ((d : ℝ) * M_B + C₁ * (d : ℝ) + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      dsimp only [θ]; linarith only [h2]
    have h3 : (1 - θ ^ d) * M_B ≤ (d : ℝ) * (1 - θ) * M_B :=
      mul_le_mul_of_nonneg_right h1θd hMB_pos.le
    nlinarith only [h1, h3, hδθ_pos]
  obtain ⟨N_sm, _, hsm_le⟩ := eventually_smoothedFreeEnergy_div_le hd hk hs0 hs1 hθ0 hθ1
    (ε := ε / 4) (by positivity)
  obtain ⟨n_adm, _, hadm⟩ := binom_window_admissible hd hθ0 hθ1
  obtain ⟨n_gr1, _, hgr1⟩ := exists_sqrt_mul_log_le_mul (ε := (1 / 8 : ℝ)) (by norm_num)
  obtain ⟨n_gr2, _, hgr2⟩ := exists_sqrt_mul_log_le_mul
    (ε := ε / (16 * C₁)) (by positivity)
  let n_exp : ℕ := Nat.ceil (Real.exp (8 * (d : ℝ))) + 4
  let n_tail : ℕ := max (Nat.ceil (16 * B_g / ε) + 4)
    (Nat.ceil ((16 * C₂ / ε) ^ 4) + 4)
  let N₀ : ℕ := max (max N_sm (max n_cmp n_adm))
    (max (max n_E3 n_gr1) (max n_gr2 (max n_exp n_tail)))
  refine ⟨N₀, by omega, fun n hn heven => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have h2half : 2 * (d * n / 2) = d * n := by
    rcases heven with ⟨m, hm⟩; omega
  have hfull_eq : (∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
      ∂((plantedMeasure d n bk t).prod (revealMeasure n s))) =
      gFreeEnergy d n (d * n / 2) bk t s := rfl
  rw [hfull_eq]
  have hθ_full : (1 / 4 : ℝ) ≤ (2 * ((d * n / 2 : ℕ) : ℝ)) / ((d * n : ℕ) : ℝ) := by
    rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2half,
      div_self hdn_pos.ne']; norm_num
  have ha_full : 0 < partialFirstMoment d n (d * n / 2) bk t :=
    (hE3 n (d * n / 2) (by omega) (by omega) hθ_full).1
  have hg_full_bd : |gFreeEnergy d n (d * n / 2) bk t s| ≤ B_g * (n : ℝ) :=
    hg_abs n (d * n / 2) s (by omega) hs0.le hs1.le ha_full
  have hpmf_nn : ∀ j, 0 ≤ binomPMF (d * n) (θ / 2) j := fun j => by
    unfold binomPMF
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith only [hθ0]) _))
      (pow_nonneg (by linarith only [hθ1]) _)
  let Wn := binomWindow n (d * n) θ
  have hcomp_tail : 1 - ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j ≤ 2 / (n : ℝ) ^ 2 := by
    have hsub : Wn ⊆ Finset.range (d * n + 1) := Finset.filter_subset _ _
    rw [← sum_binomPMF_eq_one (d * n) (θ / 2), ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hT_sub : Finset.range (d * n + 1) \ Wn ⊆ (Finset.range (d * n + 1)).filter
        (fun j : ℕ => Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2 ≤
          |(j : ℝ) - ((d * n : ℕ) : ℝ) * (θ / 2)|) := fun j hj => by
      rcases Finset.mem_sdiff.mp hj with ⟨hr, hnot⟩
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      have hgt : Real.sqrt (n : ℝ) * Real.log (n : ℝ) <
          |(j : ℝ) - θ * ((d * n : ℕ) : ℝ) / 2| := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hr, hle⟩)
      have hrad_nn : 0 ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
        mul_nonneg (Real.sqrt_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
      rw [show ((d * n : ℕ) : ℝ) * (θ / 2) = θ * ((d * n : ℕ) : ℝ) / 2 by ring]
      linarith only [hgt, hrad_nn]
    calc ∑ j ∈ Finset.range (d * n + 1) \ Wn, binomPMF (d * n) (θ / 2) j
        ≤ ∑ j ∈ (Finset.range (d * n + 1)).filter (fun j : ℕ =>
            Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2 ≤
              |(j : ℝ) - ((d * n : ℕ) : ℝ) * (θ / 2)|), binomPMF (d * n) (θ / 2) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun j _ _ => hpmf_nn j
      _ ≤ 2 * Real.exp (-2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2) ^ 2 /
            ((d * n : ℕ) : ℝ)) :=
          binom_abs_sub_tail_le (Nat.mul_pos hd (by omega)) (by linarith only [hθ0])
            (by linarith only [hθ1]) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) (by norm_num))
      _ ≤ 2 / (n : ℝ) ^ 2 := exp_neg_half_window_le_inv_sq hd (Nat.mul_pos hd (by omega))
          (by omega) (by omega)
  have hcomp_nn : 0 ≤ 1 - ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j := by
    rw [sub_nonneg, ← sum_binomPMF_eq_one (d * n) (θ / 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hpmf_nn j
  have hj_diff : ∀ j ∈ Wn,
      gFreeEnergy d n (d * n / 2) bk t s - gFreeEnergy d n j bk t s ≤
        C₁ * (n : ℝ) * ((d : ℝ) * (1 - θ) + 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) +
          C₂ * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := fun j hj => by
    have hwin : |(j : ℝ) - θ * ((d * n : ℕ) : ℝ) / 2| ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
      (Finset.mem_filter.mp hj).2
    have hrad1 := hgr1 n (by omega)
    have hdn_ge_n : (n : ℝ) ≤ ((d * n : ℕ) : ℝ) := by
      have : n ≤ d * n := Nat.le_mul_of_pos_left n hd; exact_mod_cast this
    have hj_lo : (1 / 4 : ℝ) ≤ (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) := by
      rw [le_div_iff₀ hdn_pos]
      have h1 := (abs_le.mp hwin).1
      nlinarith only [h1, hθ_ge, hrad1, hdn_ge_n, hdn_pos]
    have h2j_le : 2 * j ≤ d * n := by
      have hA := hadm n (d * n) j 0 (by omega) le_rfl (by omega) hj (by omega)
      omega
    have hcmp := hcmp_all s hs0.le hs1.le n (d * n / 2) j (by omega) (by omega) hθ_full h2j_le hj_lo
    have hdist : |(2 * ((d * n / 2 : ℕ) : ℝ) / (n : ℝ)) - (2 * (j : ℝ) / (n : ℝ))| ≤
        (d : ℝ) * (1 - θ) + 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) := by
      rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2half,
        Nat.cast_mul, mul_div_cancel_right₀ _ hn_pos.ne']
      rw [show (d : ℝ) - 2 * (j : ℝ) / (n : ℝ) =
        (d : ℝ) * (1 - θ) - 2 * ((j : ℝ) - θ * ((d * n : ℕ) : ℝ) / 2) / (n : ℝ) by
        rw [Nat.cast_mul]; field_simp [hn_pos.ne']; ring]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      refine (abs_sub _ _).trans (add_le_add
        (by rw [abs_of_nonneg (by nlinarith only [hθ1, hd_nn])]) ?_)
      rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwin zero_le_two) hn_pos.le
    exact (le_abs_self _).trans (hcmp.trans (add_le_add
      (mul_le_mul_of_nonneg_left hdist (by positivity)) le_rfl))
  -- Split gFreeEnergy(d*n/2) - smoothedFreeEnergy:
  have hdiff_tot : gFreeEnergy d n (d * n / 2) bk t s - smoothedFreeEnergy d n bk t s θ ≤
      (2 / (n : ℝ) ^ 2) * (B_g * (n : ℝ)) +
      C₁ * (n : ℝ) * ((d : ℝ) * (1 - θ) + 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) +
      C₂ * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    have hsplit : gFreeEnergy d n (d * n / 2) bk t s - smoothedFreeEnergy d n bk t s θ =
        (1 - ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j) * gFreeEnergy d n (d * n / 2) bk t s +
        ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j *
          (gFreeEnergy d n (d * n / 2) bk t s - gFreeEnergy d n j bk t s) := by
      unfold smoothedFreeEnergy
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [hsplit]
    have h1 : (1 - ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j) * gFreeEnergy d n (d * n / 2) bk t s ≤
        (2 / (n : ℝ) ^ 2) * (B_g * (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hcomp_nn).trans
        (mul_le_mul hcomp_tail hg_full_bd (abs_nonneg _) (by positivity))
    have hsum_w_le1 : ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j ≤ 1 := by linarith only [hcomp_nn]
    have h2 : ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j *
          (gFreeEnergy d n (d * n / 2) bk t s - gFreeEnergy d n j bk t s) ≤
        C₁ * (n : ℝ) * ((d : ℝ) * (1 - θ) + 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) +
        C₂ * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
      have hrhs_nn : 0 ≤ C₁ * (n : ℝ) * ((d : ℝ) * (1 - θ) +
            2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) +
          C₂ * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
        have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1.le
        have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        positivity
      calc _ ≤ ∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j * _ :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hj_diff j hj) (hpmf_nn j)
        _ = (∑ j ∈ Wn, binomPMF (d * n) (θ / 2) j) * _ := by rw [Finset.sum_mul]
        _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hsum_w_le1 hrhs_nn
        _ = _ := one_mul _
    linarith only [h1, h2]
  have hdiv := div_le_div_of_nonneg_right hdiff_tot hn_pos.le
  rw [sub_div] at hdiv
  have hsm := hsm_le n (by omega)
  have hterm1 : (2 / (n : ℝ) ^ 2) * (B_g * (n : ℝ)) / (n : ℝ) ≤ ε / 8 := by
    have hceil : 16 * B_g / ε ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
      Nat.ceil (16 * B_g / ε) ≤ n))
    have h1 : 16 * B_g ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hceil
    have h2 : (2 / (n : ℝ) ^ 2) * (B_g * (n : ℝ)) / (n : ℝ) = 2 * B_g / (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [h2, div_le_iff₀ (sq_pos_of_pos hn_pos)]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith only [h1, h1n, hBg]
  have hterm2 : C₁ * (n : ℝ) * (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) / (n : ℝ) ≤
      ε / 8 := by
    have hgr := hgr2 n (by omega)
    rw [show C₁ * (n : ℝ) * (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) / (n : ℝ) =
      2 * C₁ * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne'],
      div_le_iff₀ hn_pos]
    have h1 := mul_le_mul_of_nonneg_left hgr (by positivity : 0 ≤ 2 * C₁)
    rw [show 2 * C₁ * (ε / (16 * C₁) * (n : ℝ)) = ε / 8 * (n : ℝ) by
      field_simp [hC1.ne']; ring] at h1
    exact h1
  have hterm3 : C₂ * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) / (n : ℝ) ≤ ε / 4 := by
    rw [show C₂ * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) / (n : ℝ) =
      C₂ * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) by field_simp [hn_pos.ne']]
    have hlog_le : Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 4 / Real.sqrt (n : ℝ) := by
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        linarith only [this]
      have hlog1 : Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt (n : ℝ) := by
        have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * (n : ℝ)) :=
          Real.log_le_log (by positivity) hn1_le
        have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * (n : ℝ)))
        rw [Real.log_sqrt (by positivity)] at h2
        have h3 : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
          rw [Real.sqrt_mul zero_le_two]
          exact mul_le_mul_of_nonneg_right (by
            rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num))
            (Real.sqrt_nonneg _)
        linarith only [h1, h2, h3]
      calc Real.log ((n : ℝ) + 1) / (n : ℝ)
          ≤ (4 * Real.sqrt (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hlog1 hn_pos.le
        _ = 4 / Real.sqrt (n : ℝ) := by
            rw [div_eq_div_iff hn_pos.ne' hsq_pos.ne', mul_assoc, Real.mul_self_sqrt hn_pos.le]
    have hceil : (16 * C₂ / ε) ^ 4 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast
      (by omega : Nat.ceil ((16 * C₂ / ε) ^ 4) ≤ n))
    have hsq1 : (16 * C₂ / ε) ^ 2 ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (16 * C₂ / ε) ^ 2)]
      exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hceil)
    have hsq2 : 16 * C₂ / ε ≤ Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * C₂ / ε)]
      exact Real.sqrt_le_sqrt hsq1
    have h4_pos : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    calc C₂ * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))
        ≤ C₂ * Real.sqrt (4 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le) hC2.le
      _ = C₂ * (2 / Real.sqrt (Real.sqrt (n : ℝ))) := by
          rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      _ ≤ ε / 4 := by
          rw [← mul_div_assoc, div_le_iff₀ h4_pos]
          have h1 : 16 * C₂ ≤ Real.sqrt (Real.sqrt (n : ℝ)) * ε := (div_le_iff₀ hε).mp hsq2
          linarith only [h1, hC2, show ε / 4 * Real.sqrt (Real.sqrt (n : ℝ)) =
            Real.sqrt (Real.sqrt (n : ℝ)) * ε / 4 by ring]
  have hdiv_rew : ((2 / (n : ℝ) ^ 2) * (B_g * (n : ℝ)) +
      C₁ * (n : ℝ) * ((d : ℝ) * (1 - θ) + 2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) +
      C₂ * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ))) / (n : ℝ) =
      (2 / (n : ℝ) ^ 2) * (B_g * (n : ℝ)) / (n : ℝ) +
      C₁ * (d : ℝ) * (1 - θ) +
      C₁ * (n : ℝ) * (2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) / (n : ℝ)) / (n : ℝ) +
      C₂ * (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  linarith only [hdiv, hdiv_rew, hsm, hθ_err, hterm1, hterm2, hterm3]

/-- **Main asymptotic upper bound of Lemma 4.20 (Appendix E.3, Steps 1–4)**:
for any `d ≥ 1`, `SafeBetheKernel bk t`, `s ∈ [0, 1]`, and `ε > 0`, there exists `N ≥ 4` such that
for all `n ≥ N` with `Even (d * n)`,
`n⁻¹ 𝔼_{ℚ_n ⊗ Ber(s)^n}[log 𝒵_G + ℓ_s] ≤ maxRevealedBethe bk d t s + ε`. -/
theorem eventually_planted_pinnedFreeEnergy_le {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s ε : ℝ} (hk : SafeBetheKernel bk t)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even (d * n) →
      (∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
          ∂((plantedMeasure d n bk t).prod (revealMeasure n s))) / (n : ℝ) ≤
        maxRevealedBethe bk d t s + ε := by
  have : Nonempty Ω := hk.nonempty
  let Cπ : ℝ := ∑ a : Ω, (-Real.log ((bk.π (t : ℂ) a).re))
  have hCπ_nn : 0 ≤ Cπ := Finset.sum_nonneg fun a _ =>
    neg_nonneg.mpr (Real.log_nonpos (hk.π_pos a).le (hk.π_le_one a))
  let L_tot : ℝ := Cπ + (d : ℝ) * (1 + kernelMax bk t) ^ 2 + 1
  have hL_pos : 0 < L_tot := by dsimp only [L_tot]; positivity
  let δ : ℝ := min (1 / 4) (ε / (4 * L_tot))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  let s' : ℝ := if s ≤ 1 / 2 then s + δ else s - δ
  have hs'0 : 0 < s' := by
    dsimp only [s']; split_ifs with h
    · linarith only [hs0, hδ_pos]
    · linarith only [h, hδ_le]
  have hs'1 : s' < 1 := by
    dsimp only [s']; split_ifs with h
    · linarith only [h, hδ_le]
    · linarith only [hs1, hδ_pos]
  have hs_diff : |s - s'| = δ := by
    dsimp only [s']; split_ifs
    · rw [show s - (s + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    · rw [show s - (s - δ) = δ by ring, abs_of_pos hδ_pos]
  obtain ⟨N₁, _, hopen⟩ := eventually_planted_pinnedFreeEnergy_le_open hd hk hs'0 hs'1
    (ε := ε / 2) (by positivity)
  obtain ⟨_, _, _, _, _, _, n_E3, _, hE3⟩ := lemma_E3_planted_partial_profiles hd bk t
    (θ₀ := (1 / 2 : ℝ)) (by norm_num) hk.π_pos hk.π_sum hk.M_nonneg hk.P_eq hk.M_row_sum
    hk.quad_le_one hk.exists_switch
  refine ⟨max N₁ (max n_E3 4), by omega, fun n hn heven => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have h2half : 2 * (d * n / 2) = d * n := by rcases heven with ⟨m, hm⟩; omega
  have ha : 0 < partialFirstMoment d n (d * n / 2) bk t :=
    (hE3 n (d * n / 2) (by omega) (by omega) (by
      rw [show 2 * ((d * n / 2 : ℕ) : ℝ) = ((d * n : ℕ) : ℝ) by exact_mod_cast h2half,
        div_self hdn_pos.ne']; norm_num)).1
  have hq_prob : IsProbabilityMeasure (plantedMeasure d n bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have hr_s : IsProbabilityMeasure (revealMeasure n s) :=
    isProbabilityMeasure_revealMeasure n hs0 hs1
  have hr_s' : IsProbabilityMeasure (revealMeasure n s') :=
    isProbabilityMeasure_revealMeasure n hs'0.le hs'1.le
  have hFE_diff : (∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
        ∂((plantedMeasure d n bk t).prod (revealMeasure n s))) -
      (∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
        ∂((plantedMeasure d n bk t).prod (revealMeasure n s'))) =
      (∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2)
        ∂((plantedMeasure d n bk t).prod (revealMeasure n s))) -
      (∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2)
        ∂((plantedMeasure d n bk t).prod (revealMeasure n s'))) := by
    have hsplit : ∀ (u : ℝ), IsProbabilityMeasure (revealMeasure n u) →
        ∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
          ∂((plantedMeasure d n bk t).prod (revealMeasure n u)) =
        (∫ x, pinnedLogLik bk t (x.1.1, x.1.2, x.2)
          ∂((plantedMeasure d n bk t).prod (revealMeasure n u))) +
        ∫ y, Real.log (partialPartitionFn bk y.1 t) ∂plantedMeasure d n bk t := fun u hu => by
      have hpt : ∀ x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool),
          pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) =
            pinnedLogLik bk t (x.1.1, x.1.2, x.2) + Real.log (partialPartitionFn bk x.1.1 t) :=
        fun x => by unfold pinnedLogLik; ring
      simp_rw [hpt]
      have := hu
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        MeasureTheory.integral_prod (fun x : (RegPairing d n × (Fin n → Ω)) × (Fin n → Bool) =>
          Real.log (partialPartitionFn bk x.1.1 t)) Integrable.of_finite]
      simp_rw [integral_const, probReal_univ, one_smul]
    rw [hsplit s hr_s, hsplit s' hr_s']; ring
  have hlip_E : |(∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
        ∂((plantedMeasure d n bk t).prod (revealMeasure n s))) -
      (∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
        ∂((plantedMeasure d n bk t).prod (revealMeasure n s')))| ≤
      δ * (n : ℝ) * Cπ := by
    rw [hFE_diff]
    dsimp only [plantedMeasure]
    by_cases hle : s ≤ s'
    · have h := pinnedLogLik_expectation_mono_and_lip (d := d) (n := n) (j := d * n / 2)
        (by omega) hk ha hs0 hle hs'1.le
      rw [abs_sub_comm, abs_of_nonneg h.1]
      exact h.2.trans_eq (by
        have : s' - s = δ := by rw [← abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm, hs_diff]
        rw [this])
    · push Not at hle
      have h := pinnedLogLik_expectation_mono_and_lip (d := d) (n := n) (j := d * n / 2)
        (by omega) hk ha hs'0.le hle.le hs1
      rw [abs_of_nonneg h.1]
      exact h.2.trans_eq (by
        have : s - s' = δ := by rw [← abs_of_nonneg (sub_nonneg.mpr hle.le), hs_diff]
        rw [this])
  have hlip_div : (∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
        ∂((plantedMeasure d n bk t).prod (revealMeasure n s))) / (n : ℝ) -
      (∫ x, pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2)
        ∂((plantedMeasure d n bk t).prod (revealMeasure n s'))) / (n : ℝ) ≤ δ * Cπ := by
    rw [← sub_div, div_le_iff₀ hn_pos]
    exact (le_abs_self _).trans (hlip_E.trans_eq (by ring))
  have hlip_M : maxRevealedBethe bk d t s' - maxRevealedBethe bk d t s ≤
      (d : ℝ) * (1 + kernelMax bk t) ^ 2 * δ := by
    have h := (abs_le.mp (maxRevealedBethe_lip (d := d) hk (s₁ := s') (s₂ := s))).2
    rwa [abs_sub_comm, hs_diff] at h
  have hδ_err : δ * Cπ + (d : ℝ) * (1 + kernelMax bk t) ^ 2 * δ ≤ ε / 2 := by
    have h1 : δ ≤ ε / (4 * L_tot) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    dsimp only [L_tot] at h1
    have h1' : 4 * (δ * Cπ + (d : ℝ) * (1 + kernelMax bk t) ^ 2 * δ) + 4 * δ ≤ ε := by
      linarith only [h1,
        show δ * (4 * (Cπ + (d : ℝ) * (1 + kernelMax bk t) ^ 2 + 1)) =
          4 * (δ * Cπ + (d : ℝ) * (1 + kernelMax bk t) ^ 2 * δ) + 4 * δ by ring]
    linarith only [h1', hδ_pos, hε]
  have hmain := hopen n (by omega) heven
  linarith only [hmain, hlip_div, hlip_M, hδ_err]

end Step4CompletePairingAndLimit

end Papers.arxiv_2610_40510
