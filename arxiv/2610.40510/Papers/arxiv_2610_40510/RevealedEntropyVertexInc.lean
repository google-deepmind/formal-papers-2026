module

public import Papers.arxiv_2610_40510.RevealedEntropyVertexProb
public import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Revealed Entropy — Vertex-Addition Increment and Binomial Smoothing Tools (Step 2(b))

This file proves Step 2(b) (`vertex_addition_increment`) of Appendix E.3 of
Chen–Wang–Zhang, *Zero-freeness for Random Regular Graphs up to the Replica Symmetry Breaking
Threshold* (arXiv:2610.40510v2), together with the binomial convolution and window-tail
helpers used in Step 2(c):

1. `VertexAdditionIncrement`:
   - `vertex_addition_increment`: uniformly over `s ∈ [0, 1]` and `K ∈ binomWindow n (d * n + d) θ`,
     `0 < a_{n+1, K}`, `0 < a_{n, K}`, `|a_{n+1, K} / a_{n, K} - 1| ≤ C_r * log(n + 1) / n`, and
     `|g_{n+1, K} - g_{n, K} - ∑_l Bin(d, θ)(l) (A_l(n, K-l) - ∑_{i<l} A_e(n, K-l+i))|`
     `≤ C_g * log(n+1)² / √n`.
2. `BinomialSmoothingTools`:
   - `sum_binomPMF_eq_one`, `sum_mul_binomPMF`, `sum_binomPMF_add_conv`,
     `binom_reindex_shift_add_sub`, `exp_neg_half_window_le_inv_sq`.
-/

open scoped BigOperators Finset
open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2610_40510

/-! ### 1. Step 2(b): Vertex-Addition Increment (`g_{n+1, K} - g_{n, K}`) -/

section VertexAdditionIncrement

private lemma one_le_log_add_one {n : ℕ} (hn4 : 4 ≤ n) : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := by
  have hneg1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    rw [show Real.exp (-1) = Real.exp (-1 / 2) * Real.exp (-1 / 2) by
      rw [← Real.exp_add]; norm_num]; nlinarith
  have hexp1 : Real.exp 1 ≤ (n : ℝ) + 1 := by
    have hmul := mul_le_mul_of_nonneg_right hneg1 (Real.exp_pos 1).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    exact (by linarith : Real.exp 1 ≤ 4).trans (by exact_mod_cast (by omega : 4 ≤ n + 1))
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1

private lemma log_add_one_div_le_two_div_sqrt {n : ℕ} (hn4 : 4 ≤ n) :
    Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 2 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq2 : Real.sqrt ((n : ℝ) + 1) - 1 ≤ Real.sqrt (n : ℝ) := by
      have h1 : (Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ (Real.sqrt (n : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt (by linarith), show (Real.sqrt (n : ℝ) + 1) ^ 2 =
          (Real.sqrt (n : ℝ)) ^ 2 + 2 * Real.sqrt (n : ℝ) + 1 by ring,
          Real.sq_sqrt hn_pos.le]
        linarith
      nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1), Real.sqrt_nonneg (n : ℝ)]
    have h3 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 1))
    rw [Real.log_sqrt (by linarith)] at h3; linarith
  calc Real.log ((n : ℝ) + 1) / (n : ℝ)
      ≤ (2 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [Real.mul_self_sqrt hn_pos.le]
        exact div_le_div_of_nonneg_right hlog_le hn_pos.le
    _ = 2 / Real.sqrt (n : ℝ) := by field_simp [hsq_pos.ne']

/-- Loop-free vertex reweighting mean and covariance bounds for a single `(n, j, l)`. -/
private lemma vertex_loopfree_reweight_and_cov {d n j l : ℕ} (hd : 1 ≤ d) (hn4 : 4 ≤ n)
    (hl : l ≤ d) {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t s θ₀ C2 C4 V : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hθ₀ : 0 < θ₀)
    (hV : 0 < V) (ha : 0 < partialFirstMoment d n j bk t)
    (h2j_hi : (2 * (j : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀)
    (hUl : l ≤ d * n - 2 * j) (hU1 : 1 ≤ d * n - 2 * j)
    (hm2 : ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 2
        ∂plantedPartialMeasure d n j bk t ≤ C2 * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
    (hm4 : ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 4
        ∂plantedPartialMeasure d n j bk t ≤ C4 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2)
    (hv : ∫ x, (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s) ^ 2
        ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s)) ≤
        V * (n : ℝ) * Real.log ((n : ℝ) + 1)) :
    let Mmax := kernelMax bk t
    let Cv : ℝ := (d : ℝ) ^ 2 * (1 + 2 * Mmax) ^ d * Mmax ^ 2 / θ₀ ^ 2 +
      2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀
    |∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n j bk t - 1| ≤
      Cv * (C2 + 1) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ∧
    |∫ x, vertexReweightH bk t 0 l x.1 *
        (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s)
        ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))| ≤
      Real.sqrt (2 * Cv ^ 2 * (C4 + 1) * V) *
        (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
  intro Mmax Cv
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hCv_pos : 0 < Cv := by dsimp only [Cv]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := one_le_log_add_one hn4
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le zero_lt_one hlog1
  have hinv_le : 1 / (n : ℝ) ≤ Real.log ((n : ℝ) + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right hlog1 hn_pos.le
  have hprob : IsProbabilityMeasure (plantedPartialMeasure d n j bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha
  have hpt : ∀ y : RegPairing d n × (Fin n → Ω), IsPartialPairingJ y.1 j →
      |vertexReweightH bk t 0 l y - 1| ≤
        Cv * (profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 2 + 1 / (n : ℝ)) :=
    fun y hy => vertex_reweight_profile_bound hd (by omega) hl hk hθ₀ h2j_hi hUl hU1 hy y.2
  have hmean : |∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n j bk t - 1| ≤
      Cv * (C2 + 1) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    have hsub : (∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n j bk t) - 1 =
        ∫ y, (vertexReweightH bk t 0 l y - 1) ∂plantedPartialMeasure d n j bk t := by
      rw [integral_sub Integrable.of_finite (integrable_const 1), integral_const, probReal_univ,
        one_smul]
    rw [hsub]
    refine abs_integral_le_integral_abs.trans ?_
    have hle : ∫ y, |vertexReweightH bk t 0 l y - 1| ∂plantedPartialMeasure d n j bk t ≤
        ∫ y, Cv * (profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 2 +
          1 / (n : ℝ)) ∂plantedPartialMeasure d n j bk t := by
      rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [smul_eq_mul]
      by_cases hy : IsPartialPairingJ y.1 j
      · exact mul_le_mul_of_nonneg_left (hpt y hy) ENNReal.toReal_nonneg
      · have hq0 : (plantedPartialMeasure d n j bk t).real {y} = 0 := by
          rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha,
            cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
          simp [mem_partialPairingFinset, hy]
        simp [hq0]
    refine hle.trans ?_
    rw [integral_const_mul, integral_add Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul]
    calc Cv * ((∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 2
              ∂plantedPartialMeasure d n j bk t) + 1 / (n : ℝ))
        ≤ Cv * (C2 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) + Real.log ((n : ℝ) + 1) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hm2 hinv_le) hCv_pos.le
      _ = Cv * (C2 + 1) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by ring
  have hcov : |∫ x, vertexReweightH bk t 0 l x.1 *
        (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n j bk t s)
        ∂((plantedPartialMeasure d n j bk t).prod (revealMeasure n s))| ≤
      Real.sqrt (2 * Cv ^ 2 * (C4 + 1) * V) *
        (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
    have hcs := plantedPartial_cov_le_of_sq_bound hk hs0 hs1 ha (vertexReweightH bk t 0 l) 1
    have hsq_bd : ∫ y, (vertexReweightH bk t 0 l y - 1) ^ 2 ∂plantedPartialMeasure d n j bk t ≤
        2 * Cv ^ 2 * (C4 + 1) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 := by
      have hle : ∫ y, (vertexReweightH bk t 0 l y - 1) ^ 2 ∂plantedPartialMeasure d n j bk t ≤
          ∫ y, (2 * Cv ^ 2 * (profileL1Dist (profileOf y.1 y.2)
            (profileCenter d n j bk t) ^ 4 + (1 / (n : ℝ)) ^ 2))
            ∂plantedPartialMeasure d n j bk t := by
        rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
        refine Finset.sum_le_sum fun y _ => ?_
        simp only [smul_eq_mul]
        by_cases hy : IsPartialPairingJ y.1 j
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 := hpt y hy
          rw [← sq_abs]
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          nlinarith [sq_nonneg (profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 2 -
            1 / (n : ℝ))]
        · have hq0 : (plantedPartialMeasure d n j bk t).real {y} = 0 := by
            rw [plantedPartialMeasure_real_singleton hk.π_nonneg hk.M_nonneg ha,
              cmPartialMeasure, Measure.real, Finset.uniformOn_coe_finset_apply_singleton]
            simp [mem_partialPairingFinset, hy]
          simp [hq0]
      refine hle.trans ?_
      rw [integral_const_mul, integral_add Integrable.of_finite (integrable_const _),
        integral_const, probReal_univ, one_smul]
      have hinv2 : (1 / (n : ℝ)) ^ 2 ≤ (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv_le 2
      nlinarith [sq_nonneg Cv]
    have hC4_nn : 0 ≤ C4 := by
      have h1 : 0 ≤ ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n j bk t) ^ 4
          ∂plantedPartialMeasure d n j bk t := integral_nonneg fun _ => by positivity
      have h2 : 0 < (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 := by positivity
      nlinarith
    refine hcs.trans ?_
    calc _ ≤ Real.sqrt (2 * Cv ^ 2 * (C4 + 1) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2) *
            Real.sqrt (V * (n : ℝ) * Real.log ((n : ℝ) + 1)) :=
          mul_le_mul (Real.sqrt_le_sqrt hsq_bd) (Real.sqrt_le_sqrt hv)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * Cv ^ 2 * (C4 + 1) * V) *
            (Real.log ((n : ℝ) + 1) * Real.sqrt (Real.log ((n : ℝ) + 1)) / Real.sqrt (n : ℝ)) := by
          have hA : Real.sqrt (2 * Cv ^ 2 * (C4 + 1) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2) =
              Real.sqrt (2 * Cv ^ 2 * (C4 + 1)) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          have hB : Real.sqrt (V * (n : ℝ) * Real.log ((n : ℝ) + 1)) =
              Real.sqrt V * Real.sqrt (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hV.le]
          have hC : Real.sqrt (2 * Cv ^ 2 * (C4 + 1) * V) =
              Real.sqrt (2 * Cv ^ 2 * (C4 + 1)) * Real.sqrt V :=
            Real.sqrt_mul (by positivity) V
          have hdiv : Real.log ((n : ℝ) + 1) / (n : ℝ) * Real.sqrt (n : ℝ) =
              Real.log ((n : ℝ) + 1) / Real.sqrt (n : ℝ) := by
            calc _ = Real.log ((n : ℝ) + 1) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                    Real.sqrt (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
              _ = _ := by field_simp [hsq_pos.ne']
          rw [hA, hB, hC]
          calc Real.sqrt (2 * Cv ^ 2 * (C4 + 1)) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) *
                  (Real.sqrt V * Real.sqrt (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1)))
              = Real.sqrt (2 * Cv ^ 2 * (C4 + 1)) * Real.sqrt V *
                  ((Real.log ((n : ℝ) + 1) / (n : ℝ) * Real.sqrt (n : ℝ)) *
                    Real.sqrt (Real.log ((n : ℝ) + 1))) := by ring
            _ = _ := by rw [hdiv]; ring
      _ ≤ Real.sqrt (2 * Cv ^ 2 * (C4 + 1) * V) *
            (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hsq_pos.le)
            (Real.sqrt_nonneg _)
          have hsq_le_log : Real.sqrt (Real.log ((n : ℝ) + 1)) ≤ Real.log ((n : ℝ) + 1) := by
            calc Real.sqrt (Real.log ((n : ℝ) + 1))
                ≤ Real.sqrt (Real.log ((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
              _ = Real.log ((n : ℝ) + 1) := Real.sqrt_sq hlog_pos.le
          nlinarith
  exact ⟨hmean, hcov⟩

/-- Self-loop (`k ≥ 1`) free-energy contribution bound for a single `(k, l)`. -/
private lemma vertex_loop_term_bound {d n K k l : ℕ} (hd : 1 ≤ d) (hn4 : 4 ≤ n) (hk1 : 1 ≤ k)
    (h2kl : 2 * k + l ≤ d) (hklK : k + l ≤ K) (h2K : 2 * K ≤ d * n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s V C_ge : ℝ} (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hV : 0 < V) (hC_ge : 0 < C_ge) (ha_b : 0 < partialFirstMoment d n (K - k - l) bk t)
    (hlogn_le1 : Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hr_le2 : |partialFirstMoment d n (K - k - l) bk t / partialFirstMoment d n K bk t| ≤ 2)
    (hv : ∫ x, (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
          gFreeEnergy d n (K - k - l) bk t s) ^ 2
        ∂((plantedPartialMeasure d n (K - k - l) bk t).prod (revealMeasure n s)) ≤
        V * (n : ℝ) * Real.log ((n : ℝ) + 1))
    (htele : |(gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s) +
        ∑ i ∈ Finset.range (k + l), edgeIncTerm d n (K - k - l + i) bk t s| ≤
        ((k + l : ℕ) : ℝ) * (C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))))
    (hsum_Ae : |∑ i ∈ Finset.range (k + l), edgeIncTerm d n (K - k - l + i) bk t s| ≤
        (d : ℝ) * (1 + (kernelMax bk t) ^ 2)) :
    let Mmax := kernelMax bk t
    let Cloop : ℝ := (d.factorial : ℝ) * (2 * (d : ℝ)) ^ d
    |vertexPairProb d n K k l *
      (partialFirstMoment d n (K - k - l) bk t / partialFirstMoment d n K bk t) *
      ((∫ x, vertexReweightH bk t k l x.1 *
          (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n (K - k - l) bk t s)
          ∂((plantedPartialMeasure d n (K - k - l) bk t).prod (revealMeasure n s))) +
        (∫ y, vertexReweightH bk t k l y ∂plantedPartialMeasure d n (K - k - l) bk t) *
          (gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s) +
        vertexIncTermGen d n (K - k - l) k l bk t s)| ≤
      (Cloop * 2 * (Mmax ^ d * Real.sqrt V +
        Mmax ^ d * ((d : ℝ) * ((1 + Mmax ^ 2) + C_ge)) + (1 + Mmax ^ (2 * d)))) *
        (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
  intro Mmax Cloop
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := one_le_log_add_one hn4
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le zero_lt_one hlog1
  have hq_nn : 0 ≤ vertexPairProb d n K k l := by unfold vertexPairProb; positivity
  have hq_le : vertexPairProb d n K k l ≤ Cloop / (n : ℝ) :=
    vertexPairProb_loop_le hd (by omega) hk1 h2kl hklK h2K
  have : IsProbabilityMeasure (plantedPartialMeasure d n (K - k - l) bk t) :=
    isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg ha_b
  have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) := by
    have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    nlinarith
  have hcov_bd : |∫ x, vertexReweightH bk t k l x.1 *
      (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n (K - k - l) bk t s)
      ∂((plantedPartialMeasure d n (K - k - l) bk t).prod (revealMeasure n s))| ≤
      (Mmax ^ d * Real.sqrt V) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
    have hcs := plantedPartial_cov_le_of_sq_bound hk hs0 hs1 ha_b (vertexReweightH bk t k l) 0
    have hsq_le : ∫ y, (vertexReweightH bk t k l y - 0) ^ 2
        ∂plantedPartialMeasure d n (K - k - l) bk t ≤ (Mmax ^ d) ^ 2 := by
      calc _ ≤ ∫ _y, (Mmax ^ d) ^ 2 ∂plantedPartialMeasure d n (K - k - l) bk t :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun y => by
                dsimp only; rw [sub_zero]
                have hy := vertexReweightH_nonneg_and_le hk (k := k) (l := l) y
                exact pow_le_pow_left₀ hy.1
                  (hy.2.trans (pow_le_pow_right₀ hMmax1 (by omega))) 2)
        _ = (Mmax ^ d) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    refine hcs.trans ?_
    calc _ ≤ Real.sqrt ((Mmax ^ d) ^ 2) * Real.sqrt (V * (n : ℝ) * Real.log ((n : ℝ) + 1)) :=
          mul_le_mul (Real.sqrt_le_sqrt hsq_le) (Real.sqrt_le_sqrt hv)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Mmax ^ d * Real.sqrt V) * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log ((n : ℝ) + 1))) := by
          rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hV.le]
          ring
      _ ≤ (Mmax ^ d * Real.sqrt V) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hsq_pos.le) (by positivity)
          calc Real.sqrt (Real.log ((n : ℝ) + 1))
              ≤ Real.sqrt (Real.log ((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = Real.log ((n : ℝ) + 1) := Real.sqrt_sq hlog_pos.le
  have hH_le : |∫ y, vertexReweightH bk t k l y ∂plantedPartialMeasure d n (K - k - l) bk t| ≤
      Mmax ^ d := by
    rw [abs_of_nonneg (integral_nonneg fun y => (vertexReweightH_nonneg_and_le hk y).1)]
    calc _ ≤ ∫ _y, Mmax ^ d ∂plantedPartialMeasure d n (K - k - l) bk t :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
            (vertexReweightH_nonneg_and_le hk y).1) (integrable_const _)
            (Filter.Eventually.of_forall fun y =>
              (vertexReweightH_nonneg_and_le hk y).2.trans (pow_le_pow_right₀ hMmax1 (by omega)))
      _ = Mmax ^ d := by rw [integral_const, probReal_univ, one_smul]
  have hdg_bd : |gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s| ≤
      (d : ℝ) * ((1 + Mmax ^ 2) + C_ge) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
    have hrate_le_sq : Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) ≤
        Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) := by
      have h2 : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) := (div_le_one hn_pos).mp hlogn_le1
      rw [div_le_iff₀ hsq_pos]
      calc Real.log ((n : ℝ) + 1) ^ 2 = Real.log ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) := sq _
        _ ≤ (n : ℝ) * Real.log ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right h2 hlog_pos.le
        _ = Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1) * Real.sqrt (n : ℝ) := by
            rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le]
    have htri : |gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s| ≤
        |(gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s) +
          ∑ i ∈ Finset.range (k + l), edgeIncTerm d n (K - k - l + i) bk t s| +
        |∑ i ∈ Finset.range (k + l), edgeIncTerm d n (K - k - l + i) bk t s| := by
      simpa using abs_sub ((gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s) +
        ∑ i ∈ Finset.range (k + l), edgeIncTerm d n (K - k - l + i) bk t s)
        (∑ i ∈ Finset.range (k + l), edgeIncTerm d n (K - k - l + i) bk t s)
    have htele' : ((k + l : ℕ) : ℝ) *
        (C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))) ≤
        (d : ℝ) * C_ge * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : k + l ≤ d)) hC_ge.le) hrate_le_sq
        (by positivity) (by positivity)
    have : 0 ≤ (d : ℝ) * (1 + Mmax ^ 2) := by positivity
    nlinarith
  have hAb_bd : |vertexIncTermGen d n (K - k - l) k l bk t s| ≤
      (1 + Mmax ^ (2 * d)) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
    have h1 : |vertexIncTermGen d n (K - k - l) k l bk t s| ≤ 1 + Mmax ^ (2 * d) :=
      (abs_vertexIncTermGen_le hk hs0 hs1 ha_b).trans
        (add_le_add le_rfl (pow_le_pow_right₀ hMmax1 (by omega)))
    have : 0 ≤ 1 + Mmax ^ (2 * d) := by positivity
    nlinarith
  have hsum3 : |(∫ x, vertexReweightH bk t k l x.1 *
          (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n (K - k - l) bk t s)
          ∂((plantedPartialMeasure d n (K - k - l) bk t).prod (revealMeasure n s))) +
        (∫ y, vertexReweightH bk t k l y ∂plantedPartialMeasure d n (K - k - l) bk t) *
          (gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s) +
        vertexIncTermGen d n (K - k - l) k l bk t s| ≤
      (Mmax ^ d * Real.sqrt V + Mmax ^ d * ((d : ℝ) * ((1 + Mmax ^ 2) + C_ge)) +
        (1 + Mmax ^ (2 * d))) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
    have htri : |(∫ x, vertexReweightH bk t k l x.1 *
            (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n (K - k - l) bk t s)
            ∂((plantedPartialMeasure d n (K - k - l) bk t).prod (revealMeasure n s))) +
          (∫ y, vertexReweightH bk t k l y ∂plantedPartialMeasure d n (K - k - l) bk t) *
            (gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s) +
          vertexIncTermGen d n (K - k - l) k l bk t s| ≤
        |∫ x, vertexReweightH bk t k l x.1 *
            (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n (K - k - l) bk t s)
            ∂((plantedPartialMeasure d n (K - k - l) bk t).prod (revealMeasure n s))| +
        |(∫ y, vertexReweightH bk t k l y ∂plantedPartialMeasure d n (K - k - l) bk t) *
            (gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s)| +
        |vertexIncTermGen d n (K - k - l) k l bk t s| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hmid_bd : |(∫ y, vertexReweightH bk t k l y ∂plantedPartialMeasure d n (K - k - l) bk t) *
          (gFreeEnergy d n (K - k - l) bk t s - gFreeEnergy d n K bk t s)| ≤
        Mmax ^ d * ((d : ℝ) * ((1 + Mmax ^ 2) + C_ge)) *
          (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) := by
      rw [abs_mul]
      exact (mul_le_mul hH_le hdg_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
    linarith
  have hrat_conv : (1 / (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) ≤
      Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
    have heq : (1 / (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) =
        Real.log ((n : ℝ) + 1) / Real.sqrt (n : ℝ) := by
      calc _ = (1 / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) *
              (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1)) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = _ := by field_simp [hsq_pos.ne']
    rw [heq]; exact div_le_div_of_nonneg_right (by nlinarith) hsq_pos.le
  rw [abs_mul, abs_mul, abs_of_nonneg hq_nn]
  calc _ ≤ (Cloop / (n : ℝ)) * 2 *
          ((Mmax ^ d * Real.sqrt V + Mmax ^ d * ((d : ℝ) * ((1 + Mmax ^ 2) + C_ge)) +
            (1 + Mmax ^ (2 * d))) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1))) :=
        mul_le_mul (mul_le_mul hq_le hr_le2 (abs_nonneg _) (by positivity)) hsum3
          (abs_nonneg _) (by positivity)
    _ = (Cloop * 2 * (Mmax ^ d * Real.sqrt V + Mmax ^ d * ((d : ℝ) * ((1 + Mmax ^ 2) + C_ge)) +
          (1 + Mmax ^ (2 * d)))) * ((1 / (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.log ((n : ℝ) + 1))) :=
        by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrat_conv (by positivity)

private lemma vertex_ratio_bound {d n K : ℕ} (hd : 1 ≤ d) (hn4 : 4 ≤ n)
    (hKd : d ≤ K) (h2K_le : 2 * K ≤ d * n)
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t Ce_ratio C_H0 : ℝ}
    (hk : SafeBetheKernel bk t) (hCe_nn : 0 ≤ Ce_ratio) (hCH_nn : 0 ≤ C_H0)
    (hCe_le1 : Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1)
    (ha_K : 0 < partialFirstMoment d n K bk t)
    (ha_old : ∀ b ∈ validPairs d, 0 < partialFirstMoment d n (K - b.1 - b.2) bk t)
    (hratio_b : ∀ b ∈ validPairs d,
      |partialFirstMoment d n (K - b.1 - b.2) bk t / partialFirstMoment d n K bk t - 1| ≤
        Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
    (hH0_mean : ∀ l ≤ d,
      |∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n (K - l) bk t - 1| ≤
        C_H0 * (Real.log ((n : ℝ) + 1) / (n : ℝ))) :
    |partialFirstMoment d (n + 1) K bk t / partialFirstMoment d n K bk t - 1| ≤
      (2 * (Ce_ratio + C_H0) +
        (#(validPairs d) : ℝ) * ((d.factorial : ℝ) * (2 * (d : ℝ)) ^ d) *
          (2 * kernelMax bk t ^ d + 1)) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
  let Mmax : ℝ := kernelMax bk t
  let Cloop : ℝ := (d.factorial : ℝ) * (2 * (d : ℝ)) ^ d
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := one_le_log_add_one hn4
  have hinv_le_logn : 1 / (n : ℝ) ≤ Real.log ((n : ℝ) + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right hlog1 hn_pos.le
  have hdiv : partialFirstMoment d (n + 1) K bk t / partialFirstMoment d n K bk t - 1 =
      ∑ b ∈ validPairs d, vertexPairProb d n K b.1 b.2 *
        ((partialFirstMoment d n (K - b.1 - b.2) bk t / partialFirstMoment d n K bk t) *
          (∫ y, vertexReweightH bk t b.1 b.2 y ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t) -
          1) := by
    conv_lhs =>
      rw [vertex_firstMoment_decomp hk hKd h2K_le ha_old, Finset.sum_div,
        ← sum_vertexPairProb_eq_one hKd h2K_le, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by field_simp [ha_K.ne']
  rw [hdiv]
  have hterm : ∀ b ∈ validPairs d,
      |vertexPairProb d n K b.1 b.2 *
        ((partialFirstMoment d n (K - b.1 - b.2) bk t / partialFirstMoment d n K bk t) *
          (∫ y, vertexReweightH bk t b.1 b.2 y
            ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t) - 1)| ≤
      if b.1 = 0 then
        vertexPairProb d n K b.1 b.2 *
          (2 * (Ce_ratio + C_H0) * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
      else (Cloop * (2 * Mmax ^ d + 1)) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    intro b hb
    have h2kl : 2 * b.1 + b.2 ≤ d := (Finset.mem_filter.mp hb).2
    have hq_nn : 0 ≤ vertexPairProb d n K b.1 b.2 := by unfold vertexPairProb; positivity
    have hr := hratio_b b hb
    have hr_le2 : |partialFirstMoment d n (K - b.1 - b.2) bk t /
        partialFirstMoment d n K bk t| ≤ 2 := by
      have := abs_le.mp (hr.trans hCe_le1); exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_nonneg hq_nn]
    split_ifs with hk0
    · rcases b with ⟨k, l⟩; dsimp only at hk0 ⊢; subst hk0
      simp only [Nat.sub_zero] at hr hr_le2 ⊢
      have hH := hH0_mean l (by omega)
      refine mul_le_mul_of_nonneg_left ?_ hq_nn
      rw [show (partialFirstMoment d n (K - l) bk t / partialFirstMoment d n K bk t) *
            (∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n (K - l) bk t) - 1 =
          (partialFirstMoment d n (K - l) bk t / partialFirstMoment d n K bk t) *
            (∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n (K - l) bk t - 1) +
            (partialFirstMoment d n (K - l) bk t / partialFirstMoment d n K bk t - 1) by ring]
      calc _ ≤ |partialFirstMoment d n (K - l) bk t / partialFirstMoment d n K bk t| *
              |∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n (K - l) bk t - 1| +
              |partialFirstMoment d n (K - l) bk t / partialFirstMoment d n K bk t - 1| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul])
        _ ≤ 2 * (C_H0 * (Real.log ((n : ℝ) + 1) / (n : ℝ))) +
              Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)) :=
            add_le_add (mul_le_mul hr_le2 hH (abs_nonneg _) zero_le_two) hr
        _ ≤ 2 * (Ce_ratio + C_H0) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
            have : 0 ≤ Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by positivity
            linarith
    · have hq_le : vertexPairProb d n K b.1 b.2 ≤ Cloop * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
        calc vertexPairProb d n K b.1 b.2 ≤ Cloop / (n : ℝ) :=
              vertexPairProb_loop_le hd (by omega) (by omega) h2kl (by omega) h2K_le
          _ = Cloop * (1 / (n : ℝ)) := by rw [div_eq_mul_one_div]
          _ ≤ Cloop * (Real.log ((n : ℝ) + 1) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_le_logn (by dsimp only [Cloop]; positivity)
      have : IsProbabilityMeasure (plantedPartialMeasure d n (K - b.1 - b.2) bk t) :=
        isProbabilityMeasure_plantedPartialMeasure hk.π_nonneg hk.M_nonneg (ha_old b hb)
      have hH_le : |∫ y, vertexReweightH bk t b.1 b.2 y
          ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t| ≤ Mmax ^ d := by
        rw [abs_of_nonneg (integral_nonneg fun y => (vertexReweightH_nonneg_and_le hk y).1)]
        calc _ ≤ ∫ _y, Mmax ^ d ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
                (vertexReweightH_nonneg_and_le hk y).1) (integrable_const _)
                (Filter.Eventually.of_forall fun y =>
                  (vertexReweightH_nonneg_and_le hk y).2.trans
                    (pow_le_pow_right₀ hMmax1 (by omega)))
          _ = Mmax ^ d := by rw [integral_const, probReal_univ, one_smul]
      have hbd : |(partialFirstMoment d n (K - b.1 - b.2) bk t /
          partialFirstMoment d n K bk t) * (∫ y, vertexReweightH bk t b.1 b.2 y
            ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t) - 1| ≤ 2 * Mmax ^ d + 1 := by
        calc _ ≤ |(partialFirstMoment d n (K - b.1 - b.2) bk t / partialFirstMoment d n K bk t) *
              (∫ y, vertexReweightH bk t b.1 b.2 y
                ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t)| + 1 :=
              (abs_sub _ (1 : ℝ)).trans_eq (by rw [abs_one])
          _ = |partialFirstMoment d n (K - b.1 - b.2) bk t / partialFirstMoment d n K bk t| *
              |∫ y, vertexReweightH bk t b.1 b.2 y
                ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t| + 1 := by rw [abs_mul]
          _ ≤ 2 * Mmax ^ d + 1 := add_le_add
              (mul_le_mul hr_le2 hH_le (abs_nonneg _) zero_le_two) le_rfl
      calc _ ≤ (Cloop * (Real.log ((n : ℝ) + 1) / (n : ℝ))) * (2 * Mmax ^ d + 1) :=
            mul_le_mul hq_le hbd (abs_nonneg _) (by positivity)
        _ = (Cloop * (2 * Mmax ^ d + 1)) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  have hsum_le : ∑ b ∈ validPairs d, (if b.1 = 0 then
          vertexPairProb d n K b.1 b.2 *
            (2 * (Ce_ratio + C_H0) * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
        else (Cloop * (2 * Mmax ^ d + 1)) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) ≤
      (∑ b ∈ validPairs d, vertexPairProb d n K b.1 b.2 *
          (2 * (Ce_ratio + C_H0) * (Real.log ((n : ℝ) + 1) / (n : ℝ)))) +
        ∑ _b ∈ validPairs d, (Cloop * (2 * Mmax ^ d + 1)) *
          (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hq_nn : 0 ≤ vertexPairProb d n K b.1 b.2 := by unfold vertexPairProb; positivity
    split_ifs
    · linarith [show 0 ≤ (Cloop * (2 * Mmax ^ d + 1)) *
        (Real.log ((n : ℝ) + 1) / (n : ℝ)) by positivity]
    · linarith [show 0 ≤ vertexPairProb d n K b.1 b.2 *
        (2 * (Ce_ratio + C_H0) * (Real.log ((n : ℝ) + 1) / (n : ℝ))) by positivity]
  refine hsum_le.trans ?_
  rw [← Finset.sum_mul, sum_vertexPairProb_eq_one hKd h2K_le, one_mul, Finset.sum_const,
    nsmul_eq_mul]
  exact le_of_eq (by dsimp only [Cloop, Mmax]; ring)

private lemma vertex_sb_diff_bound {d n K : ℕ} (hd : 1 ≤ d) (hn4 : 4 ≤ n)
    (hKd : d ≤ K) (h2K_le : 2 * K ≤ d * n)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {bk : BetheKernel Ω} {t s V C_ge Ce_ratio C_H0 C_cov0 : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hV : 0 < V) (hC_ge : 0 < C_ge) (hCe_nn : 0 ≤ Ce_ratio) (hCH_nn : 0 ≤ C_H0)
    (hCcov_nn : 0 ≤ C_cov0)
    (hCe_half : Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / 2)
    (hCH_q : C_H0 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / 4)
    (hlogn_le1 : Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 1)
    (ha_new : 0 < partialFirstMoment d (n + 1) K bk t)
    (ha_old : ∀ b ∈ validPairs d, 0 < partialFirstMoment d n (K - b.1 - b.2) bk t)
    (hratio_b : ∀ b ∈ validPairs d,
      |partialFirstMoment d n (K - b.1 - b.2) bk t / partialFirstMoment d n K bk t - 1| ≤
        Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
    (hH0_bd : ∀ l ≤ d,
      |∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n (K - l) bk t - 1| ≤
        C_H0 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ∧
      |∫ x, vertexReweightH bk t 0 l x.1 *
          (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n (K - l) bk t s)
          ∂((plantedPartialMeasure d n (K - l) bk t).prod (revealMeasure n s))| ≤
        C_cov0 * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)))
    (hedge_r : ∀ r : ℕ, K - d ≤ r → r ≤ K →
      0 < partialFirstMoment d n r bk t ∧
        |gFreeEnergy d n (r + 1) bk t s - gFreeEnergy d n r bk t s -
            edgeIncTerm d n r bk t s| ≤
          C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)))
    (hvar_b : ∀ b ∈ validPairs d,
      ∫ x, (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
          gFreeEnergy d n (K - b.1 - b.2) bk t s) ^ 2
        ∂((plantedPartialMeasure d n (K - b.1 - b.2) bk t).prod (revealMeasure n s)) ≤
        V * (n : ℝ) * Real.log ((n : ℝ) + 1)) :
    |(partialFirstMoment d (n + 1) K bk t / partialFirstMoment d n K bk t) *
        (gFreeEnergy d (n + 1) K bk t s - gFreeEnergy d n K bk t s) -
      ∑ l ∈ Finset.range (d + 1), vertexPairProb d n K 0 l *
        (vertexIncTerm d n (K - l) bk t s l -
          ∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s)| ≤
      (2 * C_cov0 + 2 * (d : ℝ) * C_ge +
        2 * (Ce_ratio + C_H0) * (d : ℝ) * (1 + kernelMax bk t ^ 2) +
        (Ce_ratio + C_H0) * (1 + kernelMax bk t ^ (2 * d)) +
        (#(validPairs d) : ℝ) * ((d.factorial : ℝ) * (2 * (d : ℝ)) ^ d) * 2 *
          (kernelMax bk t ^ d * Real.sqrt V +
            kernelMax bk t ^ d * ((d : ℝ) * ((1 + kernelMax bk t ^ 2) + C_ge)) +
            (1 + kernelMax bk t ^ (2 * d)))) *
        (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
  let Mmax : ℝ := kernelMax bk t
  let Cloop : ℝ := (d.factorial : ℝ) * (2 * (d : ℝ)) ^ d
  let B_e : ℝ := 1 + Mmax ^ 2
  let B_v : ℝ := 1 + Mmax ^ (2 * d)
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := one_le_log_add_one hn4
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le zero_lt_one hlog1
  have hlogn_le_rate : Real.log ((n : ℝ) + 1) / (n : ℝ) ≤
      Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
    have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    calc Real.log ((n : ℝ) + 1) / (n : ℝ)
        ≤ Real.log ((n : ℝ) + 1) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_left hlog_pos.le hsq_pos hsq_le_n
      _ ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith) hsq_pos.le
  have hsb_div : (partialFirstMoment d (n + 1) K bk t / partialFirstMoment d n K bk t) *
      (gFreeEnergy d (n + 1) K bk t s - gFreeEnergy d n K bk t s) =
      ∑ b ∈ validPairs d, vertexPairProb d n K b.1 b.2 *
        (partialFirstMoment d n (K - b.1 - b.2) bk t / partialFirstMoment d n K bk t) *
          ((∫ x, vertexReweightH bk t b.1 b.2 x.1 *
              (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
                gFreeEnergy d n (K - b.1 - b.2) bk t s)
              ∂((plantedPartialMeasure d n (K - b.1 - b.2) bk t).prod (revealMeasure n s))) +
            (∫ y, vertexReweightH bk t b.1 b.2 y
              ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t) *
              (gFreeEnergy d n (K - b.1 - b.2) bk t s - gFreeEnergy d n K bk t s) +
            vertexIncTermGen d n (K - b.1 - b.2) b.1 b.2 bk t s) := by
    have h1 := congrArg (fun x => x / partialFirstMoment d n K bk t)
      (vertex_sizebiased_identity hk hs0 hs1 hKd h2K_le ha_new ha_old (s := s))
    rw [mul_div_right_comm, Finset.sum_div] at h1
    rw [h1]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hTQ_vp : ∑ l ∈ Finset.range (d + 1), vertexPairProb d n K 0 l *
        (vertexIncTerm d n (K - l) bk t s l -
          ∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s) =
      ∑ b ∈ validPairs d, if b.1 = 0 then
        vertexPairProb d n K 0 b.2 * (vertexIncTerm d n (K - b.2) bk t s b.2 -
          ∑ i ∈ Finset.range b.2, edgeIncTerm d n (K - b.2 + i) bk t s) else 0 := by
    rw [← Finset.sum_filter]; symm
    exact Finset.sum_bij (fun b _ => b.2)
      (fun b hb => by
        rcases Finset.mem_filter.mp hb with ⟨hvp, _⟩
        have := (Finset.mem_filter.mp hvp).2; exact Finset.mem_range.mpr (by omega))
      (fun b1 hb1 b2 hb2 h => Prod.ext
        ((Finset.mem_filter.mp hb1).2.trans (Finset.mem_filter.mp hb2).2.symm) h)
      (fun l hl => ⟨(0, l), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hl⟩, by
          have := Finset.mem_range.mp hl; omega⟩, rfl⟩, rfl⟩) (fun _ _ => rfl)
  rw [hsb_div, hTQ_vp, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm_g : ∀ b ∈ validPairs d,
      |vertexPairProb d n K b.1 b.2 *
        (partialFirstMoment d n (K - b.1 - b.2) bk t / partialFirstMoment d n K bk t) *
          ((∫ x, vertexReweightH bk t b.1 b.2 x.1 *
              (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) -
                gFreeEnergy d n (K - b.1 - b.2) bk t s)
              ∂((plantedPartialMeasure d n (K - b.1 - b.2) bk t).prod (revealMeasure n s))) +
            (∫ y, vertexReweightH bk t b.1 b.2 y
              ∂plantedPartialMeasure d n (K - b.1 - b.2) bk t) *
              (gFreeEnergy d n (K - b.1 - b.2) bk t s - gFreeEnergy d n K bk t s) +
            vertexIncTermGen d n (K - b.1 - b.2) b.1 b.2 bk t s) -
        (if b.1 = 0 then vertexPairProb d n K 0 b.2 *
          (vertexIncTerm d n (K - b.2) bk t s b.2 -
            ∑ i ∈ Finset.range b.2, edgeIncTerm d n (K - b.2 + i) bk t s) else 0)| ≤
      if b.1 = 0 then
        vertexPairProb d n K b.1 b.2 *
          ((2 * C_cov0 + 2 * (d : ℝ) * C_ge + 2 * (Ce_ratio + C_H0) * (d : ℝ) * B_e +
            (Ce_ratio + C_H0) * B_v) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)))
      else (Cloop * 2 * (Mmax ^ d * Real.sqrt V +
          Mmax ^ d * ((d : ℝ) * (B_e + C_ge)) + B_v)) *
          (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
    intro b hb
    have h2kl : 2 * b.1 + b.2 ≤ d := (Finset.mem_filter.mp hb).2
    have hq_nn : 0 ≤ vertexPairProb d n K b.1 b.2 := by unfold vertexPairProb; positivity
    have hr := hratio_b b hb
    have hr_half : |partialFirstMoment d n (K - b.1 - b.2) bk t /
        partialFirstMoment d n K bk t - 1| ≤ 1 / 2 := hr.trans hCe_half
    have hr_le2 : |partialFirstMoment d n (K - b.1 - b.2) bk t /
        partialFirstMoment d n K bk t| ≤ 2 := by
      have := abs_le.mp hr_half; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have htele : |(gFreeEnergy d n (K - b.1 - b.2) bk t s - gFreeEnergy d n K bk t s) +
        ∑ i ∈ Finset.range (b.1 + b.2), edgeIncTerm d n (K - b.1 - b.2 + i) bk t s| ≤
        ((b.1 + b.2 : ℕ) : ℝ) * (C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))) := by
      have h := gFreeEnergy_telescope_sub (d := d) (n := n) (j := K - b.1 - b.2)
        (m := b.1 + b.2) (bk := bk) (t := t) (s := s)
        (δ := C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)))
        (fun i hi => (hedge_r (K - b.1 - b.2 + i) (by omega) (by omega)).2)
      rwa [show K - b.1 - b.2 + (b.1 + b.2) = K by omega] at h
    have hsum_Ae_bd : |∑ i ∈ Finset.range (b.1 + b.2),
        edgeIncTerm d n (K - b.1 - b.2 + i) bk t s| ≤ (d : ℝ) * B_e := by
      calc _ ≤ ∑ _i ∈ Finset.range (b.1 + b.2), B_e :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => by
              have hi' : i < b.1 + b.2 := Finset.mem_range.mp hi
              exact abs_edgeIncTerm_le hk hs0 hs1
                (hedge_r (K - b.1 - b.2 + i) (by omega) (by omega)).1)
        _ = ((b.1 + b.2 : ℕ) : ℝ) * B_e := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (d : ℝ) * B_e := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : b.1 + b.2 ≤ d)) (by positivity)
    split_ifs with hk0
    · rcases b with ⟨k, l⟩; dsimp only at hk0 h2kl hq_nn hr hr_half hr_le2 htele hsum_Ae_bd ⊢
      subst hk0; simp only [Nat.sub_zero, zero_add] at hr hr_half hr_le2 htele hsum_Ae_bd ⊢
      obtain ⟨hH_mean, hH_cov⟩ := hH0_bd l (by omega)
      change |vertexPairProb d n K 0 l * _ * (_ + _ + vertexIncTerm d n (K - l) bk t s l) - _| ≤ _
      set r0 := partialFirstMoment d n (K - l) bk t / partialFirstMoment d n K bk t
      set m0 := ∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n (K - l) bk t
      set c0 := ∫ x, vertexReweightH bk t 0 l x.1 *
        (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n (K - l) bk t s)
        ∂((plantedPartialMeasure d n (K - l) bk t).prod (revealMeasure n s))
      set dg0 := gFreeEnergy d n (K - l) bk t s - gFreeEnergy d n K bk t s
      set S_e := ∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s
      set A0 := vertexIncTerm d n (K - l) bk t s l
      have hrm_diff : |r0 * m0 - 1| ≤
          2 * (Ce_ratio + C_H0) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
        rw [show r0 * m0 - 1 = r0 * (m0 - 1) + (r0 - 1) by ring]
        calc _ ≤ |r0| * |m0 - 1| + |r0 - 1| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
          _ ≤ 2 * (C_H0 * (Real.log ((n : ℝ) + 1) / (n : ℝ))) +
                Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)) :=
              add_le_add (mul_le_mul hr_le2 hH_mean (abs_nonneg _) zero_le_two) hr
          _ ≤ _ := by
              have : 0 ≤ Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by positivity
              linarith
      have hrm_le2 : |r0 * m0| ≤ 2 := by
        have hm_q : |m0 - 1| ≤ 1 / 4 := hH_mean.trans hCH_q
        have h1' := abs_le.mp hr_half; have h2' := abs_le.mp hm_q
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hA0_bd : |A0| ≤ B_v :=
        ((abs_vertexIncTerm_le hk hs0 hs1 (hedge_r (K - l) (by omega) (by omega)).1).trans_eq
          (by rw [← pow_mul, mul_comm])).trans
          (add_le_add le_rfl (pow_le_pow_right₀ hMmax1 (by omega)))
      rw [show vertexPairProb d n K 0 l * r0 * (c0 + m0 * dg0 + A0) -
            vertexPairProb d n K 0 l * (A0 - S_e) =
          vertexPairProb d n K 0 l * (r0 * c0 + (r0 * m0) * (dg0 + S_e) -
            (r0 * m0 - 1) * S_e + (r0 - 1) * A0) by ring, abs_mul, abs_of_nonneg hq_nn]
      refine mul_le_mul_of_nonneg_left ?_ hq_nn
      have h1 : |r0 * c0| ≤ 2 * C_cov0 * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
        rw [abs_mul]
        exact (mul_le_mul hr_le2 hH_cov (abs_nonneg _) zero_le_two).trans_eq (by ring)
      have h2 : |(r0 * m0) * (dg0 + S_e)| ≤
          2 * (d : ℝ) * C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
        rw [abs_mul]
        have htele' : |dg0 + S_e| ≤
            (d : ℝ) * C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) :=
          htele.trans (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (by exact_mod_cast (by omega : l ≤ d)) hC_ge.le) (by positivity))
        exact (mul_le_mul hrm_le2 htele' (abs_nonneg _) zero_le_two).trans_eq (by ring)
      have h3 : |(r0 * m0 - 1) * S_e| ≤
          2 * (Ce_ratio + C_H0) * (d : ℝ) * B_e *
            (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
        rw [abs_mul]
        exact (mul_le_mul (hrm_diff.trans (mul_le_mul_of_nonneg_left hlogn_le_rate
          (by positivity))) hsum_Ae_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have h4 : |(r0 - 1) * A0| ≤
          (Ce_ratio + C_H0) * B_v * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
        rw [abs_mul]
        have hr' : |r0 - 1| ≤ (Ce_ratio + C_H0) *
            (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) :=
          hr.trans ((mul_le_mul_of_nonneg_left hlogn_le_rate (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
        exact (mul_le_mul hr' hA0_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have htri : |r0 * c0 + r0 * m0 * (dg0 + S_e) - (r0 * m0 - 1) * S_e + (r0 - 1) * A0| ≤
          |r0 * c0| + |r0 * m0 * (dg0 + S_e)| + |(r0 * m0 - 1) * S_e| + |(r0 - 1) * A0| :=
        (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      linarith
    · rw [sub_zero]
      exact vertex_loop_term_bound hd hn4 (by omega) h2kl (by omega) h2K_le hk hs0 hs1 hV hC_ge
        (ha_old b hb) hlogn_le1 hr_le2 (hvar_b b hb) htele hsum_Ae_bd
  refine (Finset.sum_le_sum hterm_g).trans ?_
  have hsum_le : ∑ b ∈ validPairs d, (if b.1 = 0 then
          vertexPairProb d n K b.1 b.2 *
            ((2 * C_cov0 + 2 * (d : ℝ) * C_ge + 2 * (Ce_ratio + C_H0) * (d : ℝ) * B_e +
              (Ce_ratio + C_H0) * B_v) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)))
        else (Cloop * 2 * (Mmax ^ d * Real.sqrt V + Mmax ^ d * ((d : ℝ) * (B_e + C_ge)) + B_v)) *
          (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))) ≤
      (∑ b ∈ validPairs d, vertexPairProb d n K b.1 b.2 *
          ((2 * C_cov0 + 2 * (d : ℝ) * C_ge + 2 * (Ce_ratio + C_H0) * (d : ℝ) * B_e +
            (Ce_ratio + C_H0) * B_v) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)))) +
        ∑ _b ∈ validPairs d,
          (Cloop * 2 * (Mmax ^ d * Real.sqrt V + Mmax ^ d * ((d : ℝ) * (B_e + C_ge)) + B_v)) *
            (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hq_nn : 0 ≤ vertexPairProb d n K b.1 b.2 := by unfold vertexPairProb; positivity
    split_ifs
    · linarith [show 0 ≤ (Cloop * 2 * (Mmax ^ d * Real.sqrt V +
          Mmax ^ d * ((d : ℝ) * (B_e + C_ge)) + B_v)) *
        (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) by dsimp only [B_e, B_v]; positivity]
    · linarith [show 0 ≤ vertexPairProb d n K b.1 b.2 *
        ((2 * C_cov0 + 2 * (d : ℝ) * C_ge + 2 * (Ce_ratio + C_H0) * (d : ℝ) * B_e +
          (Ce_ratio + C_H0) * B_v) * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ))) by
        dsimp only [B_e, B_v]; positivity]
  refine hsum_le.trans ?_
  rw [← Finset.sum_mul, sum_vertexPairProb_eq_one hKd h2K_le, one_mul, Finset.sum_const,
    nsmul_eq_mul]
  exact le_of_eq (by dsimp only [Cloop, B_e, B_v, Mmax]; ring)

private lemma combine_ratio_target_bound {ρ Δg T TQ E₁ E₂ E₃ B_T : ℝ}
    (hρ : (1 / 2 : ℝ) ≤ ρ) (hT : |T| ≤ B_T) (h1 : |ρ * Δg - TQ| ≤ E₁)
    (h2 : |TQ - T| ≤ E₂) (h3 : |ρ - 1| ≤ E₃) :
    |Δg - T| ≤ 2 * (E₁ + E₂ + E₃ * B_T) := by
  have hB : 0 ≤ B_T := (abs_nonneg T).trans hT
  have hE₁ : 0 ≤ E₁ := (abs_nonneg _).trans h1
  have hE₂ : 0 ≤ E₂ := (abs_nonneg _).trans h2
  have hE₃ : 0 ≤ E₃ := (abs_nonneg _).trans h3
  have hnum : |ρ * (Δg - T)| ≤ E₁ + E₂ + E₃ * B_T := by
    rw [show ρ * (Δg - T) = (ρ * Δg - TQ) + (TQ - T) - (ρ - 1) * T by ring]
    have hmul : |(ρ - 1) * T| ≤ E₃ * B_T := by
      rw [abs_mul]; exact mul_le_mul h3 hT (abs_nonneg _) hE₃
    have htri := (abs_sub ((ρ * Δg - TQ) + (TQ - T)) ((ρ - 1) * T)).trans
      (add_le_add (abs_add_le (ρ * Δg - TQ) (TQ - T)) le_rfl)
    linarith only [htri, h1, h2, hmul]
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hdiv : |Δg - T| = |ρ * (Δg - T)| / ρ := by
    rw [abs_mul, abs_of_pos hρ_pos, mul_div_cancel_left₀ _ hρ_pos.ne']
  rw [hdiv]
  calc |ρ * (Δg - T)| / ρ ≤ (E₁ + E₂ + E₃ * B_T) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hρ
    _ = 2 * (E₁ + E₂ + E₃ * B_T) := by ring

private lemma vertex_target_approx {d n K : ℕ} (hKd : d ≤ K)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    {bk : BetheKernel Ω} {t s θ Cq rate : ℝ}
    (hk : SafeBetheKernel bk t) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCq : 0 ≤ Cq) (hrate : 0 ≤ rate)
    (ha_r : ∀ r : ℕ, K - d ≤ r → r ≤ K → 0 < partialFirstMoment d n r bk t)
    (hq : ∀ l ≤ d, |vertexPairProb d n K 0 l - binomPMF d θ l| ≤ Cq * rate) :
    let B_T := (1 + kernelMax bk t ^ (2 * d)) + (d : ℝ) * (1 + kernelMax bk t ^ 2)
    |∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
        (vertexIncTerm d n (K - l) bk t s l -
          ∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s)| ≤ B_T ∧
      |(∑ l ∈ Finset.range (d + 1), vertexPairProb d n K 0 l *
          (vertexIncTerm d n (K - l) bk t s l -
            ∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s)) -
        (∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
          (vertexIncTerm d n (K - l) bk t s l -
            ∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s))| ≤
        (((d + 1 : ℕ) : ℝ) * Cq * B_T) * rate := by
  intro B_T
  have hMmax1 : 1 ≤ kernelMax bk t := one_le_kernelMax hk
  have hterm_bd : ∀ l ≤ d, |vertexIncTerm d n (K - l) bk t s l -
      ∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s| ≤ B_T := by
    intro l hld
    have hv_bd : |vertexIncTerm d n (K - l) bk t s l| ≤ 1 + kernelMax bk t ^ (2 * d) :=
      ((abs_vertexIncTerm_le hk hs0 hs1 (ha_r (K - l) (by omega) (by omega))).trans_eq
        (by rw [← pow_mul, mul_comm])).trans
        (add_le_add le_rfl (pow_le_pow_right₀ hMmax1 (by omega)))
    have he_bd : |∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s| ≤
        (d : ℝ) * (1 + kernelMax bk t ^ 2) := by
      calc _ ≤ ∑ _i ∈ Finset.range l, (1 + kernelMax bk t ^ 2) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => by
              have hi' : i < l := Finset.mem_range.mp hi
              exact abs_edgeIncTerm_le hk hs0 hs1 (ha_r (K - l + i) (by omega) (by omega)))
        _ = (l : ℝ) * (1 + kernelMax bk t ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (1 + kernelMax bk t ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hld) (by positivity)
    exact (abs_sub _ _).trans (add_le_add hv_bd he_bd)
  constructor
  · have hsum_b : ∑ l ∈ Finset.range (d + 1), binomPMF d θ l = 1 := by
      have h := add_pow θ (1 - θ) d; rw [add_sub_cancel, one_pow] at h
      rw [h]; exact Finset.sum_congr rfl fun l _ => by unfold binomPMF; ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ l ∈ Finset.range (d + 1), binomPMF d θ l * B_T := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hpmf_nn : 0 ≤ binomPMF d θ l := by
            unfold binomPMF; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (pow_nonneg hθ0.le _)) (pow_nonneg (by linarith only [hθ1]) _)
          rw [abs_mul, abs_of_nonneg hpmf_nn]
          exact mul_le_mul_of_nonneg_left (hterm_bd l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
            hpmf_nn
      _ = B_T := by rw [← Finset.sum_mul, hsum_b, one_mul]
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _l ∈ Finset.range (d + 1), (Cq * rate) * B_T := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hld : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          rw [← sub_mul, abs_mul]
          exact mul_le_mul (hq l hld) (hterm_bd l hld) (abs_nonneg _) (mul_nonneg hCq hrate)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **Step 2(b) — Vertex-addition first-moment ratio and free-energy increment**:
uniformly over `s ∈ [0, 1]`, `n ≥ n₀`, and `K ∈ binomWindow n (d * n + d) θ`:
1. `0 < a_{n+1, K}` and `0 < a_{n, K}`,
2. `|a_{n+1, K} / a_{n, K} - 1| ≤ C_r * log(n + 1) / n`,
3. `|g_{n+1, K} - g_{n, K} - ∑_l Bin(d, θ)(l) (A_l(n, K-l) - ∑_{i<l} A_e(n, K-l+i))|`
   `≤ C_g * log(n+1)² / √n`. -/
theorem vertex_addition_increment {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {bk : BetheKernel Ω} {t θ : ℝ}
    (hk : SafeBetheKernel bk t) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C_r C_g : ℝ, 0 < C_r ∧ 0 < C_g ∧ ∃ n₀ : ℕ, 4 ≤ n₀ ∧
      ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (n K : ℕ), n₀ ≤ n →
        K ∈ binomWindow n (d * n + d) θ →
        0 < partialFirstMoment d (n + 1) K bk t ∧
          0 < partialFirstMoment d n K bk t ∧
          |partialFirstMoment d (n + 1) K bk t / partialFirstMoment d n K bk t - 1| ≤
            C_r * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ∧
          |gFreeEnergy d (n + 1) K bk t s - gFreeEnergy d n K bk t s -
              ∑ l ∈ Finset.range (d + 1), binomPMF d θ l *
                (vertexIncTerm d n (K - l) bk t s l -
                  ∑ i ∈ Finset.range l, edgeIncTerm d n (K - l + i) bk t s)| ≤
            C_g * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
  let θ₀ : ℝ := min θ (1 - θ) / 2
  have hθ₀ : 0 < θ₀ := half_pos (lt_min hθ0 (sub_pos.mpr hθ1))
  obtain ⟨n₁, _, hadm⟩ := binom_window_admissible hd hθ0 hθ1
  obtain ⟨C_re, C_ge, hC_re, hC_ge, n₂, _, hedge⟩ := edge_insertion_ratio_and_increment hd hk hθ₀
  obtain ⟨C2, hC2, n₃, _, hmom2⟩ := plantedPartial_profile_moment_le hd hk hθ₀ (m := 2) (by omega)
  obtain ⟨C4, hC4, n₄, _, hmom4⟩ := plantedPartial_profile_moment_le hd hk hθ₀ (m := 4) (by omega)
  obtain ⟨V, hV, n₅, _, hvar⟩ := variance_pinnedFreeEnergy_le hd hk hθ₀
  obtain ⟨Cq, hCq, n₆, _, hq_approx⟩ := vertexPairProb_loopfree_approx hd hθ0 hθ1
  let Mmax : ℝ := kernelMax bk t
  have hMmax1 : 1 ≤ Mmax := one_le_kernelMax hk
  let Cv : ℝ := (d : ℝ) ^ 2 * (1 + 2 * Mmax) ^ d * Mmax ^ 2 / θ₀ ^ 2 +
    2 * Mmax ^ d * (d : ℝ) ^ 2 / θ₀
  have hCv_pos : 0 < Cv := by dsimp only [Cv]; positivity
  let Cloop : ℝ := (d.factorial : ℝ) * (2 * (d : ℝ)) ^ d
  have hCloop_pos : 0 < Cloop := by dsimp only [Cloop]; positivity
  let Nv : ℝ := (#(validPairs d) : ℝ)
  have hNv_nn : 0 ≤ Nv := Nat.cast_nonneg _
  let Ce_ratio : ℝ := 4 * (d : ℝ) * C_re
  have hCe_nn : 0 ≤ Ce_ratio := by dsimp only [Ce_ratio]; positivity
  let C_H0 : ℝ := Cv * (C2 + 1)
  have hCH_nn : 0 ≤ C_H0 := by dsimp only [C_H0]; positivity
  let Cr : ℝ := 2 * (Ce_ratio + C_H0) + Nv * Cloop * (2 * Mmax ^ d + 1) + 1
  have hCr_pos : 0 < Cr := by dsimp only [Cr]; positivity
  let B_e : ℝ := 1 + Mmax ^ 2
  have hBe_pos : 0 < B_e := by dsimp only [B_e]; positivity
  let B_v : ℝ := 1 + Mmax ^ (2 * d)
  have hBv_pos : 0 < B_v := by dsimp only [B_v]; positivity
  let C_cov0 : ℝ := Real.sqrt (2 * Cv ^ 2 * (C4 + 1) * V)
  have hCcov_nn : 0 ≤ C_cov0 := Real.sqrt_nonneg _
  let C_loop_g : ℝ := Nv * Cloop * 2 *
    (Mmax ^ d * Real.sqrt V + Mmax ^ d * ((d : ℝ) * (B_e + C_ge)) + B_v)
  have hCloop_g_nn : 0 ≤ C_loop_g := by dsimp only [C_loop_g]; positivity
  let C_lf_g : ℝ := 2 * C_cov0 + 2 * (d : ℝ) * C_ge +
    2 * (Ce_ratio + C_H0) * (d : ℝ) * B_e + (Ce_ratio + C_H0) * B_v +
    ((d + 1 : ℕ) : ℝ) * Cq * (B_v + (d : ℝ) * B_e)
  have hClf_g_nn : 0 ≤ C_lf_g := by dsimp only [C_lf_g]; positivity
  let Cg : ℝ := 2 * (C_lf_g + C_loop_g + Cr * (B_v + (d : ℝ) * B_e)) + 1
  have hCg_pos : 0 < Cg := by dsimp only [Cg]; positivity
  let S_small : ℝ := (d : ℝ) * C_re + Cr + C_H0 + 1
  have hS_small_pos : 0 < S_small := by dsimp only [S_small]; positivity
  let n_small : ℕ := max (Nat.ceil ((16 * S_small) ^ 2) + 4) (2 * d + 4)
  let N₀ : ℕ := max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ n_small)))))
  refine ⟨Cr, Cg, hCr_pos, hCg_pos, N₀, by omega, fun s hs0 hs1 n K hn hK => ?_⟩
  have hn_n1 : n₁ ≤ n := by omega
  have hn_n2 : n₂ ≤ n := by omega
  have hn_n3 : n₃ ≤ n := by omega
  have hn_n4 : n₄ ≤ n := by omega
  have hn_n5 : n₅ ≤ n := by omega
  have hn_n6 : n₆ ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) := one_le_log_add_one hn4
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := lt_of_lt_of_le zero_lt_one hlog1
  have hrate_small : 8 * S_small * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 := by
    have hceil : (16 * S_small) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil ((16 * S_small) ^ 2) ≤ n))
    have hsq_ge : 16 * S_small ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * S_small)]
      exact Real.sqrt_le_sqrt hceil
    have h1 : 8 * S_small * (2 / Real.sqrt (n : ℝ)) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hsq_pos]; linarith only [hsq_ge]
    exact (mul_le_mul_of_nonneg_left (log_add_one_div_le_two_div_sqrt hn4) (by positivity)).trans h1
  have hlog_le_rate : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤
      Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hn_pos (by linarith only [])
    exact div_le_div_of_nonneg_right (h1.trans (by nlinarith only [hlog1])) hsq_pos.le
  have hlogn_le_rate : Real.log ((n : ℝ) + 1) / (n : ℝ) ≤
      Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) := by
    have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith only [h1n])
        _ = (n : ℝ) := Real.sqrt_sq hn_pos.le
    calc Real.log ((n : ℝ) + 1) / (n : ℝ)
        ≤ Real.log ((n : ℝ) + 1) / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_left hlog_pos.le hsq_pos hsq_le_n
      _ ≤ Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith only [hlog1]) hsq_pos.le
  have hA := hadm n (d * n + d) K d hn_n1 (by omega) le_rfl hK (by omega)
  have hKd : d ≤ K := hA.1
  have h2K_le : 2 * K ≤ d * n := by omega
  have hdn_pos : (0 : ℝ) < ((d * n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd (by omega))
  have hadm_r : ∀ r : ℕ, K - d ≤ r → r ≤ K →
      2 * (r + 1) ≤ d * n ∧ θ₀ ≤ (2 * (r : ℝ)) / ((d * n : ℕ) : ℝ) ∧
        (2 * (r : ℝ)) / ((d * n : ℕ) : ℝ) ≤ 1 - θ₀ := fun r hr1 hr2 =>
    ⟨by omega,
      hA.2.2.1.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : 2 * (K - d) ≤ 2 * r)) hdn_pos.le),
      (div_le_div_of_nonneg_right
        (by exact_mod_cast (by omega : 2 * r ≤ 2 * (K + d))) hdn_pos.le).trans hA.2.2.2⟩
  have hedge_r : ∀ r : ℕ, K - d ≤ r → r ≤ K →
      0 < partialFirstMoment d n r bk t ∧
        0 < partialFirstMoment d n (r + 1) bk t ∧
        |partialFirstMoment d n (r + 1) bk t / partialFirstMoment d n r bk t - 1| ≤
          C_re * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ∧
        |gFreeEnergy d n (r + 1) bk t s - gFreeEnergy d n r bk t s -
            edgeIncTerm d n r bk t s| ≤
          C_ge * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := fun r hr1 hr2 => by
    obtain ⟨h1, h2, h3⟩ := hadm_r r hr1 hr2
    exact hedge s hs0 hs1 n r hn_n2 h1 h2 h3
  have ha_K : 0 < partialFirstMoment d n K bk t := (hedge_r K (by omega) le_rfl).1
  have ha_old : ∀ b ∈ validPairs d, 0 < partialFirstMoment d n (K - b.1 - b.2) bk t := fun b hb =>
    (hedge_r (K - b.1 - b.2) (by have := (Finset.mem_filter.mp hb).2; omega) (by omega)).1
  have hrate_nn : 0 ≤ Real.log ((n : ℝ) + 1) / (n : ℝ) := by positivity
  have hdCre_le : (d : ℝ) * (C_re * (Real.log ((n : ℝ) + 1) / (n : ℝ))) ≤ 1 / 8 := by
    have h1 : (d : ℝ) * C_re ≤ S_small := by dsimp only [S_small]; linarith only [hCr_pos, hCH_nn]
    have h2 : 8 * ((d : ℝ) * C_re) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hrate_nn).trans
        hrate_small
    linarith only [h2]
  have hratio_b : ∀ b ∈ validPairs d,
      |partialFirstMoment d n (K - b.1 - b.2) bk t / partialFirstMoment d n K bk t - 1| ≤
        Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := fun b hb => by
    have h2kl : 2 * b.1 + b.2 ≤ d := (Finset.mem_filter.mp hb).2
    have h := edge_ratio_inv_multi (a := fun r => partialFirstMoment d n r bk t)
      (j := K - b.1 - b.2) (m := b.1 + b.2) (d := d)
      (ε := C_re * (Real.log ((n : ℝ) + 1) / (n : ℝ))) (by omega) (by positivity)
      (by linarith only [hdCre_le])
      (fun i hi => (hedge_r (K - b.1 - b.2 + i) (by omega) (by omega)).1)
      (fun i hi => (hedge_r (K - b.1 - b.2 + i) (by omega) (by omega)).2.2.1)
    rw [show K - b.1 - b.2 + (b.1 + b.2) = K by omega] at h
    exact h.trans_eq (by dsimp only [Ce_ratio]; ring)
  have hH0_bd : ∀ l ≤ d,
      |∫ y, vertexReweightH bk t 0 l y ∂plantedPartialMeasure d n (K - l) bk t - 1| ≤
        C_H0 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ∧
      |∫ x, vertexReweightH bk t 0 l x.1 *
          (pinnedFreeEnergy bk t (x.1.1, x.1.2, x.2) - gFreeEnergy d n (K - l) bk t s)
          ∂((plantedPartialMeasure d n (K - l) bk t).prod (revealMeasure n s))| ≤
        C_cov0 * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := fun l hl => by
    obtain ⟨_, hlo, hhi⟩ := hadm_r (K - l) (by omega) (by omega)
    have hm2' : ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n (K - l) bk t) ^ 2
        ∂plantedPartialMeasure d n (K - l) bk t ≤ C2 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
      have h := hmom2 n (K - l) hn_n3 (by omega) hlo
      rwa [Real.sq_sqrt hrate_nn] at h
    have hm4' : ∫ y, profileL1Dist (profileOf y.1 y.2) (profileCenter d n (K - l) bk t) ^ 4
        ∂plantedPartialMeasure d n (K - l) bk t ≤ C4 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2 := by
      have h := hmom4 n (K - l) hn_n4 (by omega) hlo
      rwa [show Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 4 =
        (Real.sqrt (Real.log ((n : ℝ) + 1) / (n : ℝ)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hrate_nn] at h
    exact vertex_loopfree_reweight_and_cov hd hn4 hl hk hs0 hs1 hθ₀ hV
      (hedge_r (K - l) (by omega) (by omega)).1 hhi (by omega) (by omega) hm2' hm4'
      (hvar s hs0 hs1 n (K - l) hn_n5 (by omega) hlo)
  have hCe_half : Ce_ratio * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / 2 := by
    dsimp only [Ce_ratio]; linarith only [hdCre_le]
  have hCH_q : C_H0 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / 4 := by
    have hdCre_nn : 0 ≤ (d : ℝ) * C_re := by positivity
    have h1 : C_H0 ≤ S_small := by dsimp only [S_small]; linarith only [hdCre_nn, hCr_pos]
    have h2 : 8 * C_H0 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hrate_nn).trans
        hrate_small
    linarith only [h2]
  have hCr_half : Cr * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / 2 := by
    have hdCre_nn : 0 ≤ (d : ℝ) * C_re := by positivity
    have h1 : Cr ≤ S_small := by dsimp only [S_small]; linarith only [hdCre_nn, hCH_nn]
    have h2 : 8 * Cr * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hrate_nn).trans
        hrate_small
    linarith only [h2]
  have hlogn_le1 : Real.log ((n : ℝ) + 1) / (n : ℝ) ≤ 1 := by
    have hdCre_nn : 0 ≤ (d : ℝ) * C_re := by positivity
    have h1 : (1 : ℝ) ≤ S_small := by
      dsimp only [S_small]; linarith only [hdCre_nn, hCr_pos, hCH_nn]
    have h2 : 8 * (1 : ℝ) * (Real.log ((n : ℝ) + 1) / (n : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hrate_nn).trans
        hrate_small
    linarith only [h2]
  have hratio_new : |partialFirstMoment d (n + 1) K bk t / partialFirstMoment d n K bk t - 1| ≤
      Cr * (Real.log ((n : ℝ) + 1) / (n : ℝ)) := by
    refine (vertex_ratio_bound hd hn4 hKd h2K_le hk hCe_nn hCH_nn
      (by linarith only [hCe_half]) ha_K ha_old
      hratio_b (fun l hl => (hH0_bd l hl).1)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hrate_nn
    dsimp only [Cr, Nv, Cloop, Mmax]; linarith only []
  have ha_new : 0 < partialFirstMoment d (n + 1) K bk t := by
    have hhalf : (1 / 2 : ℝ) ≤
        partialFirstMoment d (n + 1) K bk t / partialFirstMoment d n K bk t := by
      have h1 := (abs_le.mp hratio_new).1; linarith only [h1, hCr_half]
    have hmul := mul_le_mul_of_nonneg_right hhalf ha_K.le
    rw [div_mul_cancel₀ _ ha_K.ne'] at hmul; linarith only [hmul, ha_K]
  refine ⟨ha_new, ha_K, hratio_new, ?_⟩
  obtain ⟨hTarget_bd, hTQ_diff⟩ := vertex_target_approx hKd hk hs0 hs1 hθ0 hθ1 hCq.le
    (by positivity) (fun r hr1 hr2 => (hedge_r r hr1 hr2).1)
    (fun l hld => (hq_approx n K l hn_n6 hK hld).trans
      (mul_le_mul_of_nonneg_left hlog_le_rate hCq.le))
  have hsb_diff := vertex_sb_diff_bound hd hn4 hKd h2K_le hk hs0 hs1 hV hC_ge hCe_nn hCH_nn
    hCcov_nn hCe_half hCH_q hlogn_le1 ha_new ha_old hratio_b hH0_bd
    (fun r hr1 hr2 => ⟨(hedge_r r hr1 hr2).1, (hedge_r r hr1 hr2).2.2.2⟩)
    (fun b hb => by
      have h2kl : 2 * b.1 + b.2 ≤ d := (Finset.mem_filter.mp hb).2
      obtain ⟨_, hlo, _⟩ := hadm_r (K - b.1 - b.2) (by omega) (by omega)
      exact hvar s hs0 hs1 n (K - b.1 - b.2) hn_n5 (by omega) hlo)
  have hρ_half : (1 / 2 : ℝ) ≤
      partialFirstMoment d (n + 1) K bk t / partialFirstMoment d n K bk t := by
    have h1 := (abs_le.mp hratio_new).1; linarith only [h1, hCr_half]
  have hr_rate : |partialFirstMoment d (n + 1) K bk t / partialFirstMoment d n K bk t - 1| ≤
      Cr * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) :=
    hratio_new.trans (mul_le_mul_of_nonneg_left hlogn_le_rate hCr_pos.le)
  have hmain := combine_ratio_target_bound hρ_half hTarget_bd hsb_diff hTQ_diff hr_rate
  refine hmain.trans ?_
  have hcomb : 2 * ((2 * C_cov0 + 2 * (d : ℝ) * C_ge +
        2 * (Ce_ratio + C_H0) * (d : ℝ) * (1 + kernelMax bk t ^ 2) +
        (Ce_ratio + C_H0) * (1 + kernelMax bk t ^ (2 * d)) +
        (#(validPairs d) : ℝ) * ((d.factorial : ℝ) * (2 * (d : ℝ)) ^ d) * 2 *
          (kernelMax bk t ^ d * Real.sqrt V +
            kernelMax bk t ^ d * ((d : ℝ) * ((1 + kernelMax bk t ^ 2) + C_ge)) +
            (1 + kernelMax bk t ^ (2 * d)))) *
          (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) +
        (((d + 1 : ℕ) : ℝ) * Cq * ((1 + kernelMax bk t ^ (2 * d)) +
          (d : ℝ) * (1 + kernelMax bk t ^ 2))) *
          (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) +
        Cr * (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) *
          ((1 + kernelMax bk t ^ (2 * d)) + (d : ℝ) * (1 + kernelMax bk t ^ 2))) =
      2 * (C_lf_g + C_loop_g + Cr * (B_v + (d : ℝ) * B_e)) *
        (Real.log ((n : ℝ) + 1) ^ 2 / Real.sqrt (n : ℝ)) := by
    dsimp only [C_lf_g, C_loop_g, Nv, Cloop, B_e, B_v, Mmax]; ring
  rw [hcomb]
  have hle : 2 * (C_lf_g + C_loop_g + Cr * (B_v + (d : ℝ) * B_e)) ≤ Cg := by
    dsimp only [Cg]; linarith only []
  exact mul_le_mul_of_nonneg_right hle (by positivity)

end VertexAdditionIncrement

/-! ### 2. Binomial Convolution, Mean, Reindexing, and Window-Tail Tools -/

section BinomialSmoothingTools

/-- Binomial PMF sums to `1`. -/
theorem sum_binomPMF_eq_one (m : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (m + 1), binomPMF m p k = 1 := by
  have h := add_pow p (1 - p) m
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => by unfold binomPMF; ring

/-- Binomial mean identity `∑_{k=0}^d k * Bin(d, p)(k) = d * p`. -/
theorem sum_mul_binomPMF (d : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (d + 1), (k : ℝ) * binomPMF d p k = (d : ℝ) * p := by
  cases d with
  | zero => simp [binomPMF]
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have heach : ∀ k ∈ Finset.range (m + 1),
        ((k + 1 : ℕ) : ℝ) * binomPMF (m + 1) p (k + 1) =
        ((m + 1 : ℕ) : ℝ) * p * binomPMF m p k := fun k hk => by
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold binomPMF
      have hch : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkm)
        have h2 := Nat.choose_mul_factorial_mul_factorial hkm
        rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ m, Nat.factorial_succ k] at h1
        have hpos : 0 < k.factorial * (m - k).factorial :=
          Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))
        exact Nat.eq_of_mul_eq_mul_right hpos (by nlinarith)
      have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by exact_mod_cast hch
      rw [Nat.succ_sub_succ_eq_sub, pow_succ']
      calc ((k + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (k + 1) : ℝ) * (p * p ^ k) *
              (1 - p) ^ (m - k))
          = (((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ)) * (p * p ^ k) *
              (1 - p) ^ (m - k) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ)) * (p * p ^ k) *
              (1 - p) ^ (m - k) := by rw [hchR]
        _ = _ := by ring
    rw [Finset.sum_congr rfl heach, ← Finset.mul_sum, sum_binomPMF_eq_one, mul_one]

private lemma sum_binomPMF_succ_conv (m : ℕ) (p : ℝ) (F : ℕ → ℝ) :
    ∑ K ∈ Finset.range (m + 2), binomPMF (m + 1) p K * F K =
      (1 - p) * (∑ j ∈ Finset.range (m + 1), binomPMF m p j * F j) +
        p * (∑ j ∈ Finset.range (m + 1), binomPMF m p j * F (j + 1)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h0 : binomPMF (m + 1) p 0 * F 0 = (1 - p) * (binomPMF m p 0 * F 0) := by
    unfold binomPMF; simp [pow_succ']; ring
  have hm1 : binomPMF (m + 1) p (m + 1) * F (m + 1) = p * (binomPMF m p m * F (m + 1)) := by
    unfold binomPMF; simp [pow_succ']; ring
  have hmid : ∑ k ∈ Finset.range m, binomPMF (m + 1) p (k + 1) * F (k + 1) =
      (1 - p) * (∑ k ∈ Finset.range m, binomPMF m p (k + 1) * F (k + 1)) +
        p * (∑ k ∈ Finset.range m, binomPMF m p k * F (k + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k < m := Finset.mem_range.mp hk
    unfold binomPMF
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ',
      show (1 - p) ^ (m - k) = (1 - p) * (1 - p) ^ (m - (k + 1)) by
        rw [← pow_succ', show m - (k + 1) + 1 = m - k by omega]]
    ring
  rw [h0, hm1, hmid, Finset.sum_range_succ' (fun j => binomPMF m p j * F j) m,
    Finset.sum_range_succ (fun j => binomPMF m p j * F (j + 1)) m]
  ring

/-- Binomial convolution identity: `Bin(S + d, p) = Bin(S, p) * Bin(d, p)`. -/
theorem sum_binomPMF_add_conv (S d : ℕ) (p : ℝ) (F : ℕ → ℝ) :
    ∑ K ∈ Finset.range (S + d + 1), binomPMF (S + d) p K * F K =
      ∑ b ∈ Finset.range (d + 1), binomPMF d p b *
        ∑ j ∈ Finset.range (S + 1), binomPMF S p j * F (j + b) := by
  induction d generalizing F with
  | zero => simp [binomPMF]
  | succ d ih =>
    rw [show S + (d + 1) + 1 = (S + d) + 2 by omega, show S + (d + 1) = (S + d) + 1 by omega,
      sum_binomPMF_succ_conv (S + d) p F, ih F, ih (fun r => F (r + 1))]
    rw [sum_binomPMF_succ_conv d p
      (fun b => ∑ j ∈ Finset.range (S + 1), binomPMF S p j * F (j + b))]
    rfl

/-- Combined forward/backward binomial reindexing for shifts `j + a - c` (`a, c ≤ 2 d`). -/
theorem binom_reindex_shift_add_sub {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ (n a c : ℕ), n₀ ≤ n → a ≤ 2 * d → c ≤ 2 * d → ∀ (B : ℝ), 0 ≤ B →
        ∀ (H : ℕ → ℝ), (∀ j, |H j| ≤ B) →
        |∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H (j + a - c) -
          ∑ j ∈ binomWindow n (d * n) θ, binomPMF (d * n) (θ / 2) j * H j| ≤
          (2 * (d : ℝ)) * C * B * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) := by
  obtain ⟨C1, hC1, n1, _, hadd⟩ := binom_reindex_shift_add hd hθ0 hθ1
  obtain ⟨C2, hC2, n2, _, hsub⟩ := binom_reindex_shift_sub hd hθ0 hθ1
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left _ _), max n1 n2, by omega,
    fun n a c hn ha hc B hB H hH => ?_⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_nonneg (Real.log_nonneg this) (Real.sqrt_nonneg _)
  by_cases hca : c ≤ a
  · have heq : ∀ j : ℕ, j + a - c = j + (a - c) := fun j => by omega
    simp_rw [heq]
    refine (hadd n (a - c) (by omega) B hB H hH).trans ?_
    have hk : ((a - c : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : a - c ≤ 2 * d)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hk (le_max_left C1 C2) hC1.le (by positivity)) hB) hlog_nn
  · have heq : ∀ j : ℕ, j + a - c = j - (c - a) := fun j => by omega
    simp_rw [heq]
    refine (hsub n (c - a) (by omega) B hB H hH).trans ?_
    have hk : ((c - a : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : c - a ≤ 2 * d)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hk (le_max_right C1 C2) hC2.le (by positivity)) hB) hlog_nn

/-- Half-window Hoeffding tail decay `2 exp(-2 (√n log n / 2)² / m) ≤ 2 / n²`. -/
theorem exp_neg_half_window_le_inv_sq {d n m : ℕ} (hd : 1 ≤ d)
    (hm_pos : 0 < m) (hm_le : m ≤ d * n + d)
    (hn_exp : Nat.ceil (Real.exp (8 * (d : ℝ))) + 4 ≤ n) :
    2 * Real.exp (-2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2) ^ 2 / (m : ℝ)) ≤
      2 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge : 8 * (d : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (8 * (d : ℝ)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
        Nat.ceil (Real.exp (8 * (d : ℝ))) ≤ n))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hm_le2 : (m : ℝ) ≤ 2 * (d : ℝ) * (n : ℝ) := by
    have : m ≤ 2 * d * n := by nlinarith
    exact_mod_cast this
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by positivity) hlog_ge
  have hexp_le : -2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2) ^ 2 / (m : ℝ) ≤
      -(2 * Real.log (n : ℝ)) := by
    have hsq : (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2) ^ 2 =
        (n : ℝ) * Real.log (n : ℝ) ^ 2 / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    rw [hsq]
    have hnum : 2 * Real.log (n : ℝ) * (m : ℝ) ≤ 2 * ((n : ℝ) * Real.log (n : ℝ) ^ 2 / 4) := by
      calc 2 * Real.log (n : ℝ) * (m : ℝ)
          ≤ 2 * Real.log (n : ℝ) * (2 * (d : ℝ) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hm_le2 (by positivity)
        _ = (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * (8 * (d : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
        _ = 2 * ((n : ℝ) * Real.log (n : ℝ) ^ 2 / 4) := by ring
    have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    rw [show -2 * ((n : ℝ) * Real.log (n : ℝ) ^ 2 / 4) / (m : ℝ) =
      -(2 * ((n : ℝ) * Real.log (n : ℝ) ^ 2 / 4) / (m : ℝ)) by ring, neg_le_neg_iff,
      le_div_iff₀ hm_posR]
    exact hnum
  calc 2 * Real.exp (-2 * (Real.sqrt (n : ℝ) * Real.log (n : ℝ) / 2) ^ 2 / (m : ℝ))
      ≤ 2 * Real.exp (-(2 * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
    _ = 2 / (n : ℝ) ^ 2 := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by
          norm_num, Real.exp_nat_mul, Real.exp_log hn_pos, div_eq_mul_inv]

end BinomialSmoothingTools

end Papers.arxiv_2610_40510
