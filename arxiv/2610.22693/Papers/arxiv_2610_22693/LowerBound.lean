/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.HolderEntropy
public import Papers.arxiv_2610_22693.NetworkEntropy
import Papers.arxiv_2610_22693.Rate

/-!
# Lower bound (arXiv:2610.22693v1, Theorem 3.2)

No ReLU network class with width `N`, depth `L`, and parameters bounded by `N^b` approximates
the Hölder ball uniformly better than `c ε_{N,L}` with `ε_{N,L} = (N² L² log N)^{-s/D}`.

The proof follows the paper. Let `e = e_{N,L,N^b}` be the actual approximation error; one may
assume `e ≤ 1/4`. Lemma C.1 at `ε = e` (`coveringNumber_le_of_approxError`) and the entropy
bounds `holderClass_metricEntropy_ge` (at `3e`) and `netFns_metricEntropy_le` (at `e`) give
`e^{-D/s} ≲ N² L² log(N N^b) + N² L log(1/e)`. If the first term dominates, this is
`e^{-D/s} ≲ N² L² log N`; if the second one dominates, `η = e^{-D/s}` satisfies
`η ≲ N² L log η`, hence `η ≲ N² L log(N² L) ≲ N² L² log N`.

## Differences from the paper's proof

* Lemma C.1 needs a positive radius. When `e = 0`, the same argument at the radius
  `c ε_{N,L} / 2 ≥ e` gives a contradiction.
* The step `η ≲ N² L log η ⟹ η ≲ N² L log(N² L)` is proved by bootstrapping `log η ≤ 2 √η`
  (`le_mul_log_of_le_mul_log`).
* `B = N^b` throughout, so `log(N B) = (1 + b) log N` is used directly.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22693

/-- Solving the implicit inequality `t ≲ M log t`: if `t > 0`, `M ≥ 2`, and `t ≤ A M log t`,
then `t ≤ K M log M` for a constant `K` depending only on `A`. (First `log t ≤ 2 √t` gives
`t ≤ 4 A² M²`; then `log t ≤ log (4 A²) + 2 log M` is fed back into the inequality.) -/
private lemma le_mul_log_of_le_mul_log {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ M t : ℝ, 2 ≤ M → 0 < t → t ≤ A * M * Real.log t →
      t ≤ K * (M * Real.log M) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set k := |Real.log (4 * A ^ 2)| / Real.log 2 with hk
  have hk0 : 0 ≤ k := div_nonneg (abs_nonneg _) hl2.le
  refine ⟨A * (k + 2), mul_pos hA (by linarith), fun M t hM ht h => ?_⟩
  have hM0 : 0 < M := by linarith
  have hlogM : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM
  have hs0 := Real.sqrt_pos.2 ht
  have hst := Real.mul_self_sqrt ht.le
  have hlog_sqrt : Real.log t ≤ 2 * Real.sqrt t := by
    have := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt ht.le] at this
    linarith
  have h1 : Real.sqrt t ≤ 2 * A * M := by
    refine le_of_mul_le_mul_right ?_ hs0
    rw [hst]
    calc t ≤ A * M * Real.log t := h
      _ ≤ A * M * (2 * Real.sqrt t) := by gcongr
      _ = 2 * A * M * Real.sqrt t := by ring
  have h2 : t ≤ 4 * A ^ 2 * M ^ 2 := by
    rw [← hst]
    nlinarith
  have h3 : Real.log t ≤ Real.log (4 * A ^ 2) + 2 * Real.log M := by
    have := Real.log_le_log ht h2
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at this
  have h4 : Real.log (4 * A ^ 2) ≤ k * Real.log M := by
    calc Real.log (4 * A ^ 2) ≤ |Real.log (4 * A ^ 2)| := le_abs_self _
      _ = k * Real.log 2 := by rw [hk]; field_simp
      _ ≤ k * Real.log M := by gcongr
  calc t ≤ A * M * Real.log t := h
    _ ≤ A * M * (k * Real.log M + 2 * Real.log M) := by gcongr; linarith
    _ = A * (k + 2) * (M * Real.log M) := by ring

/-- `N² L log(N² L) ≤ 4 N² L² log N` for `N ≥ 2`, `L ≥ 1`. -/
private lemma mul_log_le_rateBase {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    (N : ℝ) ^ 2 * L * Real.log ((N : ℝ) ^ 2 * L) ≤
      4 * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogN := half_le_log hN
  have hlogL : Real.log L ≤ L :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlog : Real.log ((N : ℝ) ^ 2 * L) ≤ 4 * L * Real.log N := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
    nlinarith [mul_nonneg (sub_nonneg.2 hL1) (sub_nonneg.2 hlogN)]
  calc (N : ℝ) ^ 2 * L * Real.log ((N : ℝ) ^ 2 * L) ≤
      (N : ℝ) ^ 2 * L * (4 * L * Real.log N) := by gcongr
    _ = 4 * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) := by ring

/-- The case analysis in the proof of Theorem 3.2: from `a η ≤ c (R' + M t)` with
`R' = (1 + b) R` and `t = log η / p`, either the first term dominates and `η ≲ R`, or the
second does and `η ≲ M log η`, hence `η ≲ M log M ≤ 4 R`. -/
private lemma rpow_bound_of_chain {a cN b K R η p M t : ℝ} (ha0 : 0 < a) (hcN : 0 < cN)
    (hK0 : 0 < K) (hR0 : 0 ≤ R) (hη0 : 0 < η) (hb : 0 ≤ b) (hp : 0 < p)
    (hK : ∀ M t : ℝ, 2 ≤ M → 0 < t → t ≤ 2 * cN / (a * p) * M * Real.log t →
      t ≤ K * (M * Real.log M))
    (hM : 2 ≤ M) (hMR : M * Real.log M ≤ 4 * R) (hlogη : t = Real.log η / p)
    (hchain : a * η ≤ cN * ((1 + b) * R + M * t)) :
    η ≤ (2 * cN * (1 + b) / a + 4 * K) * R := by
  rcases le_or_gt (M * t) ((1 + b) * R) with h | h
  · -- The first term dominates.
    have h1 : η ≤ 2 * cN * (1 + b) / a * R := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
      nlinarith [mul_le_mul_of_nonneg_left h hcN.le]
    nlinarith [mul_nonneg hK0.le hR0]
  · -- The second term dominates: `η ≲ M log η`.
    have h1 : η ≤ 2 * cN / (a * p) * M * Real.log η := by
      have h2 : a * η ≤ 2 * cN * (M * t) := by
        nlinarith [mul_le_mul_of_nonneg_left h.le hcN.le]
      rw [hlogη] at h2
      have h3 : 2 * cN / (a * p) * M * Real.log η = 2 * cN * (M * (Real.log η / p)) / a := by
        field_simp
      rw [h3, le_div_iff₀ ha0]
      linarith
    have h2 := hK _ _ hM hη0 h1
    have h3 := mul_le_mul_of_nonneg_left hMR hK0.le
    have h4 : 0 ≤ 2 * cN * (1 + b) / a * R := by positivity
    nlinarith

/-- The entropy comparison in the proof of Theorem 3.2: if `𝓕_{D,1}(N, L, N^b)` approximates
the Hölder ball to accuracy `e ∈ (0, 1/4]`, then `e^{-D/s} ≲ N² L² log N`. Lemma C.1 at
`ε = e` and the two entropy bounds give `e^{-D/s} ≲ N² L² log(N N^b) + N² L log(1/e)`, and
the two cases of which term dominates are treated as in the paper. -/
private lemma rpow_neg_le_of_approxError (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) (b : ℝ)
    (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ N L : ℕ, 2 ≤ N → 1 ≤ L → ∀ e : ℝ, 0 < e → e ≤ 1 / 4 →
      approxError (holderClass s 1 (0 : Fin D → ℝ) 1) (netFns D N L ((N : ℝ) ^ b)) ≤
        ENNReal.ofReal e →
      e ^ (-((D : ℝ) / s)) ≤ C * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) := by
  have hp : 0 < (D : ℝ) / s := div_pos (by exact_mod_cast hD) hs
  obtain ⟨cH, hcH, hH⟩ := holderClass_metricEntropy_ge s hs D hD
  obtain ⟨cN, hcN, hNet⟩ := netFns_metricEntropy_le D hD
  set a := cH * 3 ^ (-((D : ℝ) / s)) with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨K, hK0, hK⟩ := le_mul_log_of_le_mul_log (A := 2 * cN / (a * ((D : ℝ) / s)))
    (by positivity)
  refine ⟨2 * cN * (1 + b) / a + 4 * K, by positivity,
    fun N L hN hL e he0 he4 happrox => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hN0 : (0 : ℝ) < N := by linarith
  set R := (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N with hR
  have hR0 : 0 ≤ R := by linarith [two_le_rateBase hN hL]
  set η := e ^ (-((D : ℝ) / s)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos he0 _
  -- Lemma C.1 at `ε = e`, then the Hölder bound at `3e` and the network bound at `e`.
  have hent : metricEntropy (3 * e) (holderClass s 1 (0 : Fin D → ℝ) 1) ≤
      metricEntropy e (netFns D N L ((N : ℝ) ^ b)) :=
    ENNReal.log_le_log (coveringNumber_le_of_approxError he0 happrox)
  have hchain := EReal.coe_le_coe_iff.mp ((hH (3 * e) (by positivity) (by linarith)).trans
    (hent.trans (hNet N L _ e hN hL (Real.one_le_rpow (by linarith) hb) he0 (by linarith))))
  have h3e : cH * (3 * e) ^ (-((D : ℝ) / s)) = a * η := by
    rw [Real.mul_rpow (by norm_num) he0.le, ha, hη]
    ring
  have hlogB : Real.log (N * (N : ℝ) ^ b) = (1 + b) * Real.log N := by
    rw [Real.log_mul hN0.ne' (by positivity), Real.log_rpow hN0]
    ring
  have hlogη : Real.log (1 / e) = Real.log η / ((D : ℝ) / s) := by
    rw [hη, Real.log_rpow he0, one_div, Real.log_inv]
    field_simp
  rw [h3e, hlogB] at hchain
  -- hchain : `a η ≤ cN (N² L² (1 + b) log N + N² L log(1/e))`
  have hX : (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * ((1 + b) * Real.log N) = (1 + b) * R := by
    rw [hR]
    ring
  rw [hX] at hchain
  exact rpow_bound_of_chain ha0 hcN hK0 hR0 hη0 hb hp hK (by nlinarith)
    (mul_log_le_rateBase hN hL) hlogη hchain

/-- Theorem 3.2 (lower bound): for `s > 0`, `D ≥ 1`, and `b ≥ 0` there is `c > 0` such that
for all `N ≥ 2` and `L ≥ 1`,
`sup_{f ∈ 𝓗₁^s([0,1]^D)} inf_{φ ∈ 𝓕_{D,1}(N, L, N^b)} ‖f - φ‖_∞ ≥ c ε_{N,L}`. -/
theorem lowerBound (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) (b : ℝ) (hb : 0 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ N L : ℕ, 2 ≤ N → 1 ≤ L →
      ENNReal.ofReal (c * approxRate s D N L) ≤
        approxError (holderClass s 1 (0 : Fin D → ℝ) 1) (netFns D N L ((N : ℝ) ^ b)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨C, hC0, hC⟩ := rpow_neg_le_of_approxError s hs D hD b hb
  set c := min (1 / 4) (C ^ (-s / D))
  have hc0 : 0 < c := lt_min (by norm_num) (Real.rpow_pos_of_pos hC0 _)
  refine ⟨c, hc0, fun N L hN hL => ?_⟩
  set e := approxError (holderClass s 1 (0 : Fin D → ℝ) 1) (netFns D N L ((N : ℝ) ^ b))
  have hε0 := approxRate_pos s D hN hL
  have hε1 := approxRate_lt_one s hs D hD N L hN hL
  have hcε : 0 < c * approxRate s D N L := mul_pos hc0 hε0
  have hcε4 : c * approxRate s D N L ≤ 1 / 4 := by
    nlinarith [min_le_left (1 / 4 : ℝ) (C ^ (-s / D))]
  -- If `e > 1/4`, the claim is immediate since `c ε_{N,L} ≤ 1/4`.
  by_cases h14 : e ≤ ENNReal.ofReal (1 / 4)
  swap
  · exact (ENNReal.ofReal_le_ofReal hcε4).trans (not_le.mp h14).le
  have hetop : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h14
  -- Every radius `ε ∈ (0, 1/4]` with `e ≤ ε` satisfies `ε^{-D/s} ≲ N² L² log N`, i.e.
  -- `ε ≥ c ε_{N,L}`.
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → e ≤ ENNReal.ofReal ε →
      c * approxRate s D N L ≤ ε := by
    intro ε hε0' hε4 hεe
    have hR := two_le_rateBase hN hL
    have hinv := Real.rpow_le_rpow_of_nonpos (by positivity) (hC N L hN hL ε hε0' hε4 hεe)
      (z := -s / D) (by rw [neg_div]; exact neg_nonpos.2 (div_pos hs hD').le)
    rw [← Real.rpow_mul hε0'.le, show -((D : ℝ) / s) * (-s / D) = 1 by field_simp,
      Real.rpow_one, Real.mul_rpow hC0.le (by linarith)] at hinv
    calc c * approxRate s D N L ≤ C ^ (-s / D) * approxRate s D N L := by
          gcongr
          exact min_le_right _ _
      _ ≤ ε := hinv
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hetop)
  rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | h0
  · -- `e = 0`: Lemma C.1 needs a positive radius, so run the argument at `c ε_{N,L} / 2 ≥ e`.
    have h := key (c * approxRate s D N L / 2) (by positivity) (by linarith) (by
      rw [← ENNReal.ofReal_toReal hetop, ← h0]
      exact ENNReal.ofReal_le_ofReal (by positivity))
    linarith
  · exact key _ h0 (ENNReal.toReal_le_of_le_ofReal (by norm_num) h14)
      (ENNReal.ofReal_toReal hetop).ge

end Papers.arxiv_2610_22693
