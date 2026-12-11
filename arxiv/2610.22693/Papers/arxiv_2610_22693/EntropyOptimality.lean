/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.LowerBound
public import Papers.arxiv_2610_22693.Main
import Papers.arxiv_2610_22693.Rate

/-!
# Entropy optimality (arXiv:2610.22693v1, Corollary 3.3)

The network class `𝓕^{N,L} = 𝓕_{D,1}(AN, AL, 1)` of Theorem 3.1 has, at scale `ε_{N,L}`, the
smallest metric entropy (up to constants) among all classes that approximate the Hölder ball
to accuracy `C ε_{N,L}`; both are of order `N² L² log N`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_22693

/-- Covering numbers are antitone in the radius. -/
private lemma coveringNumber_anti {D : ℕ} {ε δ : ℝ} (h : ε ≤ δ) (F : Set ((Fin D → ℝ) → ℝ)) :
    coveringNumber δ F ≤ coveringNumber ε F := by
  unfold coveringNumber
  refine le_iInf₂ fun G hG ↦ iInf₂_le G fun f hf ↦ ?_
  obtain ⟨g, hg, hd⟩ := hG f hf
  exact ⟨g, hg, hd.trans (ENNReal.ofReal_le_ofReal h)⟩

private lemma log_inv_approxRate (s : ℝ) (D : ℕ) {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    Real.log (1 / approxRate s D N L) =
      s / D * Real.log ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) := by
  unfold approxRate
  rw [one_div, Real.log_inv, Real.log_rpow (by linarith [two_le_rateBase hN hL])]
  ring

private lemma log_rateBase_le {N L : ℕ} (hN : 2 ≤ N) (hL : 1 ≤ L) :
    Real.log ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) ≤ 3 * Real.log N + 2 * L := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hL0 : (0 : ℝ) < L := by positivity
  have hlogN : 0 < Real.log N := by linarith [half_le_log hN]
  rw [Real.log_mul (by positivity) hlogN.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have h1 : Real.log (Real.log N) ≤ Real.log N :=
    (Real.log_le_sub_one_of_pos hlogN).trans (by linarith)
  have h2 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  push_cast
  linarith

/-- The covering bound for `𝓕_{D,1}(AN, AL, 1)` at `ε_{N,L}` is `O(N² L² log N)`. -/
private lemma netBound_le {s : ℝ} (hs : 0 < s) (D : ℕ) {A : ℕ} (hA : 0 < A) {N L : ℕ}
    (hN : 2 ≤ N) (hL : 1 ≤ L) :
    ((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) ^ 2 * Real.log ((A * N : ℕ) * 1) +
        ((A * N : ℕ) : ℝ) ^ 2 * ((A * L : ℕ) : ℝ) * Real.log (1 / approxRate s D N L) ≤
      ((A : ℝ) ^ 4 * (1 + 2 * Real.log A) + (A : ℝ) ^ 3 * (7 * (s / D))) *
        ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) := by
  rw [log_inv_approxRate s D hN hL]
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hN0 : (0 : ℝ) < N := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogN := half_le_log hN
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hsD : 0 ≤ s / D := by positivity
  have hR := log_rateBase_le hN hL
  push_cast
  rw [mul_one, Real.log_mul (by positivity) hN0.ne']
  set lg := Real.log (N : ℝ)
  set a : ℝ := (A : ℝ)
  set n : ℝ := (N : ℝ)
  set l : ℝ := (L : ℝ)
  have hP : 0 ≤ n ^ 2 * l ^ 2 := by positivity
  have h1 : Real.log a * (n ^ 2 * l ^ 2) ≤ 2 * Real.log a * (n ^ 2 * l ^ 2 * lg) := by
    have : n ^ 2 * l ^ 2 ≤ 2 * (n ^ 2 * l ^ 2 * lg) := by nlinarith
    nlinarith
  have h2 : n ^ 2 * l * (s / D * Real.log (n ^ 2 * l ^ 2 * lg)) ≤
      n ^ 2 * l * (s / D * (3 * lg + 2 * l)) := by gcongr
  have h3 : n ^ 2 * l * lg ≤ n ^ 2 * l ^ 2 * lg := by
    have : l ≤ l ^ 2 := by nlinarith
    have : 0 ≤ n ^ 2 * lg := by positivity
    nlinarith
  have h4 : n ^ 2 * l * (s / D * (3 * lg + 2 * l)) ≤ 7 * (s / D) * (n ^ 2 * l ^ 2 * lg) := by
    have e : n ^ 2 * l * (s / D * (3 * lg + 2 * l)) =
        s / D * (3 * (n ^ 2 * l * lg) + 2 * (n ^ 2 * l ^ 2)) := by ring
    rw [e]
    have : n ^ 2 * l ^ 2 ≤ 2 * (n ^ 2 * l ^ 2 * lg) := by nlinarith
    have : 3 * (n ^ 2 * l * lg) + 2 * (n ^ 2 * l ^ 2) ≤ 7 * (n ^ 2 * l ^ 2 * lg) := by linarith
    calc s / D * (3 * (n ^ 2 * l * lg) + 2 * (n ^ 2 * l ^ 2))
        ≤ s / D * (7 * (n ^ 2 * l ^ 2 * lg)) := by gcongr
      _ = 7 * (s / D) * (n ^ 2 * l ^ 2 * lg) := by ring
  have ha3 : 0 ≤ a ^ 3 := by positivity
  have ha4 : 0 ≤ a ^ 4 := by positivity
  have e1 : (a * n) ^ 2 * (a * l) ^ 2 * (Real.log a + lg) =
      a ^ 4 * (Real.log a * (n ^ 2 * l ^ 2) + n ^ 2 * l ^ 2 * lg) := by ring
  have e2 : (a * n) ^ 2 * (a * l) * (s / D * Real.log (n ^ 2 * l ^ 2 * lg)) =
      a ^ 3 * (n ^ 2 * l * (s / D * Real.log (n ^ 2 * l ^ 2 * lg))) := by ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left (h2.trans h4) ha3
  have := mul_le_mul_of_nonneg_left
    (add_le_add_right h1 (n ^ 2 * l ^ 2 * lg)) ha4
  nlinarith

/-- Corollary 3.3 (entropy optimality) for arbitrary constants `A ≥ 1`, `C ≥ 1`, in particular
for the constants `A`, `C` of Theorem 3.1. There is `c > 0` such that for all `N ≥ 2`, `L ≥ 1`
with `C ε_{N,L} < 1/4`, writing `𝓕^{N,L} = 𝓕_{D,1}(AN, AL, 1)`:
* `log 𝒩(ε_{N,L}, 𝓕^{N,L}, ‖·‖_∞) ≤ c N² L² log N`;
* every class `𝓖` approximating `𝓗₁^s([0,1]^D)` to accuracy `C ε_{N,L}` has
  `log 𝒩(ε_{N,L}, 𝓖, ‖·‖_∞) ≥ c⁻¹ N² L² log N`.

When `𝓕^{N,L}` itself approximates `𝓗₁^s([0,1]^D)` to accuracy `C ε_{N,L}`, as it does for the
constants of Theorem 3.1, these give the paper's
`log 𝒩(ε_{N,L}, 𝓕^{N,L}, ‖·‖_∞) ≍ inf_𝓖 log 𝒩(ε_{N,L}, 𝓖, ‖·‖_∞)`. -/
theorem entropyOptimality_of_constants (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) (A : ℕ)
    (hA : 0 < A) (C : ℝ) (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ N L : ℕ, 2 ≤ N → 1 ≤ L → C * approxRate s D N L < 1 / 4 →
      metricEntropy (approxRate s D N L) (netFns D (A * N) (A * L) 1) ≤
          ((c * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) : ℝ) : EReal) ∧
      ∀ G : Set ((Fin D → ℝ) → ℝ),
        approxError (holderClass s 1 (0 : Fin D → ℝ) 1) G ≤
            ENNReal.ofReal (C * approxRate s D N L) →
          ((c⁻¹ * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) : ℝ) : EReal) ≤
            metricEntropy (approxRate s D N L) G := by
  obtain ⟨cH, hcH, hH⟩ := holderClass_metricEntropy_ge s hs D hD
  obtain ⟨cN, hcN, hNet⟩ := netFns_metricEntropy_le D hD
  set c₁ : ℝ := cN * ((A : ℝ) ^ 4 * (1 + 2 * Real.log A) + (A : ℝ) ^ 3 * (7 * (s / D)))
  set c₂ : ℝ := cH * (3 * C) ^ (-((D : ℝ) / s))
  have hc₂ : 0 < c₂ := mul_pos hcH (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨max c₁ c₂⁻¹, lt_of_lt_of_le (inv_pos.2 hc₂) (le_max_right _ _),
    fun N L hN hL hCε ↦ ⟨?_, ?_⟩⟩
  · have hε := approxRate_pos s D hN hL
    have hε1 := approxRate_lt_one s hs D hD N L hN hL
    have hR : 0 ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N := by
      linarith [two_le_rateBase hN hL]
    have hAN : 2 ≤ A * N := by nlinarith
    have hAL : 1 ≤ A * L := Nat.mul_le_mul hA hL
    refine (hNet (A * N) (A * L) 1 _ hAN hAL le_rfl hε hε1).trans ?_
    refine EReal.coe_le_coe_iff.2 ?_
    calc _ ≤ cN * (((A : ℝ) ^ 4 * (1 + 2 * Real.log A) + (A : ℝ) ^ 3 * (7 * (s / D))) *
            ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N)) := by
          gcongr
          exact netBound_le hs D hA hN hL
      _ = c₁ * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · intro G hG
    have hε := approxRate_pos s D hN hL
    have hR : 0 ≤ (N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N := by
      linarith [two_le_rateBase hN hL]
    have hCε0 : 0 < C * approxRate s D N L := by positivity
    have h1 := coveringNumber_le_of_approxError hCε0 hG
    have h2 := coveringNumber_anti (le_mul_of_one_le_left hε.le hC) G
    have h3 := hH (3 * (C * approxRate s D N L)) (by positivity) (by linarith)
    refine le_trans ?_ (h3.trans (ENNReal.log_le_log (h1.trans h2)))
    refine EReal.coe_le_coe_iff.2 ?_
    rw [← mul_assoc 3 C, Real.mul_rpow (by positivity) hε.le, approxRate_rpow s hs D hD hN hL,
      ← mul_assoc cH]
    calc (max c₁ c₂⁻¹)⁻¹ * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N)
        ≤ c₂⁻¹⁻¹ * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) := by
          gcongr
          exact le_max_right _ _
      _ = _ := by rw [inv_inv]

/-- Corollary 3.3 (entropy optimality). There are `A`, `C ≥ 1` and `c > 0` such that for all
`N ≥ 2`, `L ≥ 1` with `C ε_{N,L} < 1/4`, writing `𝓕^{N,L} = 𝓕_{D,1}(AN, AL, 1)`:
* `𝓕^{N,L}` approximates `𝓗₁^s([0,1]^D)` to accuracy `C ε_{N,L}` (so it is one of the classes
  the infimum in the corollary ranges over);
* `log 𝒩(ε_{N,L}, 𝓕^{N,L}, ‖·‖_∞) ≤ c N² L² log N`;
* every class `𝓖` approximating `𝓗₁^s([0,1]^D)` to accuracy `C ε_{N,L}` has
  `log 𝒩(ε_{N,L}, 𝓖, ‖·‖_∞) ≥ c⁻¹ N² L² log N`.

Together these give the paper's
`log 𝒩(ε_{N,L}, 𝓕^{N,L}, ‖·‖_∞) ≍ inf_𝓖 log 𝒩(ε_{N,L}, 𝓖, ‖·‖_∞)`. The proof takes `A` and `C`
from Theorem 3.1; `entropyOptimality_of_constants` states the bounds for any `A` and `C`. -/
theorem entropyOptimality (s : ℝ) (hs : 0 < s) (D : ℕ) (hD : 1 ≤ D) :
    ∃ (A : ℕ) (C c : ℝ), 0 < A ∧ 1 ≤ C ∧ 0 < c ∧ ∀ N L : ℕ, 2 ≤ N → 1 ≤ L →
      C * approxRate s D N L < 1 / 4 →
      approxError (holderClass s 1 (0 : Fin D → ℝ) 1) (netFns D (A * N) (A * L) 1) ≤
          ENNReal.ofReal (C * approxRate s D N L) ∧
      metricEntropy (approxRate s D N L) (netFns D (A * N) (A * L) 1) ≤
          ((c * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) : ℝ) : EReal) ∧
      ∀ G : Set ((Fin D → ℝ) → ℝ),
        approxError (holderClass s 1 (0 : Fin D → ℝ) 1) G ≤
            ENNReal.ofReal (C * approxRate s D N L) →
          ((c⁻¹ * ((N : ℝ) ^ 2 * (L : ℝ) ^ 2 * Real.log N) : ℝ) : EReal) ≤
            metricEntropy (approxRate s D N L) G := by
  obtain ⟨A, C, hA, hC, happrox⟩ := approximation s hs D hD
  obtain ⟨c, hc, h⟩ := entropyOptimality_of_constants s hs D hD A hA C hC
  exact ⟨A, C, c, hA, hC, hc, fun N L hN hL hCε ↦
    ⟨approxError_netFns_le (happrox N L hN hL), h N L hN hL hCε⟩⟩

end Papers.arxiv_2610_22693
