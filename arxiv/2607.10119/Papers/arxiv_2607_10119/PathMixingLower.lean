module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Papers.arxiv_2607_10119.Concentration
public import Papers.arxiv_2607_10119.PathHistoryMixing
import Papers.arxiv_2607_10119.PathHistoryVariance
import Papers.arxiv_2607_10119.PathStationaryVariance
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Logarithmic lower bound on WSK mixing on paths

The dyadic mean gap and the two concentration bounds give a lower bound on the
total variation distance at a time proportional to the logarithm of the path size.
-/

namespace Papers.arxiv_2607_10119

public section

open SimpleGraph Cslib.Probability Cslib.Probability.PMF
open scoped Cslib.Probability.PMF

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Quantitative total variation lower bound from the alternating initial coloring. -/
theorem totalVariation_wskPath_lower {n : ℕ} [Nonempty ((pathGraph (n + 2)).Coloring C)]
    (a b : C) (hab : a ≠ b) (hq : 3 ≤ Fintype.card C) (t : ℕ) :
    1 - 4 * (t + 3 : ℝ) * ((Fintype.card C).choose 2 : ℝ) ^ 2 * (4 : ℝ) ^ t / (n + 1) ≤
      totalVariation (((wskMarkovChain (C := C) (pathGraph (n + 2)) (by omega)) ^ t)
        (pathAlternatingColoring n a b hab))
        (uniformOfFintype ((pathGraph (n + 2)).Coloring C)) := by
  classical
  let T : WSKColorPair C := ⟨{a, b}, Finset.card_pair hab⟩
  let : Fintype (WSKColorPair C) := Fintype.ofFinite _
  let : Nonempty (WSKColorPair C) := ⟨T⟩
  let μ := uniformOfFintype ((pathGraph (n + 2)).Coloring C)
  let σ := pathAlternatingColoring n a b hab
  let κ (η : Fin t → WSKColorPair C) := wskColorPairHistory σ (List.ofFn η)
  let p := uniformOfFintype (Fin t → WSKColorPair C)
  let Y := pathEdgeColorFrequency (n := n) T
  let M : ℝ := n + 1
  let Q : ℝ := (Fintype.card C).choose 2
  let δ : ℝ := 1 / ((2 : ℝ) ^ t * Q)
  have hQ : 0 < Q := by
    dsimp [Q]
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ Fintype.card C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hmean : expectation μ Y = 1 / Q := expectation_uniform_pathEdgeColorFrequency T
  have hgap (η : Fin t → WSKColorPair C) : δ ≤ |expectation (κ η) Y - 1 / Q| := by
    have h := wskColorPairHistory_pathFrequency_gap (n := n) a b hab (List.ofFn η) T hq
    simpa only [List.length_ofFn] using h
  have hvar (η : Fin t → WSKColorPair C) : variance (κ η) Y ≤ (t : ℝ) / M := by
    have h := variance_wskColorPairHistory_pathEdgeColorFrequency σ (List.ofFn η) T
    simpa only [List.length_ofFn] using h
  have hstat : variance μ Y ≤ 3 / M := variance_uniform_pathEdgeColorFrequency a b hab hq
  have hlo := totalVariation_lower_bound_of_conditional_gaps p κ μ Y (1 / Q) δ ((t : ℝ) / M)
    hδ hmean (fun η _ ↦ hgap η) (fun η _ ↦ hvar η)
  rw [wskMarkovChain_pow_eq_uniformHistory (by omega : 2 ≤ Fintype.card C) σ t]
  change _ ≤ totalVariation (p.bind κ) μ
  have hp : ((2 : ℝ) ^ t) ^ 2 = (4 : ℝ) ^ t := by
    rw [pow_two, ← mul_pow]
    norm_num
  have hpos : 0 < (2 : ℝ) ^ t := by positivity
  change 1 - 4 * (t + 3 : ℝ) * Q ^ 2 * (4 : ℝ) ^ t / M ≤ _
  calc
    _ = 1 - ((t : ℝ) / M + 3 / M) / (δ / 2) ^ 2 := by
      rw [← hp]
      dsimp only [δ]
      field_simp [hM.ne', hQ.ne', hpos.ne']
      ring
    _ ≤ 1 - ((t : ℝ) / M + variance μ Y) / (δ / 2) ^ 2 :=
      sub_le_sub_left
        (div_le_div_of_nonneg_right (add_le_add (le_refl _) hstat) (sq_nonneg _)) _
    _ ≤ _ := hlo

private theorem sq_natCast_le_four_pow (t : ℕ) : (t : ℝ) ^ 2 ≤ (4 : ℝ) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    by_cases ht : t = 0
    · subst t
      norm_num
    have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
    have hs : ((t : ℝ) + 1) ^ 2 ≤ (2 * (t : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [Nat.cast_succ, pow_succ (4 : ℝ) t]
    nlinarith

/-- Theorem 1.13. The discrete mixing time is at least a positive constant times
the logarithm of the number of vertices, for all sufficiently large paths. -/
theorem wsk_path_mixingTime_log_lower (hq : 3 ≤ Fintype.card C) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      letI : Nonempty ((pathGraph (n + 2)).Coloring C) :=
        pathColoring_nonempty (n + 2) (by omega)
      (⌈c * Real.log (n + 2)⌉₊ : ℕ∞) ≤
        (wskMarkovChain (C := C) (pathGraph (n + 2)) (by omega)).mixingTime
          (uniformOfFintype ((pathGraph (n + 2)).Coloring C)) (1 / 4) := by
  let Q : ℕ := (Fintype.card C).choose 2
  let T : ℕ := 64 * Q ^ 2 + 2
  let c : ℝ := 1 / (2 * Real.log 16)
  have hlog : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, 16 ^ T, ?_⟩
  intro n hn
  let : Nonempty ((pathGraph (n + 2)).Coloring C) := pathColoring_nonempty (n + 2) (by omega)
  let t := Nat.log 16 (n + 1)
  have hT : T ≤ t := Nat.le_log_of_pow_le (by decide) (hn.trans (Nat.le_succ n))
  have ht₁ : (1 : ℝ) ≤ t := by
    exact_mod_cast (show 1 ≤ t by dsimp [T] at hT; omega)
  have htQ : 32 * (Q : ℝ) ^ 2 ≤ t := by
    have hn : 32 * Q ^ 2 ≤ t := calc
      _ ≤ T := by dsimp [T]; omega
      _ ≤ _ := hT
    exact_mod_cast hn
  have hpow : (4 : ℝ) ^ t * (4 : ℝ) ^ t ≤ n + 1 := by
    rw [← mul_pow]
    norm_num
    exact_mod_cast Nat.pow_log_le_self 16 (Nat.succ_ne_zero n)
  have h4 : 0 < (4 : ℝ) ^ t := by positivity
  have hratio : (4 : ℝ) ^ t / (n + 1) ≤ 1 / (4 : ℝ) ^ t := by
    apply (div_le_div_iff₀ (by positivity) h4).mpr
    simpa only [one_mul] using hpow
  have hfactor : 4 * (t + 3 : ℝ) * (Q : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 / 2 := by
    have hu : (t + 3 : ℝ) ≤ 4 * t := by linarith
    calc
      _ ≤ (4 * (4 * t) : ℝ) * (Q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (sq_nonneg _)
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right htQ (by positivity : (0 : ℝ) ≤ t)]
  have herror : 4 * (t + 3 : ℝ) * (Q : ℝ) ^ 2 * (4 : ℝ) ^ t / (n + 1) ≤ 1 / 2 := by
    calc
      _ = (4 * (t + 3 : ℝ) * (Q : ℝ) ^ 2) * ((4 : ℝ) ^ t / (n + 1)) := by ring
      _ ≤ (4 * (t + 3 : ℝ) * (Q : ℝ) ^ 2) * (1 / (4 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ ≤ ((t : ℝ) ^ 2 / 2) * (1 / (4 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ ≤ _ := by
        rw [mul_one_div]
        apply (div_le_iff₀ h4).mpr
        linarith [sq_natCast_le_four_pow t]
  let : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  let σ := pathAlternatingColoring n a b hab
  let P := wskMarkovChain (C := C) (pathGraph (n + 2)) (by omega)
  let μ := uniformOfFintype ((pathGraph (n + 2)).Coloring C)
  have htv : 1 - 4 * (t + 3 : ℝ) * (Q : ℝ) ^ 2 * (4 : ℝ) ^ t / (n + 1) ≤
      dist ((P ^ t) σ) μ := totalVariation_wskPath_lower a b hab hq t
  have hfar : (1 / 4 : ℝ) < P.distToStationary μ t := by
    apply lt_of_lt_of_le _ (htv.trans (P.dist_le_distToStationary μ t σ))
    linarith
  have hmix : (t : ℕ∞) < P.mixingTime μ (1 / 4) := by
    apply lt_of_not_ge
    intro hle
    have hπ : P.IsStationary μ := wskMarkovChain_stationary (by omega)
    exact (not_le_of_gt hfar) ((hπ.mixingTime_le_iff (1 / 4) t).mp hle)
  have hnlog : Real.log (n + 2 : ℝ) ≤ ((t : ℝ) + 1) * Real.log 16 := by
    have hnat : n + 2 ≤ 16 ^ (t + 1) := by
      have hstrict := Nat.lt_pow_succ_log_self (by decide : 1 < 16) (n + 1)
      change n + 1 < 16 ^ (t + 1) at hstrict
      omega
    have hcast : (n + 2 : ℝ) ≤ (16 : ℝ) ^ (t + 1) := by exact_mod_cast hnat
    calc
      _ ≤ Real.log ((16 : ℝ) ^ (t + 1)) := Real.log_le_log (by positivity) hcast
      _ = _ := by rw [Real.log_pow, Nat.cast_succ]
  have hct : c * Real.log (n + 2) ≤ t := by
    have hmul : ((t : ℝ) + 1) * Real.log 16 ≤ (2 * t : ℝ) * Real.log 16 :=
      mul_le_mul_of_nonneg_right (by linarith) hlog.le
    calc
      _ = Real.log (n + 2) / (2 * Real.log 16) := by dsimp [c]; ring
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith [hnlog.trans hmul]
  exact (ENat.natCast_le_natCast.mpr (Nat.ceil_le.mpr hct)).trans hmix.le

/-- Theorem 1.13 with the strict total variation threshold of Section 2.3. -/
theorem wsk_path_strictMixingTime_log_lower (hq : 3 ≤ Fintype.card C) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      letI : Nonempty ((pathGraph (n + 2)).Coloring C) :=
        pathColoring_nonempty (n + 2) (by omega)
      (⌈c * Real.log (n + 2)⌉₊ : ℕ∞) ≤
        strictMixingTime (wskMarkovChain (C := C) (pathGraph (n + 2)) (by omega))
          (uniformOfFintype ((pathGraph (n + 2)).Coloring C)) (1 / 4) := by
  obtain ⟨c, hc, N, hN⟩ := wsk_path_mixingTime_log_lower hq
  exact ⟨c, hc, N, fun n hn ↦ (hN n hn).trans (mixingTime_le_strictMixingTime _ _ _)⟩

end

end Papers.arxiv_2607_10119
