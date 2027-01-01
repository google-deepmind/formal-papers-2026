module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Sharp Spectral Moments for Absolutely PPT Qutrit-Qudit States",
Hexagon 2612.05292v1 (2026), https://hexagonmath.org/2612.05292v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/appt-spectral-moments/tree/dbaa12c30323a2c845c8b9e7432143196b185ff9
-/

public import Papers.appt_spectral_moments.Defs
public import Papers.appt_spectral_moments.Switching
public import Papers.appt_spectral_moments.AllRaysEngine2
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-!
# Sharpness

Part of the Lean 4 formalization of `other/appt-spectral-moments` (Hexagon `2612.05292v1`).
-/

namespace Papers.appt_spectral_moments

@[expose] public section

namespace APPTAllP

open scoped BigOperators
open Matrix Filter Topology

/-! ### 1. The Spurious Non-APPT Vertex `z* = (0, 3, 0, 0, 0, 0, 0, 0, 2) ∈ C₅ \ C₆` -/

/-- Integer gap vector of the non-APPT vertex `z* = (0, 3, 0, 0, 0, 0, 0, 0, 2)`. -/
def zStarVec : ZVec := ![0, 3, 0, 0, 0, 0, 0, 0, 2]

/-- Boundary 9-tuple of the normalized `z*` spectrum `(5, 5, 2^{d-2}) / (2d + 6)`. -/
noncomputable def bZStar (d : ℕ) : Fin 9 → ℝ :=
  ![5 / (2 * (d : ℝ) + 6), 5 / (2 * (d : ℝ) + 6), 2 / (2 * (d : ℝ) + 6),
    2 / (2 * (d : ℝ) + 6), 2 / (2 * (d : ℝ) + 6), 2 / (2 * (d : ℝ) + 6),
    2 / (2 * (d : ℝ) + 6), 2 / (2 * (d : ℝ) + 6), 2 / (2 * (d : ℝ) + 6)]

/-- `z*` satisfies ALL FIVE of Song's linear cuts (`arXiv:2612.27862v1`). -/
theorem zStar_in_C5 :
    0 ≤ cutEval cut1 (zToR zStarVec) ∧
    0 ≤ cutEval cut2 (zToR zStarVec) ∧
    0 ≤ cutEval cut3 (zToR zStarVec) ∧
    0 ≤ cutEval cut4 (zToR zStarVec) ∧
    0 ≤ cutEval cut5 (zToR zStarVec) := by
  simp [cutEval, cut1, cut2, cut3, cut4, cut5, zToR, zStarVec, Fin.sum_univ_succ]
  norm_num

/-- `z*` STRICTLY VIOLATES our 6th cut `v₆ = (3, 2, 2)` (`cut6 · z* = -2 < 0`). -/
theorem zStar_violates_cut6 : cutEval cut6 (zToR zStarVec) = -2 := by
  simp [cutEval, cut6, zToR, zStarVec, Fin.sum_univ_succ]
  norm_num

/-- `z*` is NOT APPT (fails Hildebrand's `L₁ ≽ 0`) for EVERY dimension `d ≥ 9`. -/
theorem zStar_not_L1_psd (d : ℕ) (hd : 9 ≤ d) : ¬ (L1 (bZStar d)).PosSemidef := by
  intro hpsd
  have hq := hpsd.dotProduct_mulVec_nonneg wit6
  have hval : star wit6 ⬝ᵥ (L1 (bZStar d)).mulVec wit6 = -4 / (2 * (d : ℝ) + 6) := by
    simp [wit6, L1, bZStar, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hval] at hq
  have hneg : -4 / (2 * (d : ℝ) + 6) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by positivity)
  linarith

/-- Explicit negative eigenvector `(√2, 1, 1)` of `L₁(z*)` with eigenvalue `(4 - 3√2)/(2d + 6) <
    0`. -/
theorem zStar_L1_neg_eigenvector (d : ℕ) (hd : 9 ≤ d) :
    let v : Fin 3 → ℝ := ![Real.sqrt 2, 1, 1]
    (L1 (bZStar d)).mulVec v = ((4 - 3 * Real.sqrt 2) / (2 * (d : ℝ) + 6)) • v ∧
    (4 - 3 * Real.sqrt 2) / (2 * (d : ℝ) + 6) < 0 := by
  intro v
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · have hb : ∀ j : Fin 9,
    bZStar d j = (if j.val < 2 then (5 : ℝ) else 2) / (2 * (d : ℝ) + 6) := fun j => by
      fin_cases j <;> rfl
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L1, v, hb]
      field_simp [(by positivity : (2 : ℝ) * d + 6 ≠ 0)]; nlinarith [hsq]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L1, v, hb]
      field_simp [(by positivity : (2 : ℝ) * d + 6 ≠ 0)]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L1, v, hb]
      field_simp [(by positivity : (2 : ℝ) * d + 6 ≠ 0)]; ring
  · apply div_neg_of_neg_of_pos _ (by positivity)
    have h4 : (4 : ℝ) < 3 * Real.sqrt 2 := by
      have : (16 : ℝ) < (3 * Real.sqrt 2) ^ 2 := by nlinarith [hsq]
      nlinarith [Real.sqrt_nonneg 2]
    linarith

/-- Closed-form spectral moment of `z*` for any `d ≥ 9`, `3 ≤ k ≤ d - 6`, and real `p`. -/
theorem rayMoment_zStar_eq (d k : ℕ) (hd : 9 ≤ d) (hk1 : 3 ≤ k) (hk2 : k ≤ d - 6) (p : ℝ) :
    rayMoment rayZStar d k p =
      2 * (5 / (2 * (d : ℝ) + 6)) ^ p + ((d : ℝ) - 2) * (2 / (2 * (d : ℝ) + 6)) ^ p := by
  have htr : (rayTrace rayZStar d k : ℝ) = 2 * (d : ℝ) + 6 := by
    simp [rayTrace, rayZStar, posVec, Fin.sum_univ_succ]
    ring
  have hsuf : ∀ r : Fin 9, raySuf rayZStar r = ![5, 5, 2, 2, 2, 2, 2, 2, 2] r := by decide
  have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
  have hdk_cast : ((d - 5 - k : ℕ) : ℝ) = (d : ℝ) - 5 - (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  dsimp only [rayMoment]
  simp_rw [hsuf, htr]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
  dsimp [blockMult]
  rw [hk_cast, hdk_cast]
  push_cast
  ring

/-! ### 2. Exact Tie at `p = 2, n = 9` and Strict Violations BOTH Below AND Above `p = 2` -/

/-- At `p = 2, n = 9 (d = 27)`, `z*` achieves `1/24`, tying the APPT maximum `F_2(27, 9) = 1/24`
while strictly beating `A_2(27) = 35/841`. -/
theorem zStar_ties_p2_n9 :
    rayMoment rayZStar 27 3 2 = 1 / 24 ∧
    firstMoment 27 2 < 1 / 24 ∧
    ratioMoment 27 9 2 = 1 / 24 ∧
    (∀ k : ℕ, ratioMoment 27 k 2 ≤ 1 / 24) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rayMoment_zStar_eq 27 3 (by norm_num) (by norm_num) (by norm_num) 2]
    norm_num
  · norm_num [firstMoment]
  · norm_num [ratioMoment]
  · intro k
    have h := ratioMoment_le_GEnv (d := 27) (k := k) (p := 2) (by norm_num) (by norm_num)
    have hG : GEnv 2 / (27 : ℝ) ^ ((2 : ℝ) - 1) = 1 / 24 := by norm_num [GEnv]
    linarith

/-- Helper: exact algebraic identity `x ^ (3/2 : ℝ) = x * Real.sqrt x` for `x ≥ 0`. -/
private theorem rpow_three_halves {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  by_cases hx0 : x = 0
  · subst hx0; rw [Real.zero_rpow (by norm_num)]; simp
  · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [Real.rpow_add hpos, Real.rpow_one, Real.sqrt_eq_rpow]

/-- Exact violation of `K_5` BELOW `p = 2`: at `p = 3/2, n = 7 (d = 21)`, the non-APPT vertex `z*`
STRICTLY beats BOTH `λ^(1)(21)` and EVERY ratio-two spectrum `λ^(2)(21, k)` (`∀ k : ℕ`)! -/
theorem zStar_beats_APPT_below_p2 :
    firstMoment 21 (3 / 2) < rayMoment rayZStar 21 3 (3 / 2) ∧
    ∀ k : ℕ, ratioMoment 21 k (3 / 2) < rayMoment rayZStar 21 3 (3 / 2) := by
  -- Tight 4-digit rational brackets for √2, √3, √5, √21, √23 (all pure `nlinarith`!).
  have hsqrt2_lo : (14142 / 10000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_hi : Real.sqrt 2 < (14143 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt3_lo : (17320 / 10000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt3_hi : Real.sqrt 3 < (17321 / 10000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt5_lo : (22360 / 10000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt21_lo : (45825 / 10000 : ℝ) < Real.sqrt 21 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt23_lo : (47958 / 10000 : ℝ) < Real.sqrt 23 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  -- Lower bound `rayMoment rayZStar 21 3 (3/2) > 0.2287`:
  have hz_lb : (2287 / 10000 : ℝ) < rayMoment rayZStar 21 3 (3 / 2) := by
    rw [rayMoment_zStar_eq 21 3 (by norm_num) (by norm_num) (by norm_num) (3 / 2)]
    have h48 : (2 * ((21 : ℕ) : ℝ) + 6) = 48 := by norm_num
    have h19 : (((21 : ℕ) : ℝ) - 2) = 19 := by norm_num
    rw [h48, h19]
    rw [rpow_three_halves (by norm_num), rpow_three_halves (by norm_num)]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    have h1 : Real.sqrt (5 / 48 : ℝ) = Real.sqrt 5 / (4 * Real.sqrt 3) := by
      rw [Real.sqrt_div (by norm_num), show (48 : ℝ) = 16 * 3 by norm_num,
          Real.sqrt_mul (by norm_num), h16]
    have h2 : Real.sqrt (2 / 48 : ℝ) = Real.sqrt 2 / (4 * Real.sqrt 3) := by
      rw [Real.sqrt_div (by norm_num), show (48 : ℝ) = 16 * 3 by norm_num,
          Real.sqrt_mul (by norm_num), h16]
    rw [h1, h2]
    have hrew : 2 * (5 / 48 * (Real.sqrt 5 / (4 * Real.sqrt 3))) +
        19 * (2 / 48 * (Real.sqrt 2 / (4 * Real.sqrt 3))) =
        (10 * Real.sqrt 5 + 38 * Real.sqrt 2) / (192 * Real.sqrt 3) := by ring
    rw [hrew, lt_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨?_, ?_⟩
  · -- Upper bound `firstMoment 21 (3/2) < 0.2287`:
    have hf_ub : firstMoment 21 (3 / 2) < 2287 / 10000 := by
      dsimp only [firstMoment]
      have h23 : (((21 : ℕ) : ℝ) + 2) = 23 := by norm_num
      have h20 : (((21 : ℕ) : ℝ) - 1) = 20 := by norm_num
      rw [h23, h20, rpow_three_halves (by norm_num), rpow_three_halves (by norm_num),
          div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · -- Upper bound `GEnv (3/2) / √21 < 0.2287`,
    -- beating ALL `ratioMoment 21 k (3/2)` simultaneously!
    intro k
    have hle := ratioMoment_le_GEnv (d := 21) (k := k) (p := 3 / 2) (by norm_num) (by norm_num)
    have hG_ub : GEnv (3 / 2) / (21 : ℝ) ^ ((3 / 2 : ℝ) - 1) < 2287 / 10000 := by
      dsimp only [GEnv]
      have hsub : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
      have h2s : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := rpow_three_halves (by norm_num)
      have h32s : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) = 3 / 2 * Real.sqrt (3 / 2) :=
        rpow_three_halves (by norm_num)
      rw [hsub, h2s, h32s]
      have h2s_gt2 : (0 : ℝ) < 2 * Real.sqrt 2 - 2 := by linarith
      have h2s_gt1 : (0 : ℝ) < 2 * Real.sqrt 2 - 1 := by linarith
      rw [rpow_three_halves h2s_gt1.le,
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      -- Bound `Real.sqrt (2 * Real.sqrt 2 - 1) < 1.3524` and `0.9101 < Real.sqrt (2 * Real.sqrt 2
      -- - 2)`:
      have hA_ub : Real.sqrt (2 * Real.sqrt 2 - 1) < 13524 / 10000 := by
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith
      have hB_lb : (9101 / 10000 : ℝ) < Real.sqrt (2 * Real.sqrt 2 - 2) := by
        rw [Real.lt_sqrt (by norm_num)]; nlinarith
      have hhalf_ub : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have h32_lb : (12247 / 10000 : ℝ) < Real.sqrt (3 / 2 : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      rw [hhalf_ub]
      have hden_pos : 0 <
        (3 / 2 * Real.sqrt (3 / 2) * Real.sqrt (2 * Real.sqrt 2 - 2)) * Real.sqrt 21 := by
        positivity
      rw [div_div, div_lt_iff₀ hden_pos]
      have hnum_ub : 1 / Real.sqrt 2 * ((2 * Real.sqrt 2 - 1) * Real.sqrt (2 * Real.sqrt 2 - 1)) <
          17492 / 10000 := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
        nlinarith
      have hden_lb : (7655 / 1000 : ℝ) <
          (3 / 2 * Real.sqrt (3 / 2) * Real.sqrt (2 * Real.sqrt 2 - 2)) * Real.sqrt 21 := by
        have h1 : (1671 / 1000 : ℝ) <
          3 / 2 * Real.sqrt (3 / 2) * Real.sqrt (2 * Real.sqrt 2 - 2) := by
          nlinarith
        nlinarith
      nlinarith
    linarith

/-- Helper: self-contained derivative of `p ↦ a ^ p` for `a > 0`. -/
private theorem hasDerivAt_const_rpow' {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun p : ℝ => a ^ p) (a ^ x * Real.log a) x := by
  have h : (fun p : ℝ => a ^ p) = fun p => Real.exp (Real.log a * p) := by
    funext p; rw [Real.rpow_def_of_pos ha, mul_comm]
  rw [h]
  have hd : HasDerivAt (fun p : ℝ => Real.log a * p) (Real.log a) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.log a)
  have he := hd.exp
  rw [Real.rpow_def_of_pos ha]
  have heq : Real.exp (Real.log a * x) * Real.log a = Real.exp (Real.log a * x) * Real.log a :=
    rfl
  simpa only [mul_comm (Real.log a) x] using he

/-- Helper: positive derivative at `p0` of a function vanishing at `p0` implies strict positivity
    on `(p0, p0 + δ)`. -/
private theorem exists_pos_right_of_hasDerivAt_pos {f : ℝ → ℝ} {p0 d : ℝ}
    (hf0 : f p0 = 0) (hderiv : HasDerivAt f d p0) (hd : 0 < d) :
    ∃ δ > 0, ∀ p, p0 < p → p < p0 + δ → 0 < f p := by
  have hlim : Tendsto (slope f p0) (𝓝[≠] p0) (𝓝 d) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 d := Ioi_mem_nhds hd
  have hev := hlim.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun p hp1 hp2 => ?_⟩
  have hdist : dist p p0 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp1)]; linarith
  have hpos := hball hdist (ne_of_gt hp1)
  rw [slope_def_field, hf0, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hp1)] at hpos
  exact hpos

/-- Discovery A (Strict Violation of Song's 5-Cut Polytope `K_5` ABOVE `p = 2`!):
At `n = 9 (d = 27)`, `m_p(z*; 27)` and the continuous APPT envelope `G(p) / 27^(p-1)` tie at
`p = 2` (`1/24`), while their `p`-derivatives satisfy
`(d/dp) m_p(z*)|_{p=2} = -log(10800)/72 > -log(11664)/72 = (d/dp)(G(p)/27^(p-1))|_{p=2}`.
Hence there exists an open interval `(2, 2 + δ)` (`δ > 0`) on which `z* ∈ C₅ \ C₆` STRICTLY beats
BOTH `λ^(1)(27)` AND EVERY `λ^(2)(27, k)` (`∀ k : ℕ`)! -/
theorem zStar_beats_APPT_above_p2 :
    ∃ δ > 0, ∀ p : ℝ, 2 < p → p < 2 + δ →
      firstMoment 27 p < rayMoment rayZStar 27 3 p ∧
      ∀ k : ℕ, ratioMoment 27 k p < rayMoment rayZStar 27 3 p := by
  -- Define `f(p) = 2 * (1/12)^p + 25 * (1/30)^p` (= `rayMoment rayZStar 27 3 p`) and `g(p) = GEnv
  -- p / 27^(p-1)`.
  let f : ℝ → ℝ := fun p => 2 * (1 / 12 : ℝ) ^ p + 25 * (1 / 30 : ℝ) ^ p
  let g : ℝ → ℝ := fun p => GEnv p / (27 : ℝ) ^ (p - 1)
  have hf_eq : ∀ p : ℝ, rayMoment rayZStar 27 3 p = f p := fun p => by
    rw [rayMoment_zStar_eq 27 3 (by norm_num) (by norm_num) (by norm_num) p]
    dsimp only [f]
    have h1 : (5 : ℝ) / (2 * ((27 : ℕ) : ℝ) + 6) = 1 / 12 := by norm_num
    have h2 : (2 : ℝ) / (2 * ((27 : ℕ) : ℝ) + 6) = 1 / 30 := by norm_num
    have h3 : ((27 : ℕ) : ℝ) - 2 = 25 := by norm_num
    rw [h1, h2, h3]
  -- Derivative of `f` at `p = 2`:
  have hdf : HasDerivAt f (-(Real.log 10800) / 72) 2 := by
    have h1 : HasDerivAt (fun p : ℝ => (1 / 12 : ℝ) ^ p) ((1 / 12 : ℝ) ^ (2 : ℝ) *
      Real.log (1 / 12)) 2 :=
      hasDerivAt_const_rpow' (by norm_num) 2
    have h2 : HasDerivAt (fun p : ℝ => (1 / 30 : ℝ) ^ p) ((1 / 30 : ℝ) ^ (2 : ℝ) *
      Real.log (1 / 30)) 2 :=
      hasDerivAt_const_rpow' (by norm_num) 2
    have hcomb := (h1.const_mul 2).add (h2.const_mul 25)
    have hval : 2 * ((1 / 12 : ℝ) ^ (2 : ℝ) * Real.log (1 / 12)) +
        25 * ((1 / 30 : ℝ) ^ (2 : ℝ) * Real.log (1 / 30)) = -(Real.log 10800) / 72 := by
      have hlog1 : Real.log (1 / 12 : ℝ) = -Real.log 12 := by rw [one_div, Real.log_inv]
      have hlog2 : Real.log (1 / 30 : ℝ) = -Real.log 30 := by rw [one_div, Real.log_inv]
      have hlog3 : Real.log (10800 : ℝ) = Real.log 12 + 2 * Real.log 30 := by
        rw [show (10800 : ℝ) = 12 * (30 * 30) by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
        ring
      rw [hlog1, hlog2, hlog3]; norm_num; ring
    rwa [hval] at hcomb
  -- Derivative of `g(p) = GEnv p / 27^(p-1)` at `p = 2` via `log g`!
  -- Near `p = 2`, write `g p = exp (L p)` where
  -- `L p = (p - 1)*log(p - 1) + p*log(2^p - 1) - p*log p - (p - 1)*log(2^p - 2) - (p - 1)*log
  -- 27`.
  let L : ℝ → ℝ := fun p =>
    (p - 1) * Real.log (p - 1) + p * Real.log ((2 : ℝ) ^ p - 1) -
      p * Real.log p - (p - 1) * Real.log ((2 : ℝ) ^ p - 2) - (p - 1) * Real.log 27
  have hL_deriv : HasDerivAt L (-(Real.log 11664) / 3) 2 := by
    have hp_id : HasDerivAt (fun p : ℝ => p) 1 2 := hasDerivAt_id 2
    have hpm1 : HasDerivAt (fun p : ℝ => p - 1) 1 2 := hp_id.sub_const 1
    have hlog_pm1 : HasDerivAt (fun p : ℝ => Real.log (p - 1)) (1 / (2 - 1)) 2 := by
      simpa using hpm1.log (by norm_num)
    have hterm1 := hpm1.mul hlog_pm1
    have h2p : HasDerivAt (fun p : ℝ => (2 : ℝ) ^ p) ((2 : ℝ) ^ (2 : ℝ) * Real.log 2) 2 :=
      hasDerivAt_const_rpow' (by norm_num) 2
    have h2pm1 : HasDerivAt (fun p : ℝ => (2 : ℝ) ^ p - 1) ((2 : ℝ) ^ (2 : ℝ) * Real.log 2) 2 :=
      h2p.sub_const 1
    have hlog_2pm1 : HasDerivAt (fun p : ℝ => Real.log ((2 : ℝ) ^ p - 1))
        ((2 : ℝ) ^ (2 : ℝ) * Real.log 2 / ((2 : ℝ) ^ (2 : ℝ) - 1)) 2 :=
      h2pm1.log (by norm_num)
    have hterm2 := hp_id.mul hlog_2pm1
    have hlog_p : HasDerivAt (fun p : ℝ => Real.log p) (1 / 2) 2 := by
      simpa using hp_id.log (by norm_num)
    have hterm3 := hp_id.mul hlog_p
    have h2pm2 : HasDerivAt (fun p : ℝ => (2 : ℝ) ^ p - 2) ((2 : ℝ) ^ (2 : ℝ) * Real.log 2) 2 :=
      h2p.sub_const 2
    have hlog_2pm2 : HasDerivAt (fun p : ℝ => Real.log ((2 : ℝ) ^ p - 2))
        ((2 : ℝ) ^ (2 : ℝ) * Real.log 2 / ((2 : ℝ) ^ (2 : ℝ) - 2)) 2 :=
      h2pm2.log (by norm_num)
    have hterm4 := hpm1.mul hlog_2pm2
    have hterm5 := hpm1.mul_const (Real.log 27)
    have hall := (((hterm1.add hterm2).sub hterm3).sub hterm4).sub hterm5
    have hval : 1 * Real.log (2 - 1) + (2 - 1) * (1 / (2 - 1)) +
        (1 * Real.log ((2 : ℝ) ^ (2 : ℝ) - 1) +
          2 * ((2 : ℝ) ^ (2 : ℝ) * Real.log 2 / ((2 : ℝ) ^ (2 : ℝ) - 1))) -
        (1 * Real.log 2 + 2 * (1 / 2)) -
        (1 * Real.log ((2 : ℝ) ^ (2 : ℝ) - 2) +
          (2 - 1) * ((2 : ℝ) ^ (2 : ℝ) * Real.log 2 / ((2 : ℝ) ^ (2 : ℝ) - 2))) -
        1 * Real.log 27 = -(Real.log 11664) / 3 := by
      have hlog27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
        rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlog11664 : Real.log (11664 : ℝ) = 4 * Real.log 2 + 6 * Real.log 3 := by
        rw [show (11664 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (6 : ℕ) by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
        norm_num
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [h4, hlog27, hlog11664]
      norm_num [Real.log_one]
      ring
    rwa [hval] at hall
  have hdg : HasDerivAt g (-(Real.log 11664) / 72) 2 := by
    have hexp_d : HasDerivAt (fun p => Real.exp (L p)) (Real.exp (L 2) *
      (-(Real.log 11664) / 3)) 2 :=
      hL_deriv.exp
    have hg_eq_ev : g =ᶠ[𝓝 2] fun p => Real.exp (L p) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with p hp
      rw [Set.mem_Ioi] at hp
      have hp1 : 0 < p - 1 := by linarith
      have hp0 : 0 < p := by linarith
      have h2p : 2 < (2 : ℝ) ^ p := two_rpow_gt_two hp
      have h2pm1 : 0 < (2 : ℝ) ^ p - 1 := by linarith
      have h2pm2 : 0 < (2 : ℝ) ^ p - 2 := by linarith
      dsimp only [g, GEnv, L]
      rw [Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos h2pm1, Real.rpow_def_of_pos hp0,
          Real.rpow_def_of_pos h2pm2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 27)]
      rw [div_div, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    have hexpL2 : Real.exp (L 2) = 1 / 24 := by
      have hg2 : g 2 = 1 / 24 := by norm_num [g, GEnv]
      rw [← hg_eq_ev.eq_of_nhds, hg2]
    rw [hexpL2] at hexp_d
    have hdg' := hexp_d.congr_of_eventuallyEq hg_eq_ev
    have heq_d : (1 / 24 : ℝ) * (-Real.log 11664 / 3) = -Real.log 11664 / 72 := by ring
    rwa [heq_d] at hdg'
  have hdiff_d : HasDerivAt (fun p => f p - g p)
      ((Real.log 11664 - Real.log 10800) / 72) 2 := by
    have hsub := hdf.sub hdg
    have heq : -Real.log 10800 / 72 - -Real.log 11664 / 72 =
      (Real.log 11664 - Real.log 10800) / 72 := by ring
    rwa [heq] at hsub
  have hdiff_0 : f 2 - g 2 = 0 := by norm_num [f, g, GEnv]
  have hd_pos : 0 < (Real.log 11664 - Real.log 10800) / 72 := by
    have : Real.log 10800 < Real.log 11664 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  obtain ⟨δ1, hδ1, hfg⟩ := exists_pos_right_of_hasDerivAt_pos (f :=
    fun p => f p - g p) hdiff_0 hdiff_d hd_pos
  -- Also `firstMoment 27 p < f p` near `p = 2` by continuity (since `35/841 < 1/24`).
  have hcont : ContinuousAt (fun p => f p - firstMoment 27 p) 2 := by
    have hcf : ContinuousAt f 2 := hdf.continuousAt
    have hc1 : ContinuousAt (fun p : ℝ => firstMoment 27 p) 2 := by
      dsimp only [firstMoment]
      refine ContinuousAt.div ?_ ?_ (by positivity)
      · exact (continuousAt_const.rpow continuousAt_id (Or.inl
        (by norm_num))).add continuousAt_const
      · exact continuousAt_const.rpow continuousAt_id (Or.inl (by norm_num))
    exact hcf.sub hc1
  have hval0 : 0 < f 2 - firstMoment 27 2 := by norm_num [f, firstMoment]
  have hev1 := hcont.eventually (Ioi_mem_nhds hval0)
  rw [Metric.eventually_nhds_iff] at hev1
  obtain ⟨δ2, hδ2, hball2⟩ := hev1
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun p hp1 hp2 => ?_⟩
  rw [hf_eq p]
  refine ⟨?_, ?_⟩
  · have hdist : dist p 2 < δ2 := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp1)]; linarith [min_le_right δ1 δ2]
    have := hball2 hdist
    linarith
  · intro k
    have hfgp := hfg p hp1 (lt_of_lt_of_le hp2 (by linarith [min_le_left δ1 δ2]))
    have hle := ratioMoment_le_GEnv (d := 27) (k := k) (p := p) (by norm_num) (by linarith)
    dsimp only [g] at hfgp
    linarith

/-! ### 3. Genuine APPT Breakdown Near `p → 1⁺` (Von Neumann Entropy Limit at `n = 3`) -/

/-- Boundary 9-tuple of the genuine rank-deficient APPT spectrum `(1^8, 0) / 8` on `ℂ³ ⊗ ℂ³`. -/
noncomputable def bRankDef9 : Fin 9 → ℝ :=
  ![1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 0]

/-- Spectral moment `8 * (1/8)^p = 8^(1 - p)` of `(1^8, 0) / 8`. -/
noncomputable def rankDef9Moment (p : ℝ) : ℝ :=
  (8 : ℝ) ^ (1 - p)

/-- The rank-deficient spectrum `(1^8, 0) / 8` satisfies BOTH Hildebrand LMIs `L₁ ≽ 0` and `L₂ ≽
    0`! -/
theorem rankDef9_L1_L2_psd :
    (L1 bRankDef9).PosSemidef ∧ (L2 bRankDef9).PosSemidef := by
  have hL : L1 bRankDef9 = L2 bRankDef9 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L1, L2, bRankDef9]
  have h1 : (L1 bRankDef9).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [L1, bRankDef9]
    · intro x
      have hx : star x ⬝ᵥ (L1 bRankDef9).mulVec x =
          (1 / 4 : ℝ) * ((x 1) ^ 2 + (x 2) ^ 2) := by
        simp [L1, bRankDef9, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        ring
      rw [hx]
      positivity
  exact ⟨h1, hL ▸ h1⟩

/-- Discovery D (Genuine APPT Two-Family Breakdown Near `p → 1⁺`!):
On `ℂ³ ⊗ ℂ³` (`n = 3, d = 9`), the genuine APPT rank-deficient spectrum `(1^8, 0) / 8`
has strictly smaller von Neumann entropy (strictly larger `p`-derivative at `p = 1`) than BOTH
`λ^(1)(9)` (via `8^11 * 3^3 = 231928233984 < 285311670611 = 11^11`) AND `λ^(2)(9, 3)`
(via `64 < 72`). Hence there exists `δ > 0` such that for ALL `p ∈ (1, 1 + δ)`,
`(1^8, 0) / 8` STRICTLY beats BOTH `λ^(1)(9)` and ALL admissible `λ^(2)(9, k)` (`3 ≤ k ≤ 3`)! -/
theorem rankDef9_beats_two_families_near_1 :
    ∃ δ > 0, ∀ p : ℝ, 1 < p → p < 1 + δ →
      firstMoment 9 p < rankDef9Moment p ∧
      ∀ k : ℕ, 3 ≤ k → k ≤ 9 - 6 → ratioMoment 9 k p < rankDef9Moment p := by
  -- Derivative of `rankDef9Moment p = 8^(1 - p)` at `p = 1` is `-log 8`.
  have hd_rd : HasDerivAt rankDef9Moment (-Real.log 8) 1 := by
    have h1 : HasDerivAt (fun p : ℝ => 1 - p) (-1) 1 := (hasDerivAt_id 1).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ => (8 : ℝ) ^ x) ((8 : ℝ) ^ (1 - 1 : ℝ) * Real.log 8) (1 -
      1) :=
      hasDerivAt_const_rpow' (by norm_num) (1 - 1)
    have hc := h2.comp 1 h1
    have heq : (8 : ℝ) ^ (1 - 1 : ℝ) * Real.log 8 * -1 = -Real.log 8 := by norm_num
    rwa [heq] at hc
  -- Derivative of `firstMoment 9 p = (3^p + 8) / 11^p` at `p = 1` is `(3 log 3)/11 - log 11`.
  have hd_f1 : HasDerivAt (fun p => firstMoment 9 p) (3 * Real.log 3 / 11 - Real.log 11) 1 := by
    have hnum : HasDerivAt (fun p : ℝ => (3 : ℝ) ^ p + 8) ((3 : ℝ) ^ (1 : ℝ) * Real.log 3) 1 :=
      (hasDerivAt_const_rpow' (a := (3 : ℝ)) (by norm_num) 1).add_const 8
    have hden : HasDerivAt (fun p : ℝ => (11 : ℝ) ^ p) ((11 : ℝ) ^ (1 : ℝ) * Real.log 11) 1 :=
      hasDerivAt_const_rpow' (a := (11 : ℝ)) (by norm_num) 1
    have hq := hnum.div hden (by norm_num)
    have heq_fn : (fun p : ℝ => firstMoment 9 p) = fun p => ((3 : ℝ) ^ p + 8) / (11 : ℝ) ^ p := by
      funext p; dsimp only [firstMoment]; norm_num
    rw [heq_fn]
    have heq_d : ((3 : ℝ) ^ (1 : ℝ) * Real.log 3 * (11 : ℝ) ^ (1 : ℝ) - ((3 : ℝ) ^ (1 : ℝ) +
      8) * ((11 : ℝ) ^ (1 : ℝ) * Real.log 11)) /
        ((11 : ℝ) ^ (1 : ℝ)) ^ 2 = 3 * Real.log 3 / 11 - Real.log 11 := by
      norm_num; ring
    rwa [heq_d] at hq
  -- Derivative of `ratioMoment 9 3 p = (3 * 2^p + 6) / 12^p` at `p = 1` is `(log 2)/2 - log 12`.
  have hd_f2 : HasDerivAt (fun p => ratioMoment 9 3 p) (Real.log 2 / 2 - Real.log 12) 1 := by
    have hnum : HasDerivAt (fun p : ℝ => 3 * (2 : ℝ) ^ p +
      6) (3 * ((2 : ℝ) ^ (1 : ℝ) * Real.log 2)) 1 :=
      ((hasDerivAt_const_rpow' (a := (2 : ℝ)) (by norm_num) 1).const_mul 3).add_const 6
    have hden : HasDerivAt (fun p : ℝ => (12 : ℝ) ^ p) ((12 : ℝ) ^ (1 : ℝ) * Real.log 12) 1 :=
      hasDerivAt_const_rpow' (a := (12 : ℝ)) (by norm_num) 1
    have hq := hnum.div hden (by norm_num)
    have heq_fn : (fun p : ℝ => ratioMoment 9 3 p) =
      fun p => (3 * (2 : ℝ) ^ p + 6) / (12 : ℝ) ^ p := by
      funext p; dsimp only [ratioMoment]; norm_num
    rw [heq_fn]
    have heq_d : (3 * ((2 : ℝ) ^ (1 : ℝ) * Real.log 2) * (12 : ℝ) ^ (1 : ℝ) -
      (3 * (2 : ℝ) ^ (1 : ℝ) + 6) * ((12 : ℝ) ^ (1 : ℝ) * Real.log 12)) /
        ((12 : ℝ) ^ (1 : ℝ)) ^ 2 = Real.log 2 / 2 - Real.log 12 := by
      norm_num; ring
    rwa [heq_d] at hq
  -- Compare derivatives at `p = 1`:
  have hgap1 : 0 < (-Real.log 8) - (3 * Real.log 3 / 11 - Real.log 11) := by
    have hlt : Real.log ((8 : ℝ) ^ (11 : ℕ) * (3 : ℝ) ^ (3 : ℕ)) <
      Real.log ((11 : ℝ) ^ (11 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have hgap2 : 0 < (-Real.log 8) - (Real.log 2 / 2 - Real.log 12) := by
    have hlt : Real.log ((8 : ℝ) ^ (2 : ℕ) * (2 : ℝ)) < Real.log ((12 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlt
    push_cast at hlt
    linarith
  have h0_1 : rankDef9Moment 1 - firstMoment 9 1 = 0 := by norm_num [rankDef9Moment, firstMoment]
  have h0_2 : rankDef9Moment 1 - ratioMoment 9 3 1 = 0 := by
    norm_num [rankDef9Moment, ratioMoment]
  obtain ⟨δ1, hδ1, h1⟩ := exists_pos_right_of_hasDerivAt_pos (f :=
    fun p => rankDef9Moment p - firstMoment 9 p) h0_1 (hd_rd.sub hd_f1) hgap1
  obtain ⟨δ2, hδ2, h2⟩ := exists_pos_right_of_hasDerivAt_pos (f :=
    fun p => rankDef9Moment p - ratioMoment 9 3 p) h0_2 (hd_rd.sub hd_f2) hgap2
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun p hp1 hp2 => ⟨?_, ?_⟩⟩
  · have := h1 p hp1 (lt_of_lt_of_le hp2 (by linarith [min_le_left δ1 δ2]))
    linarith
  · intro k hk1 hk2
    have hk3 : k = 3 := by omega
    subst hk3
    have := h2 p hp1 (lt_of_lt_of_le hp2 (by linarith [min_le_right δ1 δ2]))
    linarith

end APPTAllP

end

end Papers.appt_spectral_moments
