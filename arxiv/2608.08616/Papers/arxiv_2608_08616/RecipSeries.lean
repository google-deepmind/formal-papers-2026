/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.CostedPMF

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2.1: Zero-Terminated Reciprocal Series (Algorithm 3 & Lemma 5.4)

This module formalizes **Algorithm 3** (`RecipEst`) and **Lemma 5.4**
(`lem:reciprocal-correctness`, Zero-terminated reciprocal series) in **Section 5.2.1** of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

1. `geomPMF`: geometric distribution on `ℕ` with failure probability `τ ∈ [0, 1)`, together with
   its mass lemmas and double-series interchange identities.
2. `RecipPair`, `recipIterPMF`, and `RecipIterMoments`: `j` independent nonzero iterations
   tracking `(partialSum, prod)` and exact moment/cost invariants (`recipIterPMF_moments`).
3. `recipSeriesInner` and `recipSeries_inner_spec`: `j` nonzero iterations followed by the
   terminating zero draw, packaged via `CostedMomentsEq`.
4. `recipSeriesPMF` (**Algorithm 3**, `RecipEst`), `RecipSeriesSpec`, and
   `recipSeriesPMF_correctness` (**Lemma 5.4**, `lem:reciprocal-correctness`): proves finite
   second moment and expected costs, `E[W] = (1 - r)⁻¹`,
   `E[W^2] = (1 + r) / ((1 - r) * (1 - M))`, `E[queries] = C_q / (1 - τ)`, and
   `E[steps] = (C_t + 1) / (1 - τ)`.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 1. Geometric Distribution and Double-Series Interchanges -/

section GeometricSeries

/-- Geometric distribution on `ℕ` with failure probability `τ ∈ [0, 1)`:
`j` has mass `τ ^ j * (1 - τ)`. -/
@[expose] noncomputable def geomPMF (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) : PMF ℕ :=
  ⟨fun j => ENNReal.ofReal (τ ^ j * (1 - τ)), by
    have hsum : HasSum (fun j : ℕ => τ ^ j * (1 - τ)) 1 := by
      have h := (hasSum_geometric_of_lt_one hτ0 hτ1).mul_right (1 - τ)
      rwa [inv_mul_cancel₀ (by linarith)] at h
    have h1 : ∑' j : ℕ, ENNReal.ofReal (τ ^ j * (1 - τ)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum.summable,
        hsum.tsum_eq, ENNReal.ofReal_one]
    rw [← h1]
    exact CompleteLattice.summable.hasSum⟩

lemma geomPMF_apply (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (j : ℕ) :
    geomPMF τ hτ0 hτ1 j = ENNReal.ofReal (τ ^ j * (1 - τ)) := rfl

lemma geomPMF_toReal (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (j : ℕ) :
    (geomPMF τ hτ0 hτ1 j).toReal = τ ^ j * (1 - τ) := by
  rw [geomPMF_apply]
  exact ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hτ0 j) (sub_nonneg.mpr hτ1.le))

lemma geomPMF_hasSum_one {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    HasSum (fun j : ℕ => τ ^ j * (1 - τ)) 1 := by
  have h1 := (hasSum_geometric_of_lt_one hτ0 hτ1).mul_right (1 - τ)
  rwa [inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt hτ1))] at h1

lemma geomPMF_hasSum_coe {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) :
    HasSum (fun j : ℕ => (τ ^ j * (1 - τ)) * (j : ℝ)) (τ / (1 - τ)) := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := τ) (by
    rw [Real.norm_of_nonneg hτ0]; exact hτ1)).mul_right (1 - τ)
  convert h1 using 1
  · ext j; ring
  · field_simp [sub_ne_zero.mpr (ne_of_gt hτ1)]

private lemma tsum_ennreal_ite_ge (k : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, if k ≤ j then f j else 0) = ∑' d : ℕ, f (k + d) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [tsum_eq_zero_add' (f := fun j => if k + 1 ≤ j then f j else 0) CompleteLattice.summable]
    have h0 : ¬(k + 1 ≤ 0) := by omega
    simp only [h0, ↓reduceIte, zero_add, Nat.succ_le_succ_iff]
    simpa only [Nat.add_right_comm k 1] using ih (fun j => f (j + 1))

private lemma hasSum_of_ennreal_tsum_eq {f : ℕ → ℝ} {L : ℝ}
    (hnn : ∀ j, 0 ≤ f j) (hL : 0 ≤ L)
    (h : ∑' j : ℕ, ENNReal.ofReal (f j) = ENNReal.ofReal L) :
    HasSum f L := by
  have hne : ∑' j : ℕ, ENNReal.ofReal (f j) ≠ ⊤ := h ▸ ENNReal.ofReal_ne_top
  have hsumm : Summable f :=
    (ENNReal.summable_toReal hne).congr fun j => ENNReal.toReal_ofReal (hnn j)
  have htsum : (∑' j : ℕ, f j) = L := by
    have hto := congrArg ENNReal.toReal h
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal hL] at hto
    rw [← hto]
    exact tsum_congr fun j => (ENNReal.toReal_ofReal (hnn j)).symm
  rw [← htsum]
  exact hsumm.hasSum

private lemma recipSeries_geom_swap1 {τ u : ℝ} (hτ_pos : 0 < τ) (hτ1 : τ < 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun j : ℕ => (τ ^ j * (1 - τ)) * ∑ h ∈ Finset.range (j + 1), (u / τ) ^ h)
      ((1 - u)⁻¹) := by
  have hτ0 : 0 ≤ τ := hτ_pos.le
  have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ1
  refine hasSum_of_ennreal_tsum_eq
    (fun j => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    (inv_nonneg.mpr (by linarith)) ?_
  have hstep1 : ∀ j : ℕ,
      ENNReal.ofReal ((τ ^ j * (1 - τ)) * ∑ h ∈ Finset.range (j + 1), (u / τ) ^ h) =
        ∑' h : ℕ,
          if h ≤ j then ENNReal.ofReal ((τ ^ j * (1 - τ)) * (u / τ) ^ h) else 0 := fun j => by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun h _ => by positivity)]
    rw [tsum_eq_sum (s := Finset.range (j + 1)) fun h hh => by
      have hgt : ¬h ≤ j := by rw [Finset.mem_range] at hh; omega
      simp only [hgt, ↓reduceIte]]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hle : h ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    simp only [hle, ↓reduceIte]
  simp_rw [hstep1]
  rw [tsum_comm]
  have hinner_h : ∀ h : ℕ,
      (∑' j : ℕ, if h ≤ j then ENNReal.ofReal ((τ ^ j * (1 - τ)) * (u / τ) ^ h) else 0) =
        ENNReal.ofReal (u ^ h) := fun h => by
    have hsum_d : HasSum (fun d : ℕ => (τ ^ (h + d) * (1 - τ)) * (u / τ) ^ h) (u ^ h) := by
      have hg := (hasSum_geometric_of_lt_one hτ0 hτ1).mul_right ((1 - τ) * u ^ h)
      convert hg using 1
      · ext d
        rw [pow_add, div_pow]
        have hτne : τ ^ h ≠ 0 := pow_ne_zero h (ne_of_gt hτ_pos)
        field_simp [hτne]
      · rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1τ_pos), one_mul]
    rw [tsum_ennreal_ite_ge h (fun j => ENNReal.ofReal ((τ ^ j * (1 - τ)) * (u / τ) ^ h)),
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_d.summable, hsum_d.tsum_eq]
  simp_rw [hinner_h]
  have hu_sum := hasSum_geometric_of_lt_one hu0 hu1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hu_sum.summable, hu_sum.tsum_eq]

private lemma recipSeries_geom_swap2_term_enn {τ r M : ℝ} (hτ_pos : 0 < τ) (hτ1 : τ < 1)
    (hr0 : 0 ≤ r) (hM0 : 0 ≤ M) (j : ℕ) :
    ENNReal.ofReal ((τ ^ j * (1 - τ)) *
      ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)) =
      ∑' p : ℕ × ℕ,
        if p.1 + p.2 + 1 ≤ j then
          ENNReal.ofReal ((τ ^ j * (1 - τ)) * (M / τ) ^ p.1 * (r / τ) ^ (p.2 + 1))
        else 0 := by
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1.le
  rw [tsum_prod', Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun h _ =>
    mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))]
  rw [tsum_eq_sum (s := Finset.range (j + 1)) fun h hh => by
    have hgt : j < h := by rw [Finset.mem_range] at hh; omega
    refine (tsum_congr fun m => ?_).trans tsum_zero
    have hcond : ¬h + m + 1 ≤ j := by omega
    simp only [hcond, ↓reduceIte]]
  refine Finset.sum_congr rfl fun h hh => ?_
  have hle : h ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  rw [← mul_assoc, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  rw [tsum_eq_sum (s := Finset.range (j - h)) fun m hm => by
    have hcond : ¬h + m + 1 ≤ j := by rw [Finset.mem_range] at hm; omega
    simp only [hcond, ↓reduceIte]]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hcond : h + m + 1 ≤ j := by rw [Finset.mem_range] at hm; omega
  simp only [hcond, ↓reduceIte]

private lemma recipSeries_geom_swap2_inner_enn {τ r M : ℝ} (hτ_pos : 0 < τ) (hτ1 : τ < 1)
    (hr0 : 0 ≤ r) (hM0 : 0 ≤ M) (p : ℕ × ℕ) :
    (∑' j : ℕ,
      if p.1 + p.2 + 1 ≤ j then
        ENNReal.ofReal ((τ ^ j * (1 - τ)) * (M / τ) ^ p.1 * (r / τ) ^ (p.2 + 1))
      else 0) =
      ENNReal.ofReal (M ^ p.1 * r ^ (p.2 + 1)) := by
  rcases p with ⟨h, m⟩
  have hτ0 : 0 ≤ τ := hτ_pos.le
  have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ1
  have hsum_d : HasSum (fun d : ℕ =>
      (τ ^ (h + m + 1 + d) * (1 - τ)) * (M / τ) ^ h * (r / τ) ^ (m + 1))
      (M ^ h * r ^ (m + 1)) := by
    have hg := (hasSum_geometric_of_lt_one hτ0 hτ1).mul_right ((1 - τ) * (M ^ h * r ^ (m + 1)))
    convert hg using 1
    · ext d
      have hexp : τ ^ (h + m + 1 + d) = τ ^ h * τ ^ (m + 1) * τ ^ d := by
        rw [show h + m + 1 + d = h + (m + 1) + d by omega, pow_add, pow_add]
      rw [hexp, div_pow, div_pow]
      have hτne1 : τ ^ h ≠ 0 := pow_ne_zero h (ne_of_gt hτ_pos)
      have hτne2 : τ ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (ne_of_gt hτ_pos)
      field_simp [hτne1, hτne2]
    · rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1τ_pos), one_mul]
  rw [tsum_ennreal_ite_ge (h + m + 1)
      (fun j => ENNReal.ofReal ((τ ^ j * (1 - τ)) * (M / τ) ^ h * (r / τ) ^ (m + 1))),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_d.summable, hsum_d.tsum_eq]

private lemma recipSeries_geom_swap2_double {τ r M : ℝ} (hτ_pos : 0 < τ) (hτ1 : τ < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hM0 : 0 ≤ M) (hM1 : M < 1) :
    HasSum (fun j : ℕ => (τ ^ j * (1 - τ)) *
      ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1))
      (r / ((1 - r) * (1 - M))) := by
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1.le
  refine hasSum_of_ennreal_tsum_eq
    (fun j => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)))
    (div_nonneg hr0 (mul_nonneg (by linarith) (by linarith))) ?_
  simp_rw [recipSeries_geom_swap2_term_enn hτ_pos hτ1 hr0 hM0]
  rw [tsum_comm]
  simp_rw [recipSeries_geom_swap2_inner_enn hτ_pos hτ1 hr0 hM0]
  rw [tsum_prod']
  have houter : ∀ h : ℕ, ∑' m : ℕ, ENNReal.ofReal (M ^ h * r ^ (m + 1)) =
      ENNReal.ofReal (M ^ h * (r * (1 - r)⁻¹)) := fun h => by
    have hs : HasSum (fun m : ℕ => M ^ h * r ^ (m + 1)) (M ^ h * (r * (1 - r)⁻¹)) := by
      have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (M ^ h * r)
      convert hg using 1
      · ext m; rw [pow_succ']; ring
      · ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq]
  simp_rw [houter]
  have hsM : HasSum (fun h : ℕ => M ^ h * (r * (1 - r)⁻¹)) (r / ((1 - r) * (1 - M))) := by
    have hg := (hasSum_geometric_of_lt_one hM0 hM1).mul_right (r * (1 - r)⁻¹)
    convert hg using 1
    field_simp [show (1 - r : ℝ) ≠ 0 by linarith, show (1 - M : ℝ) ≠ 0 by linarith]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsM.summable, hsM.tsum_eq]

private lemma recipSeries_geom_swap2 {τ r M : ℝ} (hτ_pos : 0 < τ) (hτ1 : τ < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hM0 : 0 ≤ M) (hM1 : M < 1) :
    HasSum (fun j : ℕ => (τ ^ j * (1 - τ)) *
      ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)))
      ((1 + r) / ((1 - r) * (1 - M))) := by
  have h1 := recipSeries_geom_swap1 hτ_pos hτ1 hM0 hM1
  have h2 := recipSeries_geom_swap2_double hτ_pos hτ1 hr0 hr1 hM0 hM1
  have hcomb := h1.add (h2.mul_left 2)
  convert hcomb using 1
  · ext j
    have hsplit : ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)) =
        (∑ h ∈ Finset.range (j + 1), (M / τ) ^ h) +
        2 * ∑ h ∈ Finset.range (j + 1),
          (M / τ) ^ h * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]; ring
  · field_simp [show (1 - r : ℝ) ≠ 0 by linarith, show (1 - M : ℝ) ≠ 0 by linarith]; ring

end GeometricSeries

/-! ### 2. Nonzero Iteration Distribution (`recipIterPMF`) and Moment Invariants -/

section RecipIterations

/-- Running partial sum `W_j` and running product `P_j` tracked across nonzero iterations of
**Algorithm 3 (`RecipEst`)**. -/
@[ext]
structure RecipPair where
  /-- Running partial sum `W_j = 1 + Y_1 + ... + Y_1 ... Y_j`. -/
  partialSum : ℝ
  /-- Running product `P_j = Y_1 ... Y_j`. -/
  prod : ℝ

/-- Iterated partial-sum/product distribution for `j` i.i.d. nonzero draws from `μ_nz`,
starting at `⟨1, 1⟩` with zero cost and charging one step per iteration. -/
@[expose] noncomputable def recipIterPMF (μ_nz : CostedPMF ℝ) : ℕ → CostedPMF RecipPair
  | 0 => costPure ⟨1, 1⟩
  | j + 1 =>
    costBind (recipIterPMF μ_nz j) fun wp =>
      costMap 1 (fun y => ⟨wp.partialSum + wp.prod * y, wp.prod * y⟩) μ_nz

/-- Exact moment and expected-cost invariants for `recipIterPMF μ_nz j` after `j` i.i.d. nonzero
draws from `μ_nz`. -/
structure RecipIterMoments (μ_nz : CostedPMF ℝ) (j : ℕ) : Prop where
  /-- Finite second moment of the running partial sum `W_j`. -/
  summable_partialSum_sq :
    Summable fun s : CostedOutcome RecipPair =>
      (recipIterPMF μ_nz j s).toReal * s.val.partialSum ^ 2
  /-- Finite second moment of the running product `P_j`. -/
  summable_prod_sq :
    Summable fun s : CostedOutcome RecipPair =>
      (recipIterPMF μ_nz j s).toReal * s.val.prod ^ 2
  /-- Finite expected oracle queries and time steps. -/
  finiteCost : HasFiniteCost (recipIterPMF μ_nz j)
  /-- Exact mean `E[W_j] = ∑_{h=0}^j a^h` with `a = E[Y | Y ≠ 0]`. -/
  mean_partialSum :
    pmfExp (recipIterPMF μ_nz j) (fun s => s.val.partialSum) =
      ∑ h ∈ Finset.range (j + 1), (pmfMean μ_nz) ^ h
  /-- Exact mean `E[P_j] = a^j`. -/
  mean_prod :
    pmfExp (recipIterPMF μ_nz j) (fun s => s.val.prod) = (pmfMean μ_nz) ^ j
  /-- Exact second moment `E[P_j^2] = b^j` with `b = E[Y^2 | Y ≠ 0]`. -/
  secondMoment_prod :
    pmfExp (recipIterPMF μ_nz j) (fun s => s.val.prod ^ 2) = (pmfSecondMoment μ_nz) ^ j
  /-- Exact cross moment `E[W_j P_j] = ∑_{h=0}^j b^h a^{j - h}`. -/
  crossMoment :
    pmfExp (recipIterPMF μ_nz j) (fun s => s.val.partialSum * s.val.prod) =
      ∑ h ∈ Finset.range (j + 1), (pmfSecondMoment μ_nz) ^ h * (pmfMean μ_nz) ^ (j - h)
  /-- Exact second moment `E[W_j^2] = ∑_{h=0}^j b^h (1 + 2 ∑_{m=0}^{j - h - 1} a^{m + 1})`. -/
  secondMoment_partialSum :
    pmfExp (recipIterPMF μ_nz j) (fun s => s.val.partialSum ^ 2) =
      ∑ h ∈ Finset.range (j + 1),
        (pmfSecondMoment μ_nz) ^ h *
          (1 + 2 * ∑ m ∈ Finset.range (j - h), (pmfMean μ_nz) ^ (m + 1))
  /-- Exact expected oracle queries `E[q_j] = j * E[q_nz]`. -/
  expQueries : pmfExpQueries (recipIterPMF μ_nz j) = (j : ℝ) * pmfExpQueries μ_nz
  /-- Exact expected time steps `E[t_j] = j * (E[t_nz] + 1)`. -/
  expSteps : pmfExpSteps (recipIterPMF μ_nz j) = (j : ℝ) * (pmfExpSteps μ_nz + 1)

private lemma abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

private lemma summable_of_abs_pmf {α : Type*} {μ : PMF α} {f : α → ℝ}
    (h : Summable fun x => (μ x).toReal * |f x|) :
    Summable fun x => (μ x).toReal * f x := by
  refine Summable.of_norm ?_
  have hnorm : ∀ x, ‖(μ x).toReal * f x‖ = (μ x).toReal * |f x| := fun x => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  simp_rw [hnorm]
  exact h

private lemma summable_abs_of_sq_pmf {α : Type*} {μ : PMF α} {f : α → ℝ}
    (h : Summable fun x => (μ x).toReal * f x ^ 2) :
    Summable fun x => (μ x).toReal * |f x| :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    (fun x => by nlinarith [abs_le_one_add_sq (f x), pmf_toReal_nonneg μ x])
    ((pmf_toReal_summable μ).add h)

private lemma summable_mul_abs_of_sq_pmf {α : Type*} {μ : PMF α} {f g : α → ℝ}
    (hf : Summable fun x => (μ x).toReal * f x ^ 2)
    (hg : Summable fun x => (μ x).toReal * g x ^ 2) :
    Summable fun x => (μ x).toReal * |f x * g x| :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    (fun x => by
      have hle : |f x * g x| ≤ f x ^ 2 + g x ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_abs (f x), sq_abs (g x), sq_nonneg (|f x| - |g x|)]
      nlinarith [pmf_toReal_nonneg μ x])
    (hf.add hg)

private def recipIterStep (s : CostedOutcome RecipPair) (y : CostedOutcome ℝ) :
    CostedOutcome RecipPair :=
  ⟨⟨s.val.partialSum + s.val.prod * y.val, s.val.prod * y.val⟩,
    y.queries + s.queries, y.steps + 1 + s.steps⟩

private lemma recipIterPMF_succ_eq_bind_map (μ_nz : CostedPMF ℝ) (k : ℕ) :
    recipIterPMF μ_nz (k + 1) =
      (recipIterPMF μ_nz k).bind fun s => μ_nz.map (recipIterStep s) := by
  rw [recipIterPMF, costBind_def]
  congr 1; funext s
  rw [addCost_def, costMap_def, PMF.map_comp]
  rfl

private lemma recipIterPMF_zero_moments (μ_nz : CostedPMF ℝ) :
    RecipIterMoments μ_nz 0 := by
  refine ⟨costPure_summable _ _, costPure_summable _ _, costPure_hasFiniteCost _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [recipIterPMF, pmfExp_costPure]; simp only [zero_add, Finset.sum_range_one, pow_zero]
  · rw [recipIterPMF, pmfExp_costPure]; simp only [pow_zero]
  · rw [recipIterPMF, pmfExp_costPure]; simp only [one_pow, pow_zero]
  · rw [recipIterPMF, pmfExp_costPure]
    simp only [mul_one, zero_add, Finset.sum_range_one, pow_zero, Nat.sub_self]
  · rw [recipIterPMF, pmfExp_costPure]
    simp only [one_pow, zero_add, Finset.sum_range_one, pow_zero, Nat.sub_self, Finset.range_zero,
      Finset.sum_empty, mul_zero, add_zero, mul_one]
  · rw [recipIterPMF, pmfExpQueries_costPure, Nat.cast_zero, zero_mul]
  · rw [recipIterPMF, pmfExpSteps_costPure, Nat.cast_zero, zero_mul]

private lemma recipIterPMF_succ_prod_sq {μ_nz : CostedPMF ℝ} {k : ℕ}
    (hfin : HasFiniteMoments μ_nz) (ih : RecipIterMoments μ_nz k) :
    Summable (fun s : CostedOutcome RecipPair =>
      (recipIterPMF μ_nz (k + 1) s).toReal * s.val.prod ^ 2) ∧
    pmfExp (recipIterPMF μ_nz (k + 1)) (fun s => s.val.prod ^ 2) =
      (pmfSecondMoment μ_nz) ^ (k + 1) := by
  let ν := recipIterPMF μ_nz k
  let step : CostedOutcome RecipPair → CostedPMF RecipPair := fun s => μ_nz.map (recipIterStep s)
  have hP2_in : ∀ s : CostedOutcome RecipPair,
      Summable (fun y : CostedOutcome ℝ => (μ_nz y).toReal * (s.val.prod * y.val) ^ 2) := fun s =>
    (hfin.summable_sq.mul_left (s.val.prod ^ 2)).congr fun y => by ring
  have hP2_val : ∀ s : CostedOutcome RecipPair,
      pmfExp (step s) (fun z => z.val.prod ^ 2) = s.val.prod ^ 2 * pmfSecondMoment μ_nz :=
    fun s => by
      rw [(pmfExp_map_nonneg μ_nz (recipIterStep s) (f := fun z => z.val.prod ^ 2)
        (fun _ => sq_nonneg _) (hP2_in s)).2]
      have hmul : ∀ y : CostedOutcome ℝ,
          ((fun z : CostedOutcome RecipPair => z.val.prod ^ 2) ∘ recipIterStep s) y =
            s.val.prod ^ 2 * y.val ^ 2 :=
        fun y => by dsimp only [Function.comp_apply, recipIterStep]; ring
      rw [pmfExp_congr μ_nz hmul, pmfExp_mul_left, ← pmfSecondMoment_def]
  have hstep := pmfExp_bind_nonneg ν step (h := fun s => s.val.prod ^ 2) (fun _ => sq_nonneg _)
    (fun s => (pmfExp_map_nonneg μ_nz (recipIterStep s) (f := fun z => z.val.prod ^ 2)
      (fun _ => sq_nonneg _) (hP2_in s)).1)
    ((ih.summable_prod_sq.mul_right (pmfSecondMoment μ_nz)).congr fun s => by
      rw [hP2_val s]; ring)
  rw [recipIterPMF_succ_eq_bind_map]
  refine ⟨hstep.1, ?_⟩
  rw [hstep.2, pmfExp_congr ν hP2_val, pmfExp_mul_right, ih.secondMoment_prod, pow_succ]

private lemma recipIterPMF_succ_prod {μ_nz : CostedPMF ℝ} {k : ℕ}
    (hfin : HasFiniteMoments μ_nz) (ih : RecipIterMoments μ_nz k) :
    pmfExp (recipIterPMF μ_nz (k + 1)) (fun s => s.val.prod) = (pmfMean μ_nz) ^ (k + 1) := by
  let ν := recipIterPMF μ_nz k
  let step : CostedOutcome RecipPair → CostedPMF RecipPair := fun s => μ_nz.map (recipIterStep s)
  have hP_in : ∀ s : CostedOutcome RecipPair,
      Summable (fun y : CostedOutcome ℝ => (μ_nz y).toReal * |s.val.prod * y.val|) := fun s =>
    (hfin.summable_abs.mul_left |s.val.prod|).congr fun y => by rw [abs_mul]; ring
  have habs_val : ∀ s : CostedOutcome RecipPair,
      pmfExp (step s) (fun z => |z.val.prod|) = |s.val.prod| * pmfExp μ_nz (fun y => |y.val|) :=
    fun s => by
      rw [(pmfExp_map_nonneg μ_nz (recipIterStep s) (f := fun z => |z.val.prod|)
        (fun _ => abs_nonneg _) (hP_in s)).2]
      have hmul : ∀ y : CostedOutcome ℝ,
          ((fun z : CostedOutcome RecipPair => |z.val.prod|) ∘ recipIterStep s) y =
            |s.val.prod| * |y.val| :=
        fun y => by dsimp only [Function.comp_apply, recipIterStep]; exact abs_mul _ _
      rw [pmfExp_congr μ_nz hmul, pmfExp_mul_left]
  have hval : ∀ s : CostedOutcome RecipPair,
      pmfExp (step s) (fun z => z.val.prod) = s.val.prod * pmfMean μ_nz := fun s => by
    rw [(pmfExp_map_of_abs μ_nz (recipIterStep s) (f := fun z => z.val.prod) (hP_in s)).2]
    have hmul : ∀ y : CostedOutcome ℝ,
        ((fun z : CostedOutcome RecipPair => z.val.prod) ∘ recipIterStep s) y =
          s.val.prod * y.val := fun _ => rfl
    rw [pmfExp_congr μ_nz hmul, pmfExp_mul_left, ← pmfMean_def]
  have hP_abs := summable_abs_of_sq_pmf ih.summable_prod_sq
  have hstep := pmfExp_bind_of_abs ν step (h := fun s => s.val.prod)
    (fun s => (pmfExp_map_of_abs μ_nz (recipIterStep s) (f := fun z => z.val.prod) (hP_in s)).1)
    ((hP_abs.mul_right (pmfExp μ_nz (fun y => |y.val|))).congr fun s => by
      rw [habs_val s]; ring)
  rw [recipIterPMF_succ_eq_bind_map, hstep.2, pmfExp_congr ν hval, pmfExp_mul_right,
    ih.mean_prod, pow_succ]

private lemma recipIterStep_partialSum_inner {μ_nz : CostedPMF ℝ} (hfin : HasFiniteMoments μ_nz)
    (s : CostedOutcome RecipPair) :
    Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal * |s.val.partialSum + s.val.prod * y.val|) ∧
    pmfExp (μ_nz.map (recipIterStep s)) (fun z => |z.val.partialSum|) ≤
      |s.val.partialSum| + |s.val.prod| * pmfExp μ_nz (fun y => |y.val|) ∧
    pmfExp (μ_nz.map (recipIterStep s)) (fun z => z.val.partialSum) =
      s.val.partialSum + s.val.prod * pmfMean μ_nz := by
  have hW_in : Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal * |s.val.partialSum + s.val.prod * y.val|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun y => by
        have hle : |s.val.partialSum + s.val.prod * y.val| ≤
            |s.val.partialSum| + |s.val.prod| * |y.val| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
        nlinarith [pmf_toReal_nonneg μ_nz y])
      (((pmf_toReal_summable μ_nz).mul_right |s.val.partialSum|).add
        (hfin.summable_abs.mul_left |s.val.prod|))
  refine ⟨hW_in, ?_, ?_⟩
  · rw [(pmfExp_map_nonneg μ_nz (recipIterStep s) (f := fun z => |z.val.partialSum|)
      (fun _ => abs_nonneg _) hW_in).2]
    have hmul_abs : Summable (fun y : CostedOutcome ℝ =>
        (μ_nz y).toReal * (|s.val.prod| * |y.val|)) :=
      (hfin.summable_abs.mul_left |s.val.prod|).congr fun y => by ring
    have hsum : Summable (fun y : CostedOutcome ℝ =>
        (μ_nz y).toReal * (|s.val.partialSum| + |s.val.prod| * |y.val|)) :=
      (((pmf_toReal_summable μ_nz).mul_right |s.val.partialSum|).add hmul_abs).congr fun y => by
        ring
    calc pmfExp μ_nz (fun y => |s.val.partialSum + s.val.prod * y.val|)
        ≤ pmfExp μ_nz (fun y => |s.val.partialSum| + |s.val.prod| * |y.val|) :=
          pmfExp_mono μ_nz hW_in hsum fun y => (abs_add_le _ _).trans (by rw [abs_mul])
      _ = |s.val.partialSum| + |s.val.prod| * pmfExp μ_nz (fun y => |y.val|) := by
          rw [pmfExp_add μ_nz ((pmf_toReal_summable μ_nz).mul_right _) hmul_abs,
            pmfExp_const, pmfExp_mul_left]
  · rw [(pmfExp_map_of_abs μ_nz (recipIterStep s) (f := fun z => z.val.partialSum) hW_in).2]
    have hcomp : ∀ y : CostedOutcome ℝ,
        ((fun z : CostedOutcome RecipPair => z.val.partialSum) ∘ recipIterStep s) y =
          s.val.partialSum + s.val.prod * y.val := fun _ => rfl
    have hmul_val : Summable (fun y : CostedOutcome ℝ =>
        (μ_nz y).toReal * (s.val.prod * y.val)) :=
      (hfin.summable_val.mul_left s.val.prod).congr fun y => by ring
    rw [pmfExp_congr μ_nz hcomp,
      pmfExp_add μ_nz ((pmf_toReal_summable μ_nz).mul_right _) hmul_val,
      pmfExp_const, pmfExp_mul_left, ← pmfMean_def]

private lemma recipIterPMF_succ_partialSum {μ_nz : CostedPMF ℝ} {k : ℕ}
    (hfin : HasFiniteMoments μ_nz) (ih : RecipIterMoments μ_nz k) :
    pmfExp (recipIterPMF μ_nz (k + 1)) (fun s => s.val.partialSum) =
      ∑ h ∈ Finset.range (k + 2), (pmfMean μ_nz) ^ h := by
  let ν := recipIterPMF μ_nz k
  let step : CostedOutcome RecipPair → CostedPMF RecipPair := fun s => μ_nz.map (recipIterStep s)
  have hin := recipIterStep_partialSum_inner hfin
  have hW_abs := summable_abs_of_sq_pmf ih.summable_partialSum_sq
  have hP_abs := summable_abs_of_sq_pmf ih.summable_prod_sq
  have hstep := pmfExp_bind_of_abs ν step (h := fun s => s.val.partialSum)
    (fun s => (pmfExp_map_of_abs μ_nz (recipIterStep s)
      (f := fun z => z.val.partialSum) (hin s).1).1)
    (Summable.of_nonneg_of_le
      (fun s => mul_nonneg (pmf_toReal_nonneg ν s) (pmfExp_nonneg _ fun _ => abs_nonneg _))
      (fun s => by nlinarith [(hin s).2.1, pmf_toReal_nonneg ν s])
      (hW_abs.add (hP_abs.mul_right (pmfExp μ_nz (fun y => |y.val|)))))
  rw [recipIterPMF_succ_eq_bind_map, hstep.2, pmfExp_congr ν (fun s => (hin s).2.2),
    pmfExp_add ν (summable_of_abs_pmf hW_abs)
      (((summable_of_abs_pmf hP_abs).mul_right (pmfMean μ_nz)).congr fun s => by ring),
    pmfExp_mul_right, ih.mean_partialSum, ih.mean_prod, ← pow_succ, ← Finset.sum_range_succ]

private lemma recipIterStep_cross_inner {μ_nz : CostedPMF ℝ} (hfin : HasFiniteMoments μ_nz)
    (s : CostedOutcome RecipPair) :
    Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal * |(s.val.partialSum + s.val.prod * y.val) * (s.val.prod * y.val)|) ∧
    pmfExp (μ_nz.map (recipIterStep s)) (fun z => |z.val.partialSum * z.val.prod|) ≤
      |s.val.partialSum * s.val.prod| * pmfExp μ_nz (fun y => |y.val|) +
        s.val.prod ^ 2 * pmfSecondMoment μ_nz ∧
    pmfExp (μ_nz.map (recipIterStep s)) (fun z => z.val.partialSum * z.val.prod) =
      (s.val.partialSum * s.val.prod) * pmfMean μ_nz +
        s.val.prod ^ 2 * pmfSecondMoment μ_nz := by
  have hbound : ∀ y : CostedOutcome ℝ,
      |(s.val.partialSum + s.val.prod * y.val) * (s.val.prod * y.val)| ≤
        |s.val.partialSum * s.val.prod| * |y.val| + s.val.prod ^ 2 * y.val ^ 2 := fun y => by
    have hring : (s.val.partialSum + s.val.prod * y.val) * (s.val.prod * y.val) =
        (s.val.partialSum * s.val.prod) * y.val + s.val.prod ^ 2 * y.val ^ 2 := by ring
    rw [hring]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg s.val.prod) (sq_nonneg y.val))]
  have hWP_in : Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal * |(s.val.partialSum + s.val.prod * y.val) * (s.val.prod * y.val)|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun y => by nlinarith [hbound y, pmf_toReal_nonneg μ_nz y])
      ((hfin.summable_abs.mul_left |s.val.partialSum * s.val.prod|).add
        (hfin.summable_sq.mul_left (s.val.prod ^ 2)))
  have hsq_p2 : Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal * (s.val.prod ^ 2 * y.val ^ 2)) :=
    (hfin.summable_sq.mul_left (s.val.prod ^ 2)).congr fun y => by ring
  refine ⟨hWP_in, ?_, ?_⟩
  · rw [(pmfExp_map_nonneg μ_nz (recipIterStep s) (f := fun z => |z.val.partialSum * z.val.prod|)
      (fun _ => abs_nonneg _) hWP_in).2]
    have habs_wp : Summable (fun y : CostedOutcome ℝ =>
        (μ_nz y).toReal * (|s.val.partialSum * s.val.prod| * |y.val|)) :=
      (hfin.summable_abs.mul_left |s.val.partialSum * s.val.prod|).congr fun y => by ring
    have hsum : Summable (fun y : CostedOutcome ℝ =>
        (μ_nz y).toReal *
          (|s.val.partialSum * s.val.prod| * |y.val| + s.val.prod ^ 2 * y.val ^ 2)) :=
      (habs_wp.add hsq_p2).congr fun y => (mul_add _ _ _).symm
    calc pmfExp μ_nz (fun y => |(s.val.partialSum + s.val.prod * y.val) * (s.val.prod * y.val)|)
        ≤ pmfExp μ_nz (fun y =>
            |s.val.partialSum * s.val.prod| * |y.val| + s.val.prod ^ 2 * y.val ^ 2) :=
          pmfExp_mono μ_nz hWP_in hsum hbound
      _ = |s.val.partialSum * s.val.prod| * pmfExp μ_nz (fun y => |y.val|) +
            s.val.prod ^ 2 * pmfSecondMoment μ_nz := by
          rw [pmfExp_add μ_nz habs_wp hsq_p2, pmfExp_mul_left, pmfExp_mul_left,
            ← pmfSecondMoment_def]
  · rw [(pmfExp_map_of_abs μ_nz (recipIterStep s)
      (f := fun z => z.val.partialSum * z.val.prod) hWP_in).2]
    have hcomp : ∀ y : CostedOutcome ℝ,
        ((fun z : CostedOutcome RecipPair => z.val.partialSum * z.val.prod) ∘ recipIterStep s) y =
          (s.val.partialSum * s.val.prod) * y.val + s.val.prod ^ 2 * y.val ^ 2 :=
      fun y => by dsimp only [Function.comp_apply, recipIterStep]; ring
    have hval_wp : Summable (fun y : CostedOutcome ℝ =>
        (μ_nz y).toReal * ((s.val.partialSum * s.val.prod) * y.val)) :=
      (hfin.summable_val.mul_left (s.val.partialSum * s.val.prod)).congr fun y => by ring
    rw [pmfExp_congr μ_nz hcomp, pmfExp_add μ_nz hval_wp hsq_p2,
      pmfExp_mul_left, pmfExp_mul_left, ← pmfMean_def, ← pmfSecondMoment_def]

private lemma recipIterPMF_succ_cross {μ_nz : CostedPMF ℝ} {k : ℕ}
    (hfin : HasFiniteMoments μ_nz) (ih : RecipIterMoments μ_nz k) :
    pmfExp (recipIterPMF μ_nz (k + 1)) (fun s => s.val.partialSum * s.val.prod) =
      ∑ h ∈ Finset.range (k + 2),
        (pmfSecondMoment μ_nz) ^ h * (pmfMean μ_nz) ^ (k + 1 - h) := by
  let ν := recipIterPMF μ_nz k
  let step : CostedOutcome RecipPair → CostedPMF RecipPair := fun s => μ_nz.map (recipIterStep s)
  have hin := recipIterStep_cross_inner hfin
  have hWP_abs := summable_mul_abs_of_sq_pmf ih.summable_partialSum_sq ih.summable_prod_sq
  have hstep := pmfExp_bind_of_abs ν step (h := fun s => s.val.partialSum * s.val.prod)
    (fun s => (pmfExp_map_of_abs μ_nz (recipIterStep s)
      (f := fun z => z.val.partialSum * z.val.prod) (hin s).1).1)
    (Summable.of_nonneg_of_le
      (fun s => mul_nonneg (pmf_toReal_nonneg ν s) (pmfExp_nonneg _ fun _ => abs_nonneg _))
      (fun s => by nlinarith [(hin s).2.1, pmf_toReal_nonneg ν s])
      ((hWP_abs.mul_right (pmfExp μ_nz (fun y => |y.val|))).add
        (ih.summable_prod_sq.mul_right (pmfSecondMoment μ_nz))))
  rw [recipIterPMF_succ_eq_bind_map, hstep.2, pmfExp_congr ν (fun s => (hin s).2.2),
    pmfExp_add ν
      (((summable_of_abs_pmf hWP_abs).mul_right (pmfMean μ_nz)).congr fun s => by ring)
      ((ih.summable_prod_sq.mul_right (pmfSecondMoment μ_nz)).congr fun s => by ring),
    pmfExp_mul_right, pmfExp_mul_right, ih.crossMoment, ih.secondMoment_prod, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, pow_succ]
  congr 1
  refine Finset.sum_congr rfl fun h hh => ?_
  have hle : h ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have hsub : k + 1 - h = (k - h) + 1 := by omega
  rw [hsub, pow_succ]; ring

private lemma recipIterStep_partialSum_sq_inner {μ_nz : CostedPMF ℝ} (hfin : HasFiniteMoments μ_nz)
    (s : CostedOutcome RecipPair) :
    Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal * (s.val.partialSum + s.val.prod * y.val) ^ 2) ∧
    pmfExp (μ_nz.map (recipIterStep s)) (fun z => z.val.partialSum ^ 2) =
      s.val.partialSum ^ 2 + (s.val.partialSum * s.val.prod) * (2 * pmfMean μ_nz) +
        s.val.prod ^ 2 * pmfSecondMoment μ_nz := by
  have hW2_in : Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal * (s.val.partialSum + s.val.prod * y.val) ^ 2) :=
    ((((pmf_toReal_summable μ_nz).mul_right (s.val.partialSum ^ 2)).add
      (hfin.summable_val.mul_left (2 * s.val.partialSum * s.val.prod))).add
      (hfin.summable_sq.mul_left (s.val.prod ^ 2))).congr fun y => by ring
  refine ⟨hW2_in, ?_⟩
  rw [(pmfExp_map_nonneg μ_nz (recipIterStep s) (f := fun z => z.val.partialSum ^ 2)
    (fun _ => sq_nonneg _) hW2_in).2]
  have hmid : Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal * ((2 * s.val.partialSum * s.val.prod) * y.val)) :=
    (hfin.summable_val.mul_left (2 * s.val.partialSum * s.val.prod)).congr fun y => by ring
  have hsq_p2 : Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal * (s.val.prod ^ 2 * y.val ^ 2)) :=
    (hfin.summable_sq.mul_left (s.val.prod ^ 2)).congr fun y => by ring
  have h12 : Summable (fun y : CostedOutcome ℝ =>
      (μ_nz y).toReal *
        (s.val.partialSum ^ 2 + (2 * s.val.partialSum * s.val.prod) * y.val)) :=
    (((pmf_toReal_summable μ_nz).mul_right _).add hmid).congr fun y => (mul_add _ _ _).symm
  have hcomp : ∀ y : CostedOutcome ℝ,
      ((fun z : CostedOutcome RecipPair => z.val.partialSum ^ 2) ∘ recipIterStep s) y =
        s.val.partialSum ^ 2 + (2 * s.val.partialSum * s.val.prod) * y.val +
          s.val.prod ^ 2 * y.val ^ 2 :=
    fun y => by dsimp only [Function.comp_apply, recipIterStep]; ring
  rw [pmfExp_congr μ_nz hcomp, pmfExp_add μ_nz h12 hsq_p2,
    pmfExp_add μ_nz ((pmf_toReal_summable μ_nz).mul_right _) hmid,
    pmfExp_const, pmfExp_mul_left, pmfExp_mul_left, ← pmfMean_def, ← pmfSecondMoment_def]
  ring

private lemma recipIterPMF_succ_partialSum_sq {μ_nz : CostedPMF ℝ} {k : ℕ}
    (hfin : HasFiniteMoments μ_nz) (ih : RecipIterMoments μ_nz k) :
    Summable (fun s : CostedOutcome RecipPair =>
      (recipIterPMF μ_nz (k + 1) s).toReal * s.val.partialSum ^ 2) ∧
    pmfExp (recipIterPMF μ_nz (k + 1)) (fun s => s.val.partialSum ^ 2) =
      ∑ h ∈ Finset.range (k + 2),
        (pmfSecondMoment μ_nz) ^ h *
          (1 + 2 * ∑ m ∈ Finset.range (k + 1 - h), (pmfMean μ_nz) ^ (m + 1)) := by
  let ν := recipIterPMF μ_nz k
  let step : CostedOutcome RecipPair → CostedPMF RecipPair := fun s => μ_nz.map (recipIterStep s)
  have hin := recipIterStep_partialSum_sq_inner hfin
  have hWP_val := summable_of_abs_pmf
    (summable_mul_abs_of_sq_pmf ih.summable_partialSum_sq ih.summable_prod_sq)
  have hmid : Summable (fun s : CostedOutcome RecipPair =>
      (ν s).toReal * ((s.val.partialSum * s.val.prod) * (2 * pmfMean μ_nz))) :=
    (hWP_val.mul_right (2 * pmfMean μ_nz)).congr fun s => by ring
  have h12 : Summable (fun s : CostedOutcome RecipPair =>
      (ν s).toReal *
        (s.val.partialSum ^ 2 + (s.val.partialSum * s.val.prod) * (2 * pmfMean μ_nz))) :=
    (ih.summable_partialSum_sq.add hmid).congr fun s => (mul_add _ _ _).symm
  have hP2_term : Summable (fun s : CostedOutcome RecipPair =>
      (ν s).toReal * (s.val.prod ^ 2 * pmfSecondMoment μ_nz)) :=
    (ih.summable_prod_sq.mul_right (pmfSecondMoment μ_nz)).congr fun s => by ring
  have hstep := pmfExp_bind_nonneg ν step (h := fun s => s.val.partialSum ^ 2)
    (fun _ => sq_nonneg _)
    (fun s => (pmfExp_map_nonneg μ_nz (recipIterStep s)
      (f := fun z => z.val.partialSum ^ 2) (fun _ => sq_nonneg _) (hin s).1).1)
    ((h12.add hP2_term).congr fun s => by rw [(hin s).2]; ring)
  rw [recipIterPMF_succ_eq_bind_map]
  refine ⟨hstep.1, ?_⟩
  rw [hstep.2, pmfExp_congr ν (fun s => (hin s).2), pmfExp_add ν h12 hP2_term,
    pmfExp_add ν ih.summable_partialSum_sq hmid, pmfExp_mul_right, pmfExp_mul_right,
    ih.secondMoment_partialSum, ih.crossMoment, ih.secondMoment_prod,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, mul_one,
    pow_succ]
  congr 1
  refine Finset.sum_congr rfl fun h hh => ?_
  have hle : h ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  have hsub : k + 1 - h = (k - h) + 1 := by omega
  rw [hsub, Finset.sum_range_succ]; ring

private lemma recipIterPMF_succ_queries {μ_nz : CostedPMF ℝ} {k : ℕ}
    (hfin : HasFiniteMoments μ_nz) (ih : RecipIterMoments μ_nz k) :
    Summable (fun s : CostedOutcome RecipPair =>
      (recipIterPMF μ_nz (k + 1) s).toReal * (s.queries : ℝ)) ∧
    pmfExpQueries (recipIterPMF μ_nz (k + 1)) = ((k + 1 : ℕ) : ℝ) * pmfExpQueries μ_nz := by
  have hqμ : ∀ wp : RecipPair,
      pmfExpQueries (costMap 1
        (fun y => RecipPair.mk (wp.partialSum + wp.prod * y) (wp.prod * y)) μ_nz) =
        pmfExpQueries μ_nz :=
    fun wp => (costMap_queries 1 _ hfin.summable_queries).2
  have hq := costBind_queries (recipIterPMF μ_nz k)
    (fun wp => costMap 1
      (fun y => RecipPair.mk (wp.partialSum + wp.prod * y) (wp.prod * y)) μ_nz)
    ih.finiteCost.summable_queries
    (fun wp => (costMap_queries 1 _ hfin.summable_queries).1)
    (((pmf_toReal_summable _).mul_right (pmfExpQueries μ_nz)).congr fun s => by rw [hqμ s.val])
  refine ⟨hq.1, ?_⟩
  rw [recipIterPMF, hq.2, pmfExp_congr (recipIterPMF μ_nz k) (fun s => hqμ s.val),
    pmfExp_const, ih.expQueries]
  push_cast; ring

private lemma recipIterPMF_succ_steps {μ_nz : CostedPMF ℝ} {k : ℕ}
    (hfin : HasFiniteMoments μ_nz) (ih : RecipIterMoments μ_nz k) :
    Summable (fun s : CostedOutcome RecipPair =>
      (recipIterPMF μ_nz (k + 1) s).toReal * (s.steps : ℝ)) ∧
    pmfExpSteps (recipIterPMF μ_nz (k + 1)) = ((k + 1 : ℕ) : ℝ) * (pmfExpSteps μ_nz + 1) := by
  have htμ : ∀ wp : RecipPair,
      pmfExpSteps (costMap 1
        (fun y => RecipPair.mk (wp.partialSum + wp.prod * y) (wp.prod * y)) μ_nz) =
        pmfExpSteps μ_nz + 1 := fun wp => by
    simpa only [Nat.cast_one] using (costMap_steps 1 _ hfin.summable_steps).2
  have ht := costBind_steps (recipIterPMF μ_nz k)
    (fun wp => costMap 1
      (fun y => RecipPair.mk (wp.partialSum + wp.prod * y) (wp.prod * y)) μ_nz)
    ih.finiteCost.summable_steps
    (fun wp => (costMap_steps 1 _ hfin.summable_steps).1)
    (((pmf_toReal_summable _).mul_right (pmfExpSteps μ_nz + 1)).congr fun s => by rw [htμ s.val])
  refine ⟨ht.1, ?_⟩
  rw [recipIterPMF, ht.2, pmfExp_congr (recipIterPMF μ_nz k) (fun s => htμ s.val),
    pmfExp_const, ih.expSteps]
  push_cast; ring

/-- Exact moments and expected costs of `recipIterPMF μ_nz j` after `j` i.i.d. nonzero draws. -/
theorem recipIterPMF_moments (μ_nz : CostedPMF ℝ) (hfin : HasFiniteMoments μ_nz) (j : ℕ) :
    RecipIterMoments μ_nz j := by
  induction j with
  | zero => exact recipIterPMF_zero_moments μ_nz
  | succ k ih =>
    have hW2 := recipIterPMF_succ_partialSum_sq hfin ih
    have hP2 := recipIterPMF_succ_prod_sq hfin ih
    have hQ := recipIterPMF_succ_queries hfin ih
    have hT := recipIterPMF_succ_steps hfin ih
    exact ⟨hW2.1, hP2.1, ⟨hQ.1, hT.1⟩,
      recipIterPMF_succ_partialSum hfin ih,
      recipIterPMF_succ_prod hfin ih,
      hP2.2,
      recipIterPMF_succ_cross hfin ih,
      hW2.2,
      hQ.2,
      hT.2⟩

end RecipIterations

/-! ### 3. Terminated Inner Distribution (`recipSeriesInner`) -/

section RecipSeriesInnerSection

/-- If `Pr[Y ≠ 0] ≠ 0`, then `μ` has a nonzero outcome in its support. -/
lemma pmf_exists_support_ne_zero {μ : CostedPMF ℝ} (hτ0 : pmfNonzeroProb μ ≠ 0) :
    ∃ x ∈ μ.support, x.val ≠ 0 := by
  by_contra hno
  push Not at hno
  have h0 : pmfNonzeroProb μ = 0 := by
    classical
    calc pmfNonzeroProb μ
        = pmfExp μ (fun _ => (0 : ℝ)) := by
          rw [pmfNonzeroProb_def, pmfProb_eq_pmfExp]
          refine pmfExp_congr_support μ fun x hx => ?_
          simp only [hno x hx, ne_eq, not_true_eq_false, ↓reduceIte]
      _ = 0 := pmfExp_const μ 0
  exact hτ0 h0

/-- If `Pr[Y ≠ 0] < 1`, then `μ` has a zero-valued outcome in its support. -/
lemma pmf_exists_support_eq_zero {μ : CostedPMF ℝ} (hτ1 : pmfNonzeroProb μ < 1) :
    ∃ x ∈ μ.support, x.val = 0 := by
  by_contra hno
  push Not at hno
  have h1 : pmfNonzeroProb μ = 1 := by
    classical
    calc pmfNonzeroProb μ
        = pmfExp μ (fun _ => (1 : ℝ)) := by
          rw [pmfNonzeroProb_def, pmfProb_eq_pmfExp]
          refine pmfExp_congr_support μ fun x hx => ?_
          split_ifs with h
          · rfl
          · exact absurd (hno x hx) h
      _ = 1 := pmfExp_const μ 1
  linarith

/-- Conditional distribution of **Algorithm 3 (`RecipEst`)** given exactly `j` nonzero draws from
`μ_nz` followed by a terminating zero draw from `μ_z`. -/
@[expose] noncomputable def recipSeriesInner (μ_nz μ_z : CostedPMF ℝ) (j : ℕ) : CostedPMF ℝ :=
  costBind (recipIterPMF μ_nz j) fun wp =>
    costMap 1 (fun _ => wp.partialSum) μ_z

private def recipSeriesInnerStep (s : CostedOutcome RecipPair) (y : CostedOutcome ℝ) :
    CostedOutcome ℝ :=
  ⟨s.val.partialSum, y.queries + s.queries, y.steps + 1 + s.steps⟩

private lemma recipSeriesInner_eq_bind_map (μ_nz μ_z : CostedPMF ℝ) (j : ℕ) :
    recipSeriesInner μ_nz μ_z j =
      (recipIterPMF μ_nz j).bind fun s => μ_z.map (recipSeriesInnerStep s) := by
  rw [recipSeriesInner, costBind_def]
  congr 1; funext s
  rw [addCost_def, costMap_def, PMF.map_comp]
  rfl

private lemma recipSeriesInner_secondMoment {μ_nz μ_z : CostedPMF ℝ} {j : ℕ}
    (hm : RecipIterMoments μ_nz j) :
    Summable (fun z : CostedOutcome ℝ => (recipSeriesInner μ_nz μ_z j z).toReal * z.val ^ 2) ∧
    pmfSecondMoment (recipSeriesInner μ_nz μ_z j) =
      pmfExp (recipIterPMF μ_nz j) (fun s => s.val.partialSum ^ 2) := by
  let zKernel : CostedOutcome RecipPair → CostedPMF ℝ :=
    fun s => μ_z.map (recipSeriesInnerStep s)
  have hsq_val : ∀ s : CostedOutcome RecipPair,
      pmfExp (zKernel s) (fun z => z.val ^ 2) = s.val.partialSum ^ 2 := fun s => by
    rw [(pmfExp_map_nonneg μ_z (recipSeriesInnerStep s) (f := fun z => z.val ^ 2)
      (fun _ => sq_nonneg _) ((pmf_toReal_summable μ_z).mul_right (s.val.partialSum ^ 2))).2]
    exact pmfExp_const μ_z (s.val.partialSum ^ 2)
  have hsq := pmfExp_bind_nonneg (recipIterPMF μ_nz j) zKernel
    (h := fun z => z.val ^ 2) (fun _ => sq_nonneg _)
    (fun s => (pmfExp_map_nonneg μ_z (recipSeriesInnerStep s) (f := fun z => z.val ^ 2)
      (fun _ => sq_nonneg _) ((pmf_toReal_summable μ_z).mul_right (s.val.partialSum ^ 2))).1)
    (hm.summable_partialSum_sq.congr fun s => by rw [hsq_val s])
  rw [recipSeriesInner_eq_bind_map]
  refine ⟨hsq.1, ?_⟩
  rw [pmfSecondMoment_def, hsq.2, pmfExp_congr _ hsq_val]

private lemma recipSeriesInner_mean {μ_nz μ_z : CostedPMF ℝ} {j : ℕ}
    (hm : RecipIterMoments μ_nz j) :
    pmfMean (recipSeriesInner μ_nz μ_z j) =
      pmfExp (recipIterPMF μ_nz j) (fun s => s.val.partialSum) := by
  let zKernel : CostedOutcome RecipPair → CostedPMF ℝ :=
    fun s => μ_z.map (recipSeriesInnerStep s)
  have habs_val : ∀ s : CostedOutcome RecipPair,
      pmfExp (zKernel s) (fun z => |z.val|) = |s.val.partialSum| := fun s => by
    rw [(pmfExp_map_nonneg μ_z (recipSeriesInnerStep s) (f := fun z => |z.val|)
      (fun _ => abs_nonneg _) ((pmf_toReal_summable μ_z).mul_right |s.val.partialSum|)).2]
    exact pmfExp_const μ_z |s.val.partialSum|
  have hval_in : ∀ s : CostedOutcome RecipPair,
      pmfExp (zKernel s) (fun z => z.val) = s.val.partialSum := fun s => by
    rw [(pmfExp_map_of_abs μ_z (recipSeriesInnerStep s) (f := fun z => z.val)
      ((pmf_toReal_summable μ_z).mul_right |s.val.partialSum|)).2]
    exact pmfExp_const μ_z s.val.partialSum
  have hval := pmfExp_bind_of_abs (recipIterPMF μ_nz j) zKernel (h := fun z => z.val)
    (fun s => (pmfExp_map_of_abs μ_z (recipSeriesInnerStep s) (f := fun z => z.val)
      ((pmf_toReal_summable μ_z).mul_right |s.val.partialSum|)).1)
    ((summable_abs_of_sq_pmf hm.summable_partialSum_sq).congr fun s => by rw [habs_val s])
  rw [pmfMean_def, recipSeriesInner_eq_bind_map, hval.2, pmfExp_congr _ hval_in]

private lemma recipSeriesInner_queries {μ_nz μ_z : CostedPMF ℝ} {j : ℕ}
    (hm : RecipIterMoments μ_nz j) (hcost_z : HasFiniteCost μ_z) :
    Summable (fun z : CostedOutcome ℝ =>
      (recipSeriesInner μ_nz μ_z j z).toReal * (z.queries : ℝ)) ∧
    pmfExpQueries (recipSeriesInner μ_nz μ_z j) =
      (j : ℝ) * pmfExpQueries μ_nz + pmfExpQueries μ_z := by
  have hqz : ∀ wp : RecipPair,
      pmfExpQueries (costMap 1 (fun _ => wp.partialSum) μ_z) = pmfExpQueries μ_z :=
    fun wp => (costMap_queries 1 _ hcost_z.summable_queries).2
  have hq := costBind_queries (recipIterPMF μ_nz j)
    (fun wp => costMap 1 (fun _ => wp.partialSum) μ_z)
    hm.finiteCost.summable_queries
    (fun wp => (costMap_queries 1 _ hcost_z.summable_queries).1)
    (((pmf_toReal_summable _).mul_right (pmfExpQueries μ_z)).congr fun s => by rw [hqz s.val])
  refine ⟨hq.1, ?_⟩
  rw [recipSeriesInner, hq.2, pmfExp_congr (recipIterPMF μ_nz j) (fun s => hqz s.val),
    pmfExp_const, hm.expQueries]

private lemma recipSeriesInner_steps {μ_nz μ_z : CostedPMF ℝ} {j : ℕ}
    (hm : RecipIterMoments μ_nz j) (hcost_z : HasFiniteCost μ_z) :
    Summable (fun z : CostedOutcome ℝ =>
      (recipSeriesInner μ_nz μ_z j z).toReal * (z.steps : ℝ)) ∧
    pmfExpSteps (recipSeriesInner μ_nz μ_z j) =
      (j : ℝ) * (pmfExpSteps μ_nz + 1) + (pmfExpSteps μ_z + 1) := by
  have htz : ∀ wp : RecipPair,
      pmfExpSteps (costMap 1 (fun _ => wp.partialSum) μ_z) = pmfExpSteps μ_z + 1 := fun wp => by
    simpa only [Nat.cast_one] using (costMap_steps 1 _ hcost_z.summable_steps).2
  have ht := costBind_steps (recipIterPMF μ_nz j)
    (fun wp => costMap 1 (fun _ => wp.partialSum) μ_z)
    hm.finiteCost.summable_steps
    (fun wp => (costMap_steps 1 _ hcost_z.summable_steps).1)
    (((pmf_toReal_summable _).mul_right (pmfExpSteps μ_z + 1)).congr fun s => by rw [htz s.val])
  refine ⟨ht.1, ?_⟩
  rw [recipSeriesInner, ht.2, pmfExp_congr (recipIterPMF μ_nz j) (fun s => htz s.val),
    pmfExp_const, hm.expSteps]

/-- Exact moments and expected costs of `recipSeriesInner μ_nz μ_z j` conditioned on `j` nonzero
draws followed by a terminating zero draw. -/
lemma recipSeries_inner_spec (μ_nz μ_z : CostedPMF ℝ) (hfin_nz : HasFiniteMoments μ_nz)
    (hcost_z : HasFiniteCost μ_z) {r M τ : ℝ}
    (ha_eq : pmfMean μ_nz = r / τ) (hb_eq : pmfSecondMoment μ_nz = M / τ) (j : ℕ) :
    CostedMomentsEq (recipSeriesInner μ_nz μ_z j)
      (∑ h ∈ Finset.range (j + 1), (r / τ) ^ h)
      (∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)))
      ((j : ℝ) * pmfExpQueries μ_nz + pmfExpQueries μ_z)
      ((j : ℝ) * (pmfExpSteps μ_nz + 1) + (pmfExpSteps μ_z + 1)) := by
  have hm := recipIterPMF_moments μ_nz hfin_nz j
  have hsq := recipSeriesInner_secondMoment (μ_z := μ_z) hm
  have hmean := recipSeriesInner_mean (μ_z := μ_z) hm
  have hq := recipSeriesInner_queries hm hcost_z
  have ht := recipSeriesInner_steps hm hcost_z
  refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, hq.2, ht.2⟩
  · rw [hmean, hm.mean_partialSum, ha_eq]
  · rw [hsq.2, hm.secondMoment_partialSum, ha_eq, hb_eq]

end RecipSeriesInnerSection

/-! ### 4. Algorithm 3 (`RecipEst`) and Lemma 5.4 (`lem:reciprocal-correctness`) -/

section ReciprocalSeries

/-- **Algorithm 3 (`RecipEst`)** (Section 5.2.1): zero-terminated reciprocal series
`W = 1 + Y_1 + Y_1 Y_2 + ...` stopping at the first index `j` with `Y_j = 0`.
Returns `costPure 1` if `τ ≥ 1` (unreachable under **Lemma 5.4**'s hypotheses). -/
@[expose] noncomputable def recipSeriesPMF (μ : CostedPMF ℝ) : CostedPMF ℝ :=
  if hτ : pmfNonzeroProb μ < 1 then
    if hτ0 : pmfNonzeroProb μ = 0 then
      costMap 1 (fun _ => (1 : ℝ)) μ
    else
      let μ_nz : CostedPMF ℝ := μ.filter {x | x.val ≠ 0} (by
        rcases pmf_exists_support_ne_zero hτ0 with ⟨x, hx, hne⟩; exact ⟨x, hne, hx⟩)
      let μ_z : CostedPMF ℝ := μ.filter {x | x.val = 0} (by
        rcases pmf_exists_support_eq_zero hτ with ⟨x, hx, heq⟩; exact ⟨x, heq, hx⟩)
      (geomPMF (pmfNonzeroProb μ) (pmfProb_nonneg μ _) hτ).bind fun j =>
        recipSeriesInner μ_nz μ_z j
  else
    costPure 1

/-- Exact moments and expected-cost specification for **Algorithm 3 (`RecipEst`)**
(`recipSeriesPMF μ`) from **Lemma 5.4** (`lem:reciprocal-correctness`). -/
structure RecipSeriesSpec (μ : CostedPMF ℝ) : Prop where
  /-- Finite second moment and finite expected oracle/time costs. -/
  finite : HasFiniteMoments (recipSeriesPMF μ)
  /-- Exact mean `E[W] = (1 - E[Y])⁻¹`. -/
  mean : pmfMean (recipSeriesPMF μ) = (1 - pmfMean μ)⁻¹
  /-- Exact second moment `E[W^2] = (1 + E[Y]) / ((1 - E[Y]) * (1 - E[Y^2]))`. -/
  secondMoment :
    pmfSecondMoment (recipSeriesPMF μ) =
      (1 + pmfMean μ) / ((1 - pmfMean μ) * (1 - pmfSecondMoment μ))
  /-- Exact expected oracle queries `E[queries] = E_μ[queries] / (1 - Pr[Y ≠ 0])`. -/
  expQueries : pmfExpQueries (recipSeriesPMF μ) = pmfExpQueries μ / (1 - pmfNonzeroProb μ)
  /-- Exact expected time steps `E[steps] = (E_μ[steps] + 1) / (1 - Pr[Y ≠ 0])`. -/
  expSteps : pmfExpSteps (recipSeriesPMF μ) = (pmfExpSteps μ + 1) / (1 - pmfNonzeroProb μ)

private lemma pmf_toReal_eq_zero_of_nonzeroProb_zero {μ : CostedPMF ℝ}
    (hτz : pmfNonzeroProb μ = 0) (x : CostedOutcome ℝ) (hx : x.val ≠ 0) :
    (μ x).toReal = 0 := by
  classical
  have hle : (μ x).toReal ≤ pmfNonzeroProb μ := by
    rw [pmfNonzeroProb_def, pmfProb_eq_pmfExp, pmfExp_def]
    have h1 := (pmf_indicator_summable μ (fun z : CostedOutcome ℝ => z.val ≠ 0)).le_tsum x
      (fun z _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    have hite : (if x.val ≠ 0 then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
    rw [hite, mul_one] at h1
    exact h1
  linarith [pmf_toReal_nonneg μ x]

private lemma recipSeriesPMF_correctness_zero {μ : CostedPMF ℝ} (hfin : HasFiniteMoments μ)
    (hτ1 : pmfNonzeroProb μ < 1) (hτz : pmfNonzeroProb μ = 0) :
    RecipSeriesSpec μ := by
  have hzero := pmf_toReal_eq_zero_of_nonzeroProb_zero hτz
  have hr_zero : pmfMean μ = 0 := by
    rw [pmfMean_def, pmfExp_def]
    refine (tsum_congr fun x => ?_).trans tsum_zero
    by_cases hx : x.val = 0
    · simp only [hx, mul_zero]
    · rw [hzero x hx, zero_mul]
  have hM_zero : pmfSecondMoment μ = 0 := by
    rw [pmfSecondMoment_def, pmfExp_def]
    refine (tsum_congr fun x => ?_).trans tsum_zero
    by_cases hx : x.val = 0
    · simp only [hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    · rw [hzero x hx, zero_mul]
  have hdef : recipSeriesPMF μ = costMap 1 (fun _ => (1 : ℝ)) μ := by
    simp only [recipSeriesPMF, hτ1, ↓reduceDIte]
    simp only [hτz, ↓reduceDIte]
  let map1 : CostedOutcome ℝ → CostedOutcome ℝ := fun s => ⟨1, s.queries, s.steps + 1⟩
  have hdef' : recipSeriesPMF μ = μ.map map1 := by rw [hdef, costMap_def]
  have hsq := pmfExp_map_nonneg μ map1 (f := fun z => z.val ^ 2) (fun _ => sq_nonneg _)
    ((pmf_toReal_summable μ).mul_right ((1 : ℝ) ^ 2))
  have hm1 := pmfExp_map_of_abs μ map1 (f := fun z => z.val)
    ((pmf_toReal_summable μ).mul_right |(1 : ℝ)|)
  have hq := costMap_queries 1 (fun _ => (1 : ℝ)) hfin.summable_queries
  have ht := costMap_steps 1 (fun _ => (1 : ℝ)) hfin.summable_steps
  refine ⟨⟨hdef'.symm ▸ hsq.1, hdef.symm ▸ hq.1, hdef.symm ▸ ht.1⟩, ?_, ?_, ?_, ?_⟩
  · rw [pmfMean_def, hdef', hm1.2,
      pmfExp_congr μ (f := (fun z : CostedOutcome ℝ => z.val) ∘ map1) (g := fun _ => (1 : ℝ))
        (fun _ => rfl),
      pmfExp_const, hr_zero, sub_zero, inv_one]
  · rw [pmfSecondMoment_def, hdef', hsq.2,
      pmfExp_congr μ (f := (fun z : CostedOutcome ℝ => z.val ^ 2) ∘ map1) (g := fun _ => (1 : ℝ))
        (fun _ => one_pow 2),
      pmfExp_const, hr_zero, hM_zero]
    norm_num
  · rw [hdef, hq.2, hτz, sub_zero, div_one]
  · rw [hdef, ht.2, hτz, Nat.cast_one, sub_zero, div_one]

private lemma pmfProb_eq_zero (μ : CostedPMF ℝ) :
    pmfProb μ (fun x => x.val = 0) = 1 - pmfNonzeroProb μ := by
  rw [pmfNonzeroProb_def, ← pmfProb_compl]
  exact pmfProb_congr μ fun x => not_not.symm

private lemma filter_indicator_tsum_eq {α : Type*} (μ : PMF α) (P : α → Prop) :
    (∑' x : α, {y : α | P y}.indicator μ x) = ENNReal.ofReal (pmfProb μ P) := by
  classical
  rw [pmfProb_eq_pmfExp, pmfExp_def, ENNReal.ofReal_tsum_of_nonneg
    (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    (pmf_indicator_summable μ P)]
  refine tsum_congr fun x => ?_
  by_cases hx : P x
  · have hmem : x ∈ {y : α | P y} := hx
    rw [Set.indicator_of_mem hmem]
    simp only [hx, ↓reduceIte, mul_one, ENNReal.ofReal_toReal (μ.apply_ne_top x)]
  · have hnmem : x ∉ {y : α | P y} := hx
    rw [Set.indicator_of_notMem hnmem]
    simp only [hx, ↓reduceIte, mul_zero, ENNReal.ofReal_zero]

private lemma filter_toReal_eq {α : Type*} (μ : PMF α) (P : α → Prop) [DecidablePred P]
    (hsupp : ∃ a ∈ {y : α | P y}, a ∈ μ.support) (hp : 0 < pmfProb μ P) (x : α) :
    (μ.filter {y | P y} hsupp x).toReal = if P x then (μ x).toReal / pmfProb μ P else 0 := by
  rw [PMF.filter_apply, filter_indicator_tsum_eq]
  by_cases hx : P x
  · have hmem : x ∈ {y : α | P y} := hx
    rw [Set.indicator_of_mem hmem, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hp.le, div_eq_mul_inv]
    simp only [hx, ↓reduceIte]
  · have hnmem : x ∉ {y : α | P y} := hx
    rw [Set.indicator_of_notMem hnmem, zero_mul, ENNReal.toReal_zero]
    simp only [hx, ↓reduceIte]

private lemma filter_summable_of_nonneg {α : Type*} {μ : PMF α} {P : α → Prop}
    (hsupp : ∃ a ∈ {y : α | P y}, a ∈ μ.support) (hp : 0 < pmfProb μ P)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hs : Summable (fun x => (μ x).toReal * f x)) :
    Summable (fun x => (μ.filter {y | P y} hsupp x).toReal * f x) := by
  classical
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hf x))
    (fun x => ?_) (hs.div_const (pmfProb μ P))
  rw [filter_toReal_eq μ P hsupp hp x]
  split_ifs
  · rw [div_mul_eq_mul_div]
  · rw [zero_mul]; exact div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hf x)) hp.le

private lemma filter_ne_zero_mean {μ : CostedPMF ℝ}
    (hsupp : ∃ a ∈ {x : CostedOutcome ℝ | x.val ≠ 0}, a ∈ μ.support)
    (hτ_pos : 0 < pmfNonzeroProb μ) :
    pmfMean (μ.filter {x | x.val ≠ 0} hsupp) = pmfMean μ / pmfNonzeroProb μ := by
  classical
  rw [pmfMean_def, pmfMean_def, pmfExp_def, pmfExp_def, ← tsum_div_const]
  refine tsum_congr fun x => ?_
  rw [filter_toReal_eq μ (fun x : CostedOutcome ℝ => x.val ≠ 0) hsupp hτ_pos x,
    ← pmfNonzeroProb_def]
  by_cases hx : x.val = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_div]
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, div_mul_eq_mul_div]

private lemma filter_ne_zero_secondMoment {μ : CostedPMF ℝ}
    (hsupp : ∃ a ∈ {x : CostedOutcome ℝ | x.val ≠ 0}, a ∈ μ.support)
    (hτ_pos : 0 < pmfNonzeroProb μ) :
    pmfSecondMoment (μ.filter {x | x.val ≠ 0} hsupp) =
      pmfSecondMoment μ / pmfNonzeroProb μ := by
  classical
  rw [pmfSecondMoment_def, pmfSecondMoment_def, pmfExp_def, pmfExp_def, ← tsum_div_const]
  refine tsum_congr fun x => ?_
  rw [filter_toReal_eq μ (fun x : CostedOutcome ℝ => x.val ≠ 0) hsupp hτ_pos x,
    ← pmfNonzeroProb_def]
  by_cases hx : x.val = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte]; ring
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, div_mul_eq_mul_div]

private lemma filter_split_exp {μ : CostedPMF ℝ}
    (hsupp_nz : ∃ a ∈ {x : CostedOutcome ℝ | x.val ≠ 0}, a ∈ μ.support)
    (hsupp_z : ∃ a ∈ {x : CostedOutcome ℝ | x.val = 0}, a ∈ μ.support)
    (hτ_pos : 0 < pmfNonzeroProb μ) (hτ1 : pmfNonzeroProb μ < 1)
    {f : CostedOutcome ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : Summable (fun x => (μ x).toReal * f x)) :
    pmfNonzeroProb μ * pmfExp (μ.filter {x | x.val ≠ 0} hsupp_nz) f +
      (1 - pmfNonzeroProb μ) * pmfExp (μ.filter {x | x.val = 0} hsupp_z) f =
      pmfExp μ f := by
  classical
  have h1τ_pos : 0 < 1 - pmfNonzeroProb μ := sub_pos.mpr hτ1
  have hpz : 0 < pmfProb μ (fun x => x.val = 0) := by rwa [pmfProb_eq_zero]
  have hs_nz := filter_summable_of_nonneg hsupp_nz hτ_pos hf hs
  have hs_z := filter_summable_of_nonneg hsupp_z hpz hf hs
  rw [pmfExp_def, pmfExp_def, pmfExp_def, ← tsum_mul_left, ← tsum_mul_left,
    ← (hs_nz.mul_left _).tsum_add (hs_z.mul_left _)]
  refine tsum_congr fun x => ?_
  rw [filter_toReal_eq μ (fun y : CostedOutcome ℝ => y.val ≠ 0) hsupp_nz hτ_pos x,
    filter_toReal_eq μ (fun y : CostedOutcome ℝ => y.val = 0) hsupp_z hpz x,
    ← pmfNonzeroProb_def, pmfProb_eq_zero]
  by_cases hx : x.val = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero, zero_add]
    field_simp [ne_of_gt h1τ_pos]
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, zero_mul, mul_zero, add_zero]
    field_simp [ne_of_gt hτ_pos]

private lemma recipSeries_geomBind_secondMoment {τ r M : ℝ}
    (hτ_pos : 0 < τ) (hτ1 : τ < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hM0 : 0 ≤ M) (hM1 : M < 1)
    (inner : ℕ → CostedPMF ℝ)
    (hfin : ∀ j, HasFiniteMoments (inner j))
    (hsq_eq : ∀ j, pmfSecondMoment (inner j) =
      ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1))) :
    Summable (fun z : CostedOutcome ℝ =>
      ((geomPMF τ hτ_pos.le hτ1).bind inner z).toReal * z.val ^ 2) ∧
    pmfSecondMoment ((geomPMF τ hτ_pos.le hτ1).bind inner) =
      (1 + r) / ((1 - r) * (1 - M)) := by
  have hswap2 := recipSeries_geom_swap2 hτ_pos hτ1 hr0 hr1 hM0 hM1
  have hterm : ∀ j : ℕ,
      (geomPMF τ hτ_pos.le hτ1 j).toReal * pmfExp (inner j) (fun z => z.val ^ 2) =
        (τ ^ j * (1 - τ)) *
          ∑ h ∈ Finset.range (j + 1),
            (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)) := fun j => by
    rw [geomPMF_toReal, ← pmfSecondMoment_def, hsq_eq j]
  have hbind := pmfExp_bind_nonneg (geomPMF τ hτ_pos.le hτ1) inner (h := fun z => z.val ^ 2)
    (fun _ => sq_nonneg _) (fun j => (hfin j).summable_sq)
    (hswap2.summable.congr fun j => (hterm j).symm)
  refine ⟨hbind.1, ?_⟩
  rw [pmfSecondMoment_def, hbind.2, pmfExp_def, tsum_congr hterm, hswap2.tsum_eq]

private lemma recipSeries_geomBind_mean {τ r M : ℝ}
    (hτ_pos : 0 < τ) (hτ1 : τ < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hM0 : 0 ≤ M) (hM1 : M < 1)
    (inner : ℕ → CostedPMF ℝ)
    (hfin : ∀ j, HasFiniteMoments (inner j))
    (hmean_eq : ∀ j, pmfMean (inner j) = ∑ h ∈ Finset.range (j + 1), (r / τ) ^ h)
    (hsq_eq : ∀ j, pmfSecondMoment (inner j) =
      ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1))) :
    pmfMean ((geomPMF τ hτ_pos.le hτ1).bind inner) = (1 - r)⁻¹ := by
  have hswap1 := recipSeries_geom_swap1 hτ_pos hτ1 hr0 hr1
  have hswap2 := recipSeries_geom_swap2 hτ_pos hτ1 hr0 hr1 hM0 hM1
  have hgeom1 := geomPMF_hasSum_one hτ_pos.le hτ1
  have habs_le : ∀ j, pmfExp (inner j) (fun z => |z.val|) ≤ 1 + pmfSecondMoment (inner j) :=
    fun j => by
      have h1 : pmfExp (inner j) (fun z => |z.val|) ≤ pmfExp (inner j) (fun z => 1 + z.val ^ 2) :=
        pmfExp_mono (inner j) (hfin j).summable_abs
          (((pmf_toReal_summable _).add (hfin j).summable_sq).congr fun z => by ring)
          fun z => abs_le_one_add_sq z.val
      rwa [pmfExp_add (inner j) ((pmf_toReal_summable _).mul_right 1) (hfin j).summable_sq,
        pmfExp_const, ← pmfSecondMoment_def] at h1
  have houter : Summable (fun j : ℕ =>
      (geomPMF τ hτ_pos.le hτ1 j).toReal * pmfExp (inner j) (fun z => |z.val|)) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg ENNReal.toReal_nonneg (pmfExp_nonneg _ fun _ => abs_nonneg _))
      (fun j => mul_le_mul_of_nonneg_left (habs_le j) ENNReal.toReal_nonneg)
      ((hgeom1.summable.add hswap2.summable).congr fun j => by
        rw [geomPMF_toReal, hsq_eq j]; ring)
  have hbind := pmfExp_bind_of_abs (geomPMF τ hτ_pos.le hτ1) inner (h := fun z => z.val)
    (fun j => (hfin j).summable_abs) houter
  have hterm : ∀ j : ℕ,
      (geomPMF τ hτ_pos.le hτ1 j).toReal * pmfExp (inner j) (fun z => z.val) =
        (τ ^ j * (1 - τ)) * ∑ h ∈ Finset.range (j + 1), (r / τ) ^ h := fun j => by
    rw [geomPMF_toReal, ← pmfMean_def, hmean_eq j]
  rw [pmfMean_def, hbind.2, pmfExp_def, tsum_congr hterm, hswap1.tsum_eq]

private lemma recipSeries_geomBind_linear_cost {τ a b : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (inner : ℕ → CostedPMF ℝ) (f : CostedOutcome ℝ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (hsumm : ∀ j, Summable (fun z => (inner j z).toReal * f z))
    (hval : ∀ j, pmfExp (inner j) f = (j : ℝ) * a + b) :
    Summable (fun z : CostedOutcome ℝ =>
      ((geomPMF τ hτ0 hτ1).bind inner z).toReal * f z) ∧
    pmfExp ((geomPMF τ hτ0 hτ1).bind inner) f = (τ * a + (1 - τ) * b) / (1 - τ) := by
  have hgeom1 := geomPMF_hasSum_one hτ0 hτ1
  have hgeomj := geomPMF_hasSum_coe hτ0 hτ1
  have hterm : ∀ j : ℕ,
      (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) f =
        a * ((τ ^ j * (1 - τ)) * (j : ℝ)) + b * (τ ^ j * (1 - τ)) := fun j => by
    rw [geomPMF_toReal, hval j]; ring
  have hbind := pmfExp_bind_nonneg (geomPMF τ hτ0 hτ1) inner hf hsumm
    (((hgeomj.summable.mul_left a).add (hgeom1.summable.mul_left b)).congr fun j =>
      (hterm j).symm)
  refine ⟨hbind.1, ?_⟩
  rw [hbind.2, pmfExp_def, tsum_congr hterm,
    (hgeomj.summable.mul_left a).tsum_add (hgeom1.summable.mul_left b),
    tsum_mul_left, tsum_mul_left, hgeomj.tsum_eq, hgeom1.tsum_eq, mul_one]
  field_simp [sub_ne_zero.mpr (ne_of_gt hτ1)]

private lemma recipSeriesPMF_correctness_pos {μ : CostedPMF ℝ} (hfin : HasFiniteMoments μ)
    (hr0 : 0 ≤ pmfMean μ) (hr1 : pmfMean μ < 1) (hM1 : pmfSecondMoment μ < 1)
    (hτ1 : pmfNonzeroProb μ < 1) (hτz : pmfNonzeroProb μ ≠ 0) :
    RecipSeriesSpec μ := by
  set r := pmfMean μ
  set M := pmfSecondMoment μ
  set τ := pmfNonzeroProb μ
  have hτ_pos : 0 < τ := lt_of_le_of_ne (pmfProb_nonneg μ _) (Ne.symm hτz)
  have hM0 : 0 ≤ M := pmfExp_nonneg μ fun x => sq_nonneg x.val
  have hsupp_nz : ∃ a ∈ {x : CostedOutcome ℝ | x.val ≠ 0}, a ∈ μ.support := by
    rcases pmf_exists_support_ne_zero hτz with ⟨x, hx, hne⟩; exact ⟨x, hne, hx⟩
  have hsupp_z : ∃ a ∈ {x : CostedOutcome ℝ | x.val = 0}, a ∈ μ.support := by
    rcases pmf_exists_support_eq_zero hτ1 with ⟨x, hx, heq⟩; exact ⟨x, heq, hx⟩
  let μ_nz : CostedPMF ℝ := μ.filter {x | x.val ≠ 0} hsupp_nz
  let μ_z : CostedPMF ℝ := μ.filter {x | x.val = 0} hsupp_z
  have hdef : recipSeriesPMF μ =
      (geomPMF τ hτ_pos.le hτ1).bind (recipSeriesInner μ_nz μ_z) := by
    have hτ1' : pmfNonzeroProb μ < 1 := hτ1
    have hτz' : pmfNonzeroProb μ ≠ 0 := hτz
    unfold recipSeriesPMF
    simp only [hτ1', hτz', ↓reduceDIte]
    rfl
  have hpz : 0 < pmfProb μ (fun x => x.val = 0) := by rw [pmfProb_eq_zero]; linarith
  have hfin_nz : HasFiniteMoments μ_nz :=
    ⟨filter_summable_of_nonneg hsupp_nz hτ_pos (fun _ => sq_nonneg _) hfin.summable_sq,
      filter_summable_of_nonneg hsupp_nz hτ_pos (fun _ => Nat.cast_nonneg _) hfin.summable_queries,
      filter_summable_of_nonneg hsupp_nz hτ_pos (fun _ => Nat.cast_nonneg _) hfin.summable_steps⟩
  have hcost_z : HasFiniteCost μ_z :=
    ⟨filter_summable_of_nonneg hsupp_z hpz (fun _ => Nat.cast_nonneg _) hfin.summable_queries,
      filter_summable_of_nonneg hsupp_z hpz (fun _ => Nat.cast_nonneg _) hfin.summable_steps⟩
  have hinner := recipSeries_inner_spec μ_nz μ_z hfin_nz hcost_z
    (filter_ne_zero_mean hsupp_nz hτ_pos) (filter_ne_zero_secondMoment hsupp_nz hτ_pos)
  have hsq := recipSeries_geomBind_secondMoment hτ_pos hτ1 hr0 hr1 hM0 hM1
    (recipSeriesInner μ_nz μ_z) (fun j => (hinner j).finite) (fun j => (hinner j).secondMoment)
  have hmean := recipSeries_geomBind_mean hτ_pos hτ1 hr0 hr1 hM0 hM1
    (recipSeriesInner μ_nz μ_z) (fun j => (hinner j).finite)
    (fun j => (hinner j).mean) (fun j => (hinner j).secondMoment)
  have hq := recipSeries_geomBind_linear_cost hτ_pos.le hτ1 (recipSeriesInner μ_nz μ_z)
    (fun z => (z.queries : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun j => (hinner j).finite.summable_queries) (fun j => (hinner j).expQueries)
  have ht := recipSeries_geomBind_linear_cost hτ_pos.le hτ1 (recipSeriesInner μ_nz μ_z)
    (fun z => (z.steps : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun j => (hinner j).finite.summable_steps) (fun j => (hinner j).expSteps)
  have hq_comb := filter_split_exp hsupp_nz hsupp_z hτ_pos hτ1
    (fun z => Nat.cast_nonneg z.queries) hfin.summable_queries
  have ht_comb := filter_split_exp hsupp_nz hsupp_z hτ_pos hτ1
    (fun z => Nat.cast_nonneg z.steps) hfin.summable_steps
  rw [← pmfExpQueries_def, ← pmfExpQueries_def, ← pmfExpQueries_def] at hq_comb
  rw [← pmfExpSteps_def, ← pmfExpSteps_def, ← pmfExpSteps_def] at ht_comb
  refine ⟨⟨hdef.symm ▸ hsq.1, hdef.symm ▸ hq.1, hdef.symm ▸ ht.1⟩,
    hdef.symm ▸ hmean, hdef.symm ▸ hsq.2, ?_, ?_⟩
  · rw [hdef, pmfExpQueries_def, hq.2, hq_comb]
  · rw [hdef, pmfExpSteps_def, ht.2]
    congr 1
    linarith [ht_comb]

/-- **Lemma 5.4 (`lem:reciprocal-correctness`, Zero-terminated reciprocal series)**
(Section 5.2.1): for any `μ : CostedPMF ℝ` with finite moments satisfying
`r = E[Y] ∈ [0, 1)`, `M = E[Y^2] < 1`, and `τ = Pr[Y ≠ 0] < 1`, `recipSeriesPMF μ`
(**Algorithm 3**, `RecipEst`) satisfies `RecipSeriesSpec μ`. -/
theorem recipSeriesPMF_correctness (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ)
    (hr0 : 0 ≤ pmfMean μ) (hr1 : pmfMean μ < 1) (hM1 : pmfSecondMoment μ < 1)
    (hτ1 : pmfNonzeroProb μ < 1) :
    RecipSeriesSpec μ := by
  by_cases hτz : pmfNonzeroProb μ = 0
  · exact recipSeriesPMF_correctness_zero hfin hτ1 hτz
  · exact recipSeriesPMF_correctness_pos hfin hr0 hr1 hM1 hτ1 hτz

end ReciprocalSeries

end Papers.arxiv_2608_08616
