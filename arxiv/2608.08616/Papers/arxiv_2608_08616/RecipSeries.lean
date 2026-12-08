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
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2.1: Zero-Terminated Reciprocal Series (Algorithm 3 & Lemma 11)

This module formalizes Algorithm 3 (`RecipEst`) and **Lemma 11**
(`lem:reciprocal-correctness`, Zero-terminated reciprocal series) of
Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
"A Counting and Sampling Lovász Local Lemma" (`arXiv:2608.08616v3`):

- `geomPMF`: geometric distribution on `ℕ` with failure probability `τ ∈ [0, 1)`.
- `recipIterPMF`: `j` independent nonzero iterations tracking `(W, P, queries, steps)`.
- `recipSeriesPMF`: Algorithm 3 (`RecipEst`) realizing `W = 1 + Y_1 + Y_1 Y_2 + ...`
  stopped at the first `Y_j = 0`.
- `recipSeriesPMF_correctness`: Lemma 11, proving finite second moment and expected costs,
  `E[W] = (1 - r)⁻¹`, `E[W^2] = (1 + r) / ((1 - r)(1 - M))`,
  `E[queries] = C_q / (1 - τ)`, and `E[steps] = (C_t + 1) / (1 - τ)`.
-/

public section

open Finset
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2608_08616

/-! ### 2. Zero-Terminated Reciprocal Series (Algorithm 3 & Lemma 11) -/

section ReciprocalSeries

/-- Geometric distribution on `ℕ` with failure probability `τ ∈ [0, 1)`:
`j` has mass `τ^j (1 - τ)`. -/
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

/-- Iterated partial-sum/product distribution for `j` i.i.d. nonzero draws from `μ_nz`,
tracking `((W, P), q, t)` starting at `((1, 1), 0, 0)`. -/
noncomputable def recipIterPMF (μ_nz : CostedPMF ℝ) : ℕ → PMF ((ℝ × ℝ) × ℕ × ℕ)
  | 0 => PMF.pure ((1, 1), 0, 0)
  | j + 1 =>
    (recipIterPMF μ_nz j).bind fun s =>
      μ_nz.map fun y =>
        ((s.1.1 + s.1.2 * y.1, s.1.2 * y.1), s.2.1 + y.2.1, s.2.2 + y.2.2 + 1)

private lemma pmf_exists_support_ne_zero {μ : CostedPMF ℝ} (hτ0 : pmfNonzeroProb μ ≠ 0) :
    ∃ x ∈ μ.support, x.1 ≠ 0 := by
  by_contra hno
  push Not at hno
  have h0 : pmfNonzeroProb μ = 0 := by
    unfold pmfNonzeroProb pmfProb pmfExp
    refine (tsum_congr fun x => ?_).trans tsum_zero
    dsimp only
    by_cases hx : x.1 ≠ 0
    · have hnot : x ∉ μ.support := fun hm => hx (hno x hm)
      have hμ0 : μ x = 0 := by rw [PMF.mem_support_iff, not_not] at hnot; exact hnot
      simp [hx, hμ0]
    · simp [hx]
  exact hτ0 h0

private lemma pmf_exists_support_eq_zero {μ : CostedPMF ℝ} (hτ1 : pmfNonzeroProb μ < 1) :
    ∃ x ∈ μ.support, x.1 = 0 := by
  by_contra hno
  push Not at hno
  have h1 : pmfNonzeroProb μ = 1 := by
    calc pmfNonzeroProb μ
        = ∑' x : ℝ × ℕ × ℕ, (μ x).toReal := by
          unfold pmfNonzeroProb pmfProb pmfExp
          refine tsum_congr fun x => ?_
          dsimp only
          by_cases hm : x ∈ μ.support
          · simp [hno x hm]
          · have hμ0 : μ x = 0 := by rw [PMF.mem_support_iff, not_not] at hm; exact hm
            simp [hμ0]
      _ = 1 := pmf_toReal_tsum μ
  linarith

/-- **Algorithm 3 (`RecipEst`)**: zero-terminated reciprocal series `W = 1 + Y_1 + Y_1 Y_2 + ...`
stopping at the first index `j` with `Y_j = 0`. Returns `costPure 1` if `τ ≥ 1` (unreachable
under Lemma 11's hypotheses). -/
noncomputable def recipSeriesPMF (μ : CostedPMF ℝ) : CostedPMF ℝ :=
  if hτ : pmfNonzeroProb μ < 1 then
    if hτ0 : pmfNonzeroProb μ = 0 then
      μ.map fun s => (1, s.2.1, s.2.2 + 1)
    else
      -- Conditioning `μ` on `{Y ≠ 0}` and `{Y = 0}` via `PMF.filter`.
      let μ_nz : CostedPMF ℝ := μ.filter {x | x.1 ≠ 0} (by
        rcases pmf_exists_support_ne_zero hτ0 with ⟨x, hx, hne⟩; exact ⟨x, hne, hx⟩)
      let μ_z : CostedPMF ℝ := μ.filter {x | x.1 = 0} (by
        rcases pmf_exists_support_eq_zero hτ with ⟨x, hx, heq⟩; exact ⟨x, heq, hx⟩)
      (geomPMF (pmfNonzeroProb μ) (pmfProb_nonneg μ _) hτ).bind fun j =>
        (recipIterPMF μ_nz j).bind fun s =>
          μ_z.map fun y => (s.1.1, s.2.1 + y.2.1, s.2.2 + y.2.2 + 1)
  else
    costPure 1

private lemma tsum_ennreal_ite_ge (k : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, if k ≤ j then f j else 0) = ∑' d : ℕ, f (k + d) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [tsum_eq_zero_add' (f := fun j => if k + 1 ≤ j then f j else 0) CompleteLattice.summable]
    have h0 : ¬(k + 1 ≤ 0) := by omega
    simp only [h0, ↓reduceIte, zero_add, Nat.succ_le_succ_iff]
    simpa only [Nat.add_right_comm k 1] using ih (fun j => f (j + 1))

/-- Helper: exact moments of `recipIterPMF μ_nz j` given `E[Z] = a` and `E[Z^2] = b`. -/
private lemma recipIterPMF_moments (μ_nz : CostedPMF ℝ) (hfin : HasFiniteMoments μ_nz) :
    let a := pmfMean μ_nz
    let b := pmfSecondMoment μ_nz
    ∀ j : ℕ,
      (Summable fun s : (ℝ × ℝ) × ℕ × ℕ =>
        (recipIterPMF μ_nz j s).toReal * s.1.1 ^ 2) ∧
      (Summable fun s : (ℝ × ℝ) × ℕ × ℕ =>
        (recipIterPMF μ_nz j s).toReal * s.1.2 ^ 2) ∧
      (Summable fun s : (ℝ × ℝ) × ℕ × ℕ =>
        (recipIterPMF μ_nz j s).toReal * (s.2.1 : ℝ)) ∧
      (Summable fun s : (ℝ × ℝ) × ℕ × ℕ =>
        (recipIterPMF μ_nz j s).toReal * (s.2.2 : ℝ)) ∧
      pmfExp (recipIterPMF μ_nz j) (fun s => s.1.1) = ∑ h ∈ Finset.range (j + 1), a ^ h ∧
      pmfExp (recipIterPMF μ_nz j) (fun s => s.1.2) = a ^ j ∧
      pmfExp (recipIterPMF μ_nz j) (fun s => s.1.2 ^ 2) = b ^ j ∧
      pmfExp (recipIterPMF μ_nz j) (fun s => s.1.1 * s.1.2) =
        ∑ h ∈ Finset.range (j + 1), b ^ h * a ^ (j - h) ∧
      pmfExp (recipIterPMF μ_nz j) (fun s => s.1.1 ^ 2) =
        ∑ h ∈ Finset.range (j + 1),
          b ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), a ^ (m + 1)) ∧
      pmfExp (recipIterPMF μ_nz j) (fun s => (s.2.1 : ℝ)) = (j : ℝ) * pmfExpQueries μ_nz ∧
      pmfExp (recipIterPMF μ_nz j) (fun s => (s.2.2 : ℝ)) =
        (j : ℝ) * (pmfExpSteps μ_nz + 1) := by
  intro a b j
  induction j with
  | zero =>
    have hp : ∀ f : (ℝ × ℝ) × ℕ × ℕ → ℝ,
        Summable (fun s => (recipIterPMF μ_nz 0 s).toReal * f s) ∧
        pmfExp (recipIterPMF μ_nz 0) f = f ((1, 1), 0, 0) := fun f => by
      have hsupp : ∀ s, s ≠ ((1, 1), 0, 0) → (recipIterPMF μ_nz 0 s).toReal * f s = 0 :=
        fun s hs => by simp [recipIterPMF, PMF.pure_apply, hs]
      refine ⟨summable_of_ne_finset_zero (s := {((1, 1), 0, 0)})
        (fun s hs => hsupp s (by simpa using hs)), ?_⟩
      unfold pmfExp; rw [tsum_eq_single ((1, 1), 0, 0) hsupp]; simp [recipIterPMF]
    refine ⟨(hp _).1, (hp _).1, (hp _).1, (hp _).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [(hp _).2]
  | succ k ih =>
    rcases ih with ⟨hW2, hP2, hQ, hT, hEW, hEP, hEP2, hEWP, hEW2, hEQ, hET⟩
    let ν := recipIterPMF μ_nz k
    let stepFn (s : (ℝ × ℝ) × ℕ × ℕ) (y : ℝ × ℕ × ℕ) :=
      ((s.1.1 + s.1.2 * y.1, s.1.2 * y.1), s.2.1 + y.2.1, s.2.2 + y.2.2 + 1)
    let step (s : (ℝ × ℝ) × ℕ × ℕ) : PMF ((ℝ × ℝ) × ℕ × ℕ) :=
      μ_nz.map (stepFn s)
    have hW_abs : Summable fun s => (ν s).toReal * |s.1.1| :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun s => by
          have : |s.1.1| ≤ 1 + s.1.1 ^ 2 := by
            rcases le_total 0 s.1.1 with h | h
            · rw [abs_of_nonneg h]; nlinarith
            · rw [abs_of_nonpos h]; nlinarith
          nlinarith [pmf_toReal_nonneg ν s])
        ((pmf_toReal_summable ν).add hW2)
    have hP_abs : Summable fun s => (ν s).toReal * |s.1.2| :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun s => by
          have : |s.1.2| ≤ 1 + s.1.2 ^ 2 := by
            rcases le_total 0 s.1.2 with h | h
            · rw [abs_of_nonneg h]; nlinarith
            · rw [abs_of_nonpos h]; nlinarith
          nlinarith [pmf_toReal_nonneg ν s])
        ((pmf_toReal_summable ν).add hP2)
    have hWP_abs : Summable fun s => (ν s).toReal * |s.1.1 * s.1.2| :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun s => by
          have : |s.1.1 * s.1.2| ≤ s.1.1 ^ 2 + s.1.2 ^ 2 := by
            rw [abs_mul]
            nlinarith [sq_abs s.1.1, sq_abs s.1.2, sq_nonneg (|s.1.1| - |s.1.2|)]
          nlinarith [pmf_toReal_nonneg ν s])
        (hW2.add hP2)
    -- Step-wise expectation helpers:
    -- 1. `P' ^ 2 = P^2 * y^2`:
    have hP2_in : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        Summable (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * (s.1.2 * y.1) ^ 2) := fun s => by
      have : (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * (s.1.2 * y.1) ^ 2) =
          fun y => s.1.2 ^ 2 * ((μ_nz y).toReal * y.1 ^ 2) := by ext y; ring
      rw [this]; exact hfin.summable_sq.mul_left _
    have hP2_val : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        pmfExp (step s) (fun z => z.1.2 ^ 2) = s.1.2 ^ 2 * b := fun s => by
      rw [(pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => z.1.2 ^ 2)
        (fun _ => sq_nonneg _) (hP2_in s)).2]
      unfold b pmfSecondMoment pmfExp
      dsimp only [Function.comp_apply, stepFn]
      rw [← tsum_mul_left]; exact tsum_congr fun y => by ring
    have hP2_step := pmfExp_bind_nonneg ν step (h := fun s => s.1.2 ^ 2) (fun _ => sq_nonneg _)
      (fun s => (pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => z.1.2 ^ 2)
        (fun _ => sq_nonneg _) (hP2_in s)).1)
      (by
        simp_rw [hP2_val]
        have : (fun s => (ν s).toReal * (s.1.2 ^ 2 * b)) =
            fun s => b * ((ν s).toReal * s.1.2 ^ 2) := by ext s; ring
        rw [this]; exact hP2.mul_left _)
    -- 2. `W' ^ 2 = W^2 + 2 W P y + P^2 y^2`:
    have hW2_in : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        Summable (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * (s.1.1 + s.1.2 * y.1) ^ 2) :=
      fun s => by
        have : (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * (s.1.1 + s.1.2 * y.1) ^ 2) =
            fun y => s.1.1 ^ 2 * (μ_nz y).toReal +
              (2 * s.1.1 * s.1.2) * ((μ_nz y).toReal * y.1) +
              s.1.2 ^ 2 * ((μ_nz y).toReal * y.1 ^ 2) := by ext y; ring
        rw [this]
        exact (((pmf_toReal_summable μ_nz).mul_left _).add (hfin.summable_val.mul_left _)).add
          (hfin.summable_sq.mul_left _)
    have hW2_val : ∀ s : (ℝ × ℝ) × ℕ × ℕ, pmfExp (step s) (fun z => z.1.1 ^ 2) =
        s.1.1 ^ 2 + 2 * s.1.1 * s.1.2 * a + s.1.2 ^ 2 * b := fun s => by
      rw [(pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => z.1.1 ^ 2)
        (fun _ => sq_nonneg _) (hW2_in s)).2]
      unfold a b pmfMean pmfSecondMoment pmfExp
      dsimp only [Function.comp_apply, stepFn]
      have heq : (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * (s.1.1 + s.1.2 * y.1) ^ 2) =
          fun y => s.1.1 ^ 2 * (μ_nz y).toReal +
            (2 * s.1.1 * s.1.2) * ((μ_nz y).toReal * y.1) +
            s.1.2 ^ 2 * ((μ_nz y).toReal * y.1 ^ 2) := by ext y; ring
      rw [heq,
        (((pmf_toReal_summable μ_nz).mul_left _).add (hfin.summable_val.mul_left _)).tsum_add
          (hfin.summable_sq.mul_left _),
        ((pmf_toReal_summable μ_nz).mul_left _).tsum_add (hfin.summable_val.mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, pmf_toReal_tsum μ_nz, mul_one]
    have hWP_val_summ : Summable (fun s => (ν s).toReal * (s.1.1 * s.1.2)) := by
      refine Summable.of_norm ?_
      have : ∀ s, ‖(ν s).toReal * (s.1.1 * s.1.2)‖ = (ν s).toReal * |s.1.1 * s.1.2| :=
        fun s => by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      simp_rw [this]; exact hWP_abs
    have hW2_step := pmfExp_bind_nonneg ν step (h := fun s => s.1.1 ^ 2) (fun _ => sq_nonneg _)
      (fun s => (pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => z.1.1 ^ 2)
        (fun _ => sq_nonneg _) (hW2_in s)).1)
      (by
        simp_rw [hW2_val]
        have : (fun s => (ν s).toReal * (s.1.1 ^ 2 + 2 * s.1.1 * s.1.2 * a + s.1.2 ^ 2 * b)) =
            fun s => (ν s).toReal * s.1.1 ^ 2 + (2 * a) * ((ν s).toReal * (s.1.1 * s.1.2)) +
              b * ((ν s).toReal * s.1.2 ^ 2) := by ext s; ring
        rw [this]
        exact (hW2.add (hWP_val_summ.mul_left _)).add (hP2.mul_left _))
    -- 3. `W' = W + P y`:
    have hW_in : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        Summable (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * |s.1.1 + s.1.2 * y.1|) := fun s =>
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun y => by
          have : |s.1.1 + s.1.2 * y.1| ≤ |s.1.1| + |s.1.2| * |y.1| :=
            (abs_add_le _ _).trans (by rw [abs_mul])
          nlinarith [pmf_toReal_nonneg μ_nz y])
        (((pmf_toReal_summable μ_nz).mul_left |s.1.1|).add
          (hfin.summable_abs.mul_left |s.1.2|))
    have hW_step := pmfExp_bind_of_abs ν step (h := fun s => s.1.1)
      (fun s => (pmfExp_map_of_abs μ_nz (stepFn s) (f := fun z => z.1.1) (hW_in s)).1)
      (Summable.of_nonneg_of_le
        (fun _ => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ => by positivity))
        (fun s => by
          rw [(pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => |z.1.1|)
            (fun _ => abs_nonneg _) (hW_in s)).2]
          have h1 : pmfExp μ_nz (fun y => |s.1.1 + s.1.2 * y.1|) ≤
              |s.1.1| + |s.1.2| * pmfExp μ_nz (fun y => |y.1|) := by
            have hle : ∀ y : ℝ × ℕ × ℕ, (μ_nz y).toReal * |s.1.1 + s.1.2 * y.1| ≤
                |s.1.1| * (μ_nz y).toReal + |s.1.2| * ((μ_nz y).toReal * |y.1|) := fun y => by
              have := (abs_add_le s.1.1 (s.1.2 * y.1)).trans (by rw [abs_mul])
              nlinarith [pmf_toReal_nonneg μ_nz y]
            calc pmfExp μ_nz (fun y => |s.1.1 + s.1.2 * y.1|)
                = ∑' y, (μ_nz y).toReal * |s.1.1 + s.1.2 * y.1| := rfl
              _ ≤ ∑' y, (|s.1.1| * (μ_nz y).toReal + |s.1.2| * ((μ_nz y).toReal * |y.1|)) :=
                  (hW_in s).tsum_le_tsum hle
                    (((pmf_toReal_summable μ_nz).mul_left _).add (hfin.summable_abs.mul_left _))
              _ = |s.1.1| * 1 + |s.1.2| * pmfExp μ_nz (fun y => |y.1|) := by
                  rw [((pmf_toReal_summable μ_nz).mul_left _).tsum_add
                    (hfin.summable_abs.mul_left _),
                    tsum_mul_left, tsum_mul_left, pmf_toReal_tsum μ_nz]; rfl
              _ = |s.1.1| + |s.1.2| * pmfExp μ_nz (fun y => |y.1|) := by ring
          have h1' : pmfExp μ_nz ((fun z : (ℝ × ℝ) × ℕ × ℕ => |z.1.1|) ∘ stepFn s) ≤
              |s.1.1| + |s.1.2| * pmfExp μ_nz (fun y => |y.1|) := h1
          have hmul := mul_le_mul_of_nonneg_left h1' (pmf_toReal_nonneg ν s)
          change (ν s).toReal *
              pmfExp μ_nz ((fun z : (ℝ × ℝ) × ℕ × ℕ => |z.1.1|) ∘ stepFn s) ≤
            (ν s).toReal * |s.1.1| + (ν s).toReal * |s.1.2| * pmfExp μ_nz (fun y => |y.1|)
          linarith)
        (hW_abs.add (hP_abs.mul_right (pmfExp μ_nz (fun y => |y.1|)))))
    -- 4. `P' = P * y`:
    have hP_in : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        Summable (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * |s.1.2 * y.1|) := fun s => by
      have : (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * |s.1.2 * y.1|) =
          fun y => |s.1.2| * ((μ_nz y).toReal * |y.1|) := by ext y; rw [abs_mul]; ring
      rw [this]; exact hfin.summable_abs.mul_left _
    have hP_step := pmfExp_bind_of_abs ν step (h := fun s => s.1.2)
      (fun s => (pmfExp_map_of_abs μ_nz (stepFn s) (f := fun z => z.1.2) (hP_in s)).1)
      (by
        have hval : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
            pmfExp (step s) (fun z => |z.1.2|) = |s.1.2| * pmfExp μ_nz (fun y => |y.1|) :=
          fun s => by
            rw [(pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => |z.1.2|)
              (fun _ => abs_nonneg _) (hP_in s)).2]
            unfold pmfExp; dsimp only [Function.comp_apply, stepFn]
            rw [← tsum_mul_left]
            exact tsum_congr fun y => by rw [abs_mul]; ring
        simp_rw [hval]
        have : (fun s => (ν s).toReal * (|s.1.2| * pmfExp μ_nz (fun y => |y.1|))) =
            fun s => pmfExp μ_nz (fun y => |y.1|) * ((ν s).toReal * |s.1.2|) := by ext s; ring
        rw [this]; exact hP_abs.mul_left _)
    -- 5. `W' * P' = W P y + P^2 y^2`:
    have hWP_bound : ∀ (s : (ℝ × ℝ) × ℕ × ℕ) (y : ℝ × ℕ × ℕ),
        |(s.1.1 + s.1.2 * y.1) * (s.1.2 * y.1)| ≤
          |s.1.1 * s.1.2| * |y.1| + s.1.2 ^ 2 * y.1 ^ 2 := fun s y => by
      have h1 : (s.1.1 + s.1.2 * y.1) * (s.1.2 * y.1) =
          (s.1.1 * s.1.2) * y.1 + s.1.2 ^ 2 * y.1 ^ 2 := by ring
      rw [h1]
      calc |(s.1.1 * s.1.2) * y.1 + s.1.2 ^ 2 * y.1 ^ 2|
          ≤ |(s.1.1 * s.1.2) * y.1| + |s.1.2 ^ 2 * y.1 ^ 2| := abs_add_le _ _
        _ = |s.1.1 * s.1.2| * |y.1| + s.1.2 ^ 2 * y.1 ^ 2 := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg s.1.2) (sq_nonneg y.1))]
    have hWP_in : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        Summable (fun y : ℝ × ℕ × ℕ =>
          (μ_nz y).toReal * |(s.1.1 + s.1.2 * y.1) * (s.1.2 * y.1)|) := fun s =>
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun y => by nlinarith [hWP_bound s y, pmf_toReal_nonneg μ_nz y])
        ((hfin.summable_abs.mul_left |s.1.1 * s.1.2|).add
          (hfin.summable_sq.mul_left (s.1.2 ^ 2)))
    have hWP_step := pmfExp_bind_of_abs ν step (h := fun s => s.1.1 * s.1.2)
      (fun s => (pmfExp_map_of_abs μ_nz (stepFn s) (f := fun z => z.1.1 * z.1.2) (hWP_in s)).1)
      (Summable.of_nonneg_of_le
        (fun _ => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ => by positivity))
        (fun s => by
          rw [(pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => |z.1.1 * z.1.2|)
            (fun _ => abs_nonneg _) (hWP_in s)).2]
          have h1 : pmfExp μ_nz (fun y => |(s.1.1 + s.1.2 * y.1) * (s.1.2 * y.1)|) ≤
              |s.1.1 * s.1.2| * pmfExp μ_nz (fun y => |y.1|) + s.1.2 ^ 2 * b := by
            calc pmfExp μ_nz (fun y => |(s.1.1 + s.1.2 * y.1) * (s.1.2 * y.1)|)
                = ∑' y, (μ_nz y).toReal * |(s.1.1 + s.1.2 * y.1) * (s.1.2 * y.1)| := rfl
              _ ≤ ∑' y, (|s.1.1 * s.1.2| * ((μ_nz y).toReal * |y.1|) +
                    s.1.2 ^ 2 * ((μ_nz y).toReal * y.1 ^ 2)) :=
                  (hWP_in s).tsum_le_tsum
                    (fun y => by nlinarith [hWP_bound s y, pmf_toReal_nonneg μ_nz y])
                    ((hfin.summable_abs.mul_left _).add (hfin.summable_sq.mul_left _))
              _ = |s.1.1 * s.1.2| * pmfExp μ_nz (fun y => |y.1|) + s.1.2 ^ 2 * b := by
                  rw [(hfin.summable_abs.mul_left _).tsum_add (hfin.summable_sq.mul_left _),
                    tsum_mul_left, tsum_mul_left]; rfl
          have h1' : pmfExp μ_nz
              ((fun z : (ℝ × ℝ) × ℕ × ℕ => |z.1.1 * z.1.2|) ∘ stepFn s) ≤
              |s.1.1 * s.1.2| * pmfExp μ_nz (fun y => |y.1|) + s.1.2 ^ 2 * b := h1
          have hmul := mul_le_mul_of_nonneg_left h1' (pmf_toReal_nonneg ν s)
          change (ν s).toReal *
            pmfExp μ_nz ((fun z : (ℝ × ℝ) × ℕ × ℕ => |z.1.1 * z.1.2|) ∘ stepFn s) ≤
            (ν s).toReal * |s.1.1 * s.1.2| * pmfExp μ_nz (fun y => |y.1|) +
              (ν s).toReal * s.1.2 ^ 2 * b
          linarith)
        ((hWP_abs.mul_right (pmfExp μ_nz (fun y => |y.1|))).add (hP2.mul_right b)))
    -- 6. Queries and steps:
    have hQ_in : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        Summable (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * ((s.2.1 + y.2.1 : ℕ) : ℝ)) :=
      fun s => by
        have : (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * ((s.2.1 + y.2.1 : ℕ) : ℝ)) =
            fun y => (s.2.1 : ℝ) * (μ_nz y).toReal + (μ_nz y).toReal * (y.2.1 : ℝ) := by
          ext y; push_cast; ring
        rw [this]; exact ((pmf_toReal_summable μ_nz).mul_left _).add hfin.summable_queries
    have hQ_val : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        pmfExp (step s) (fun z => (z.2.1 : ℝ)) = (s.2.1 : ℝ) + pmfExpQueries μ_nz :=
      fun s => by
        rw [(pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => (z.2.1 : ℝ))
          (fun _ => Nat.cast_nonneg _) (hQ_in s)).2]
        unfold pmfExpQueries pmfExp
        dsimp only [Function.comp_apply, stepFn]
        have : (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * ((s.2.1 + y.2.1 : ℕ) : ℝ)) =
            fun y => (s.2.1 : ℝ) * (μ_nz y).toReal + (μ_nz y).toReal * (y.2.1 : ℝ) := by
          ext y; push_cast; ring
        rw [this, ((pmf_toReal_summable μ_nz).mul_left _).tsum_add hfin.summable_queries,
          tsum_mul_left, pmf_toReal_tsum μ_nz, mul_one]
    have hQ_step := pmfExp_bind_nonneg ν step (h := fun s => (s.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _)
      (fun s => (pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => (z.2.1 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hQ_in s)).1)
      (by
        simp_rw [hQ_val]
        have : (fun s => (ν s).toReal * ((s.2.1 : ℝ) + pmfExpQueries μ_nz)) =
            fun s => (ν s).toReal * (s.2.1 : ℝ) + pmfExpQueries μ_nz * (ν s).toReal := by
          ext s; ring
        rw [this]; exact hQ.add ((pmf_toReal_summable ν).mul_left _))
    have hT_in : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        Summable (fun y : ℝ × ℕ × ℕ =>
          (μ_nz y).toReal * ((s.2.2 + y.2.2 + 1 : ℕ) : ℝ)) :=
      fun s => by
        have : (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * ((s.2.2 + y.2.2 + 1 : ℕ) : ℝ)) =
            fun y => ((s.2.2 : ℝ) + 1) * (μ_nz y).toReal + (μ_nz y).toReal * (y.2.2 : ℝ) := by
          ext y; push_cast; ring
        rw [this]; exact ((pmf_toReal_summable μ_nz).mul_left _).add hfin.summable_steps
    have hT_val : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
        pmfExp (step s) (fun z => (z.2.2 : ℝ)) = (s.2.2 : ℝ) + (pmfExpSteps μ_nz + 1) :=
      fun s => by
        rw [(pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => (z.2.2 : ℝ))
          (fun _ => Nat.cast_nonneg _) (hT_in s)).2]
        unfold pmfExpSteps pmfExp
        dsimp only [Function.comp_apply, stepFn]
        have : (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * ((s.2.2 + y.2.2 + 1 : ℕ) : ℝ)) =
            fun y => ((s.2.2 : ℝ) + 1) * (μ_nz y).toReal + (μ_nz y).toReal * (y.2.2 : ℝ) := by
          ext y; push_cast; ring
        rw [this, ((pmf_toReal_summable μ_nz).mul_left _).tsum_add hfin.summable_steps,
          tsum_mul_left, pmf_toReal_tsum μ_nz, mul_one]; ring
    have hT_step := pmfExp_bind_nonneg ν step (h := fun s => (s.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _)
      (fun s => (pmfExp_map_nonneg μ_nz (stepFn s) (f := fun z => (z.2.2 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hT_in s)).1)
      (by
        simp_rw [hT_val]
        have : (fun s => (ν s).toReal * ((s.2.2 : ℝ) + (pmfExpSteps μ_nz + 1))) =
            fun s => (ν s).toReal * (s.2.2 : ℝ) + (pmfExpSteps μ_nz + 1) * (ν s).toReal := by
          ext s; ring
        rw [this]; exact hT.add ((pmf_toReal_summable ν).mul_left _))
    -- Assemble all 11 conclusions!
    refine ⟨hW2_step.1, hP2_step.1, hQ_step.1, hT_step.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `E[W_{k+1}] = E[W_k] + a * E[P_k] = ∑_{h=0}^{k+1} a^h`.
      change pmfExp (ν.bind step) (fun s => s.1.1) = _
      rw [hW_step.2]
      have hin : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
          pmfExp (step s) (fun z => z.1.1) = s.1.1 + s.1.2 * a := fun s => by
        rw [(pmfExp_map_of_abs μ_nz (stepFn s) (f := fun z => z.1.1) (hW_in s)).2]
        unfold a pmfMean pmfExp
        dsimp only [Function.comp_apply, stepFn]
        have : (fun y : ℝ × ℕ × ℕ => (μ_nz y).toReal * (s.1.1 + s.1.2 * y.1)) =
            fun y => s.1.1 * (μ_nz y).toReal + s.1.2 * ((μ_nz y).toReal * y.1) := by ext y; ring
        rw [this, ((pmf_toReal_summable μ_nz).mul_left _).tsum_add (hfin.summable_val.mul_left _),
          tsum_mul_left, tsum_mul_left, pmf_toReal_tsum μ_nz, mul_one]
      simp_rw [hin]
      have hW_summ : Summable fun s => (ν s).toReal * s.1.1 := by
        refine Summable.of_norm ?_
        have : ∀ s, ‖(ν s).toReal * s.1.1‖ = (ν s).toReal * |s.1.1| := fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        simp_rw [this]; exact hW_abs
      have hP_summ : Summable fun s => (ν s).toReal * s.1.2 := by
        refine Summable.of_norm ?_
        have : ∀ s, ‖(ν s).toReal * s.1.2‖ = (ν s).toReal * |s.1.2| := fun s => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        simp_rw [this]; exact hP_abs
      change (∑' s, (ν s).toReal * (s.1.1 + s.1.2 * a)) = _
      have heq : (fun s => (ν s).toReal * (s.1.1 + s.1.2 * a)) =
          fun s => (ν s).toReal * s.1.1 + a * ((ν s).toReal * s.1.2) := by ext s; ring
      rw [heq, hW_summ.tsum_add (hP_summ.mul_left a), tsum_mul_left]
      change pmfExp ν (fun s => s.1.1) + a * pmfExp ν (fun s => s.1.2) = _
      rw [hEW, hEP]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [pow_succ']
    · -- `E[P_{k+1}] = a * E[P_k] = a^{k+1}`.
      change pmfExp (ν.bind step) (fun s => s.1.2) = _
      rw [hP_step.2]
      have hin : ∀ s : (ℝ × ℝ) × ℕ × ℕ, pmfExp (step s) (fun z => z.1.2) = s.1.2 * a :=
        fun s => by
          rw [(pmfExp_map_of_abs μ_nz (stepFn s) (f := fun z => z.1.2) (hP_in s)).2]
          unfold a pmfMean pmfExp
          dsimp only [Function.comp_apply, stepFn]
          rw [← tsum_mul_left]; exact tsum_congr fun y => by ring
      simp_rw [hin]
      change (∑' s, (ν s).toReal * (s.1.2 * a)) = _
      have : (fun s => (ν s).toReal * (s.1.2 * a)) = fun s => a * ((ν s).toReal * s.1.2) := by
        ext s; ring
      rw [this, tsum_mul_left]
      change a * pmfExp ν (fun s => s.1.2) = _
      rw [hEP, pow_succ']
    · -- `E[P_{k+1}^2] = b * E[P_k^2] = b^{k+1}`.
      change pmfExp (ν.bind step) (fun s => s.1.2 ^ 2) = _
      rw [hP2_step.2]
      simp_rw [hP2_val]
      change (∑' s, (ν s).toReal * (s.1.2 ^ 2 * b)) = _
      have : (fun s => (ν s).toReal * (s.1.2 ^ 2 * b)) =
          fun s => b * ((ν s).toReal * s.1.2 ^ 2) := by ext s; ring
      rw [this, tsum_mul_left]
      change b * pmfExp ν (fun s => s.1.2 ^ 2) = _
      rw [hEP2, pow_succ']
    · -- `E[W_{k+1} P_{k+1}] = a * E[W_k P_k] + b * E[P_k^2] = ∑_{h=0}^{k+1} b^h a^{k+1-h}`.
      change pmfExp (ν.bind step) (fun s => s.1.1 * s.1.2) = _
      rw [hWP_step.2]
      have hin : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
          pmfExp (step s) (fun z => z.1.1 * z.1.2) = s.1.1 * s.1.2 * a + s.1.2 ^ 2 * b :=
        fun s => by
          rw [(pmfExp_map_of_abs μ_nz (stepFn s) (f := fun z => z.1.1 * z.1.2) (hWP_in s)).2]
          unfold a b pmfMean pmfSecondMoment pmfExp
          dsimp only [Function.comp_apply, stepFn]
          have : (fun y : ℝ × ℕ × ℕ =>
                (μ_nz y).toReal * ((s.1.1 + s.1.2 * y.1) * (s.1.2 * y.1))) =
              fun y => (s.1.1 * s.1.2) * ((μ_nz y).toReal * y.1) +
                s.1.2 ^ 2 * ((μ_nz y).toReal * y.1 ^ 2) := by ext y; ring
          rw [this, (hfin.summable_val.mul_left _).tsum_add (hfin.summable_sq.mul_left _),
            tsum_mul_left, tsum_mul_left]
      simp_rw [hin]
      change (∑' s, (ν s).toReal * (s.1.1 * s.1.2 * a + s.1.2 ^ 2 * b)) = _
      have : (fun s => (ν s).toReal * (s.1.1 * s.1.2 * a + s.1.2 ^ 2 * b)) =
          fun s => a * ((ν s).toReal * (s.1.1 * s.1.2)) + b * ((ν s).toReal * s.1.2 ^ 2) := by
        ext s; ring
      rw [this, (hWP_val_summ.mul_left a).tsum_add (hP2.mul_left b), tsum_mul_left, tsum_mul_left]
      change a * pmfExp ν (fun s => s.1.1 * s.1.2) + b * pmfExp ν (fun s => s.1.2 ^ 2) = _
      rw [hEWP, hEP2, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun h hh => ?_
      have hle : h ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hsub : k + 1 - h = (k - h) + 1 := by omega
      rw [hsub, pow_succ']; ring
    · -- `E[W_{k+1}^2] = E[W_k^2] + 2 a E[W_k P_k] + b E[P_k^2]`.
      change pmfExp (ν.bind step) (fun s => s.1.1 ^ 2) = _
      rw [hW2_step.2]
      simp_rw [hW2_val]
      change (∑' s, (ν s).toReal * (s.1.1 ^ 2 + 2 * s.1.1 * s.1.2 * a + s.1.2 ^ 2 * b)) = _
      have : (fun s => (ν s).toReal * (s.1.1 ^ 2 + 2 * s.1.1 * s.1.2 * a + s.1.2 ^ 2 * b)) =
          fun s => (ν s).toReal * s.1.1 ^ 2 + (2 * a) * ((ν s).toReal * (s.1.1 * s.1.2)) +
            b * ((ν s).toReal * s.1.2 ^ 2) := by ext s; ring
      rw [this, (hW2.add (hWP_val_summ.mul_left _)).tsum_add (hP2.mul_left _),
        hW2.tsum_add (hWP_val_summ.mul_left _), tsum_mul_left, tsum_mul_left]
      change pmfExp ν (fun s => s.1.1 ^ 2) + 2 * a * pmfExp ν (fun s => s.1.1 * s.1.2) +
        b * pmfExp ν (fun s => s.1.2 ^ 2) = _
      rw [hEW2, hEWP, hEP2, Finset.mul_sum, ← Finset.sum_add_distrib]
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, mul_one,
        pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun h hh => ?_
      have hle : h ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      have hsub : k + 1 - h = (k - h) + 1 := by omega
      rw [hsub, Finset.sum_range_succ]; ring
    · -- `E[q_{k+1}] = (k + 1) * E[q_nz]`.
      change pmfExp (ν.bind step) (fun s => (s.2.1 : ℝ)) = _
      rw [hQ_step.2]; simp_rw [hQ_val]
      change (∑' s, (ν s).toReal * ((s.2.1 : ℝ) + pmfExpQueries μ_nz)) = _
      have : (fun s => (ν s).toReal * ((s.2.1 : ℝ) + pmfExpQueries μ_nz)) =
          fun s => (ν s).toReal * (s.2.1 : ℝ) + pmfExpQueries μ_nz * (ν s).toReal := by
        ext s; ring
      rw [this, hQ.tsum_add ((pmf_toReal_summable ν).mul_left _),
        tsum_mul_left, pmf_toReal_tsum ν]
      change pmfExp ν (fun s => (s.2.1 : ℝ)) + pmfExpQueries μ_nz * 1 = _
      rw [hEQ]; push_cast; ring
    · -- `E[t_{k+1}] = (k + 1) * (E[t_nz] + 1)`.
      change pmfExp (ν.bind step) (fun s => (s.2.2 : ℝ)) = _
      rw [hT_step.2]; simp_rw [hT_val]
      change (∑' s, (ν s).toReal * ((s.2.2 : ℝ) + (pmfExpSteps μ_nz + 1))) = _
      have : (fun s => (ν s).toReal * ((s.2.2 : ℝ) + (pmfExpSteps μ_nz + 1))) =
          fun s => (ν s).toReal * (s.2.2 : ℝ) + (pmfExpSteps μ_nz + 1) * (ν s).toReal := by
        ext s; ring
      rw [this, hT.tsum_add ((pmf_toReal_summable ν).mul_left _),
        tsum_mul_left, pmf_toReal_tsum ν]
      change pmfExp ν (fun s => (s.2.2 : ℝ)) + (pmfExpSteps μ_nz + 1) * 1 = _
      rw [hET]; push_cast; ring

private lemma recipSeries_inner_spec (μ_nz μ_z : CostedPMF ℝ) (hfin_nz : HasFiniteMoments μ_nz)
    (hq_z_summ : Summable (fun x : ℝ × ℕ × ℕ => (μ_z x).toReal * (x.2.1 : ℝ)))
    (ht_z_summ : Summable (fun x : ℝ × ℕ × ℕ => (μ_z x).toReal * (x.2.2 : ℝ)))
    {r M τ : ℝ} (ha_eq : pmfMean μ_nz = r / τ) (hb_eq : pmfSecondMoment μ_nz = M / τ)
    (j : ℕ) :
    let inner : CostedPMF ℝ :=
      (recipIterPMF μ_nz j).bind fun s =>
        μ_z.map fun y => (s.1.1, s.2.1 + y.2.1, s.2.2 + y.2.2 + 1)
    HasFiniteMoments inner ∧
    pmfMean inner = ∑ h ∈ Finset.range (j + 1), (r / τ) ^ h ∧
    pmfSecondMoment inner =
      ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)) ∧
    pmfExpQueries inner = (j : ℝ) * pmfExpQueries μ_nz + pmfExpQueries μ_z ∧
    pmfExpSteps inner = (j : ℝ) * (pmfExpSteps μ_nz + 1) + (pmfExpSteps μ_z + 1) := by
  intro inner
  obtain ⟨hW2, _, hQ, hT, hEW, _, _, _, hEW2, hEQ, hET⟩ := recipIterPMF_moments μ_nz hfin_nz j
  rw [ha_eq] at hEW hEW2; rw [hb_eq] at hEW2
  let zFn (s : (ℝ × ℝ) × ℕ × ℕ) (y : ℝ × ℕ × ℕ) : ℝ × ℕ × ℕ :=
    (s.1.1, s.2.1 + y.2.1, s.2.2 + y.2.2 + 1)
  let zKernel : (ℝ × ℝ) × ℕ × ℕ → CostedPMF ℝ := fun s => μ_z.map (zFn s)
  have hinner_eq : inner = (recipIterPMF μ_nz j).bind zKernel := rfl
  have hsq_val : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
      pmfExp (zKernel s) (fun z => z.1 ^ 2) = s.1.1 ^ 2 := fun s => by
    rw [(pmfExp_map_nonneg μ_z (zFn s) (f := fun z => z.1 ^ 2) (fun _ => sq_nonneg _)
      (by simpa [mul_comm] using (pmf_toReal_summable μ_z).mul_left (s.1.1 ^ 2))).2]
    unfold pmfExp; dsimp only [Function.comp_apply, zFn]
    rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
  have hsq := pmfExp_bind_nonneg (recipIterPMF μ_nz j) zKernel
    (h := fun z => z.1 ^ 2) (fun _ => sq_nonneg _)
    (fun s => (pmfExp_map_nonneg μ_z (zFn s) (f := fun z => z.1 ^ 2) (fun _ => sq_nonneg _)
      (by simpa [mul_comm] using (pmf_toReal_summable μ_z).mul_left (s.1.1 ^ 2))).1)
    (by simp_rw [hsq_val]; exact hW2)
  have hq_in : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
      Summable (fun y : ℝ × ℕ × ℕ => (μ_z y).toReal * ((s.2.1 + y.2.1 : ℕ) : ℝ)) :=
    fun s => by
      have : (fun y : ℝ × ℕ × ℕ => (μ_z y).toReal * ((s.2.1 + y.2.1 : ℕ) : ℝ)) =
          fun y => (s.2.1 : ℝ) * (μ_z y).toReal + (μ_z y).toReal * (y.2.1 : ℝ) := by
        ext y; push_cast; ring
      rw [this]; exact ((pmf_toReal_summable μ_z).mul_left _).add hq_z_summ
  have hq_val : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
      pmfExp (zKernel s) (fun z => (z.2.1 : ℝ)) = (s.2.1 : ℝ) + pmfExpQueries μ_z :=
    fun s => by
      rw [(pmfExp_map_nonneg μ_z (zFn s) (f := fun z => (z.2.1 : ℝ))
        (fun _ => Nat.cast_nonneg _) (hq_in s)).2]
      unfold pmfExpQueries pmfExp; dsimp only [Function.comp_apply, zFn]
      have : (fun y : ℝ × ℕ × ℕ => (μ_z y).toReal * ((s.2.1 + y.2.1 : ℕ) : ℝ)) =
          fun y => (s.2.1 : ℝ) * (μ_z y).toReal + (μ_z y).toReal * (y.2.1 : ℝ) := by
        ext y; push_cast; ring
      rw [this, ((pmf_toReal_summable μ_z).mul_left _).tsum_add hq_z_summ,
        tsum_mul_left, pmf_toReal_tsum μ_z, mul_one]
  have hq := pmfExp_bind_nonneg (recipIterPMF μ_nz j) zKernel
    (h := fun z => (z.2.1 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => (pmfExp_map_nonneg μ_z (zFn s) (f := fun z => (z.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) (hq_in s)).1)
    (by
      simp_rw [hq_val]
      have : (fun s => (recipIterPMF μ_nz j s).toReal * ((s.2.1 : ℝ) + pmfExpQueries μ_z)) =
          fun s => (recipIterPMF μ_nz j s).toReal * (s.2.1 : ℝ) +
            pmfExpQueries μ_z * (recipIterPMF μ_nz j s).toReal := by ext s; ring
      rw [this]; exact hQ.add ((pmf_toReal_summable _).mul_left _))
  have ht_in : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
      Summable (fun y : ℝ × ℕ × ℕ => (μ_z y).toReal * ((s.2.2 + y.2.2 + 1 : ℕ) : ℝ)) :=
    fun s => by
      have : (fun y : ℝ × ℕ × ℕ => (μ_z y).toReal * ((s.2.2 + y.2.2 + 1 : ℕ) : ℝ)) =
          fun y => ((s.2.2 : ℝ) + 1) * (μ_z y).toReal + (μ_z y).toReal * (y.2.2 : ℝ) := by
        ext y; push_cast; ring
      rw [this]; exact ((pmf_toReal_summable μ_z).mul_left _).add ht_z_summ
  have ht_val : ∀ s : (ℝ × ℝ) × ℕ × ℕ,
      pmfExp (zKernel s) (fun z => (z.2.2 : ℝ)) = (s.2.2 : ℝ) + (pmfExpSteps μ_z + 1) :=
    fun s => by
      rw [(pmfExp_map_nonneg μ_z (zFn s) (f := fun z => (z.2.2 : ℝ))
        (fun _ => Nat.cast_nonneg _) (ht_in s)).2]
      unfold pmfExpSteps pmfExp; dsimp only [Function.comp_apply, zFn]
      have : (fun y : ℝ × ℕ × ℕ => (μ_z y).toReal * ((s.2.2 + y.2.2 + 1 : ℕ) : ℝ)) =
          fun y => ((s.2.2 : ℝ) + 1) * (μ_z y).toReal + (μ_z y).toReal * (y.2.2 : ℝ) := by
        ext y; push_cast; ring
      rw [this, ((pmf_toReal_summable μ_z).mul_left _).tsum_add ht_z_summ,
        tsum_mul_left, pmf_toReal_tsum μ_z, mul_one]; ring
  have ht := pmfExp_bind_nonneg (recipIterPMF μ_nz j) zKernel
    (h := fun z => (z.2.2 : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun s => (pmfExp_map_nonneg μ_z (zFn s) (f := fun z => (z.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) (ht_in s)).1)
    (by
      simp_rw [ht_val]
      have : (fun s => (recipIterPMF μ_nz j s).toReal * ((s.2.2 : ℝ) + (pmfExpSteps μ_z + 1))) =
          fun s => (recipIterPMF μ_nz j s).toReal * (s.2.2 : ℝ) +
            (pmfExpSteps μ_z + 1) * (recipIterPMF μ_nz j s).toReal := by ext s; ring
      rw [this]; exact hT.add ((pmf_toReal_summable _).mul_left _))
  have hW_abs : Summable fun s => (recipIterPMF μ_nz j s).toReal * |s.1.1| :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun s => by
        have : |s.1.1| ≤ 1 + s.1.1 ^ 2 := by
          rcases le_total 0 s.1.1 with h | h
          · rw [abs_of_nonneg h]; nlinarith
          · rw [abs_of_nonpos h]; nlinarith
        nlinarith [pmf_toReal_nonneg (recipIterPMF μ_nz j) s])
      ((pmf_toReal_summable _).add hW2)
  have hval := pmfExp_bind_of_abs (recipIterPMF μ_nz j) zKernel (h := fun z => z.1)
    (fun s => (pmfExp_map_of_abs μ_z (zFn s) (f := fun z => z.1)
      (by simpa [mul_comm] using (pmf_toReal_summable μ_z).mul_left |s.1.1|)).1)
    (by
      have hv : ∀ s : (ℝ × ℝ) × ℕ × ℕ, pmfExp (zKernel s) (fun z => |z.1|) = |s.1.1| :=
        fun s => by
          rw [(pmfExp_map_nonneg μ_z (zFn s) (f := fun z => |z.1|) (fun _ => abs_nonneg _)
            (by simpa [mul_comm] using (pmf_toReal_summable μ_z).mul_left |s.1.1|)).2]
          unfold pmfExp; dsimp only [Function.comp_apply, zFn]
          rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
      simp_rw [hv]; exact hW_abs)
  rw [hinner_eq]
  refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, ?_, ?_⟩
  · change pmfExp ((recipIterPMF μ_nz j).bind zKernel) (fun z => z.1) = _
    rw [hval.2]
    have hv : ∀ s : (ℝ × ℝ) × ℕ × ℕ, pmfExp (zKernel s) (fun z => z.1) = s.1.1 :=
      fun s => by
        rw [(pmfExp_map_of_abs μ_z (zFn s) (f := fun z => z.1)
          (by simpa [mul_comm] using (pmf_toReal_summable μ_z).mul_left |s.1.1|)).2]
        unfold pmfExp; dsimp only [Function.comp_apply, zFn]
        rw [tsum_mul_right, pmf_toReal_tsum, one_mul]
    simp_rw [hv]; exact hEW
  · change pmfExp ((recipIterPMF μ_nz j).bind zKernel) (fun z => z.1 ^ 2) = _
    rw [hsq.2]; simp_rw [hsq_val]; exact hEW2
  · change pmfExp ((recipIterPMF μ_nz j).bind zKernel) (fun z => (z.2.1 : ℝ)) = _
    rw [hq.2]; simp_rw [hq_val]
    change (∑' s, (recipIterPMF μ_nz j s).toReal * ((s.2.1 : ℝ) + pmfExpQueries μ_z)) = _
    have : (fun s => (recipIterPMF μ_nz j s).toReal * ((s.2.1 : ℝ) + pmfExpQueries μ_z)) =
        fun s => (recipIterPMF μ_nz j s).toReal * (s.2.1 : ℝ) +
          pmfExpQueries μ_z * (recipIterPMF μ_nz j s).toReal := by ext s; ring
    rw [this, hQ.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left, pmf_toReal_tsum,
      mul_one]
    exact congrArg (· + pmfExpQueries μ_z) hEQ
  · change pmfExp ((recipIterPMF μ_nz j).bind zKernel) (fun z => (z.2.2 : ℝ)) = _
    rw [ht.2]; simp_rw [ht_val]
    change (∑' s, (recipIterPMF μ_nz j s).toReal * ((s.2.2 : ℝ) + (pmfExpSteps μ_z + 1))) = _
    have : (fun s => (recipIterPMF μ_nz j s).toReal * ((s.2.2 : ℝ) + (pmfExpSteps μ_z + 1))) =
        fun s => (recipIterPMF μ_nz j s).toReal * (s.2.2 : ℝ) +
          (pmfExpSteps μ_z + 1) * (recipIterPMF μ_nz j s).toReal := by ext s; ring
    rw [this, hT.tsum_add ((pmf_toReal_summable _).mul_left _), tsum_mul_left, pmf_toReal_tsum,
      mul_one]
    exact congrArg (· + (pmfExpSteps μ_z + 1)) hET

private lemma recipSeries_geom_swap1 {τ u : ℝ} (hτ_pos : 0 < τ) (hτ1 : τ < 1)
    (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun j : ℕ => (τ ^ j * (1 - τ)) * ∑ h ∈ Finset.range (j + 1), (u / τ) ^ h)
      ((1 - u)⁻¹) := by
  have hτ0 : 0 ≤ τ := le_of_lt hτ_pos
  have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ1
  let term (j : ℕ) : ℝ := (τ ^ j * (1 - τ)) * ∑ h ∈ Finset.range (j + 1), (u / τ) ^ h
  have heq_enn : ∑' j : ℕ, ENNReal.ofReal (term j) = ENNReal.ofReal ((1 - u)⁻¹) := by
    have hstep1 : ∀ j : ℕ, ENNReal.ofReal (term j) =
        ∑' h : ℕ,
          if h ≤ j then ENNReal.ofReal ((τ ^ j * (1 - τ)) * (u / τ) ^ h) else 0 := fun j => by
      dsimp only [term]
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun h _ => by positivity)]
      rw [tsum_eq_sum (s := Finset.range (j + 1)) fun h hh => by
        have : ¬h ≤ j := by rw [Finset.mem_range] at hh; omega
        simp [this]]
      refine Finset.sum_congr rfl fun h hh => ?_
      have : h ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
      simp [this]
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
  have hne_top : ∑' j : ℕ, ENNReal.ofReal (term j) ≠ ⊤ := by
    rw [heq_enn]; exact ENNReal.ofReal_ne_top
  have hnn : ∀ j : ℕ, 0 ≤ term j := fun j =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hsumm : Summable term := by
    refine (ENNReal.summable_toReal hne_top).congr fun j => ?_
    exact ENNReal.toReal_ofReal (hnn j)
  have htsum_eq : (∑' j : ℕ, term j) = (1 - u)⁻¹ := by
    have h1 := congrArg ENNReal.toReal heq_enn
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith))] at h1
    rw [← h1]
    refine tsum_congr fun j => (ENNReal.toReal_ofReal (hnn j)).symm
  change HasSum term (1 - u)⁻¹
  rw [← htsum_eq]; exact hsumm.hasSum

private lemma recipSeries_geom_swap2 {τ r M : ℝ} (hτ_pos : 0 < τ) (hτ1 : τ < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hM0 : 0 ≤ M) (hM1 : M < 1) :
    HasSum (fun j : ℕ => (τ ^ j * (1 - τ)) *
      ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)))
      ((1 + r) / ((1 - r) * (1 - M))) := by
  have hτ0 : 0 ≤ τ := le_of_lt hτ_pos
  have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ1
  have h1 := recipSeries_geom_swap1 hτ_pos hτ1 hM0 hM1
  let term2 (j : ℕ) : ℝ :=
    (τ ^ j * (1 - τ)) *
      ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)
  have hterm2_nn : ∀ j : ℕ, 0 ≤ term2 j := fun j =>
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => by positivity))
  have h2_enn :
      ∑' j : ℕ, ENNReal.ofReal (term2 j) = ENNReal.ofReal (r / ((1 - r) * (1 - M))) := by
    have hstep : ∀ j : ℕ, ENNReal.ofReal (term2 j) =
        ∑' p : ℕ × ℕ,
          if p.1 + p.2 + 1 ≤ j then
            ENNReal.ofReal ((τ ^ j * (1 - τ)) * (M / τ) ^ p.1 * (r / τ) ^ (p.2 + 1))
          else 0 := fun j => by
      rw [tsum_prod']
      dsimp only [term2]
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun h _ =>
        mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))]
      rw [tsum_eq_sum (s := Finset.range (j + 1)) fun h hh => by
        refine (tsum_congr fun m => ?_).trans tsum_zero
        have : ¬h + m + 1 ≤ j := by rw [Finset.mem_range] at hh; omega
        simp [this]]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      rw [tsum_eq_sum (s := Finset.range (j - h)) fun m hm => by
        have : ¬h + m + 1 ≤ j := by rw [Finset.mem_range] at hm; omega
        simp [this]]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hcond : h + m + 1 ≤ j := by rw [Finset.mem_range] at hm; omega
      simp [hcond, mul_assoc]
    simp_rw [hstep]
    rw [tsum_comm]
    have hinner_p : ∀ p : ℕ × ℕ,
        (∑' j : ℕ,
          if p.1 + p.2 + 1 ≤ j then
            ENNReal.ofReal ((τ ^ j * (1 - τ)) * (M / τ) ^ p.1 * (r / τ) ^ (p.2 + 1))
          else 0) =
        ENNReal.ofReal (M ^ p.1 * r ^ (p.2 + 1)) := fun ⟨h, m⟩ => by
      have hsum_d : HasSum (fun d : ℕ =>
          (τ ^ (h + m + 1 + d) * (1 - τ)) * (M / τ) ^ h * (r / τ) ^ (m + 1))
          (M ^ h * r ^ (m + 1)) := by
        have hg :=
          (hasSum_geometric_of_lt_one hτ0 hτ1).mul_right ((1 - τ) * (M ^ h * r ^ (m + 1)))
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
    simp_rw [hinner_p]
    rw [tsum_prod']
    have houter : ∀ h : ℕ, ∑' m : ℕ, ENNReal.ofReal (M ^ h * r ^ (m + 1)) =
        ENNReal.ofReal (M ^ h * (r * (1 - r)⁻¹)) := fun h => by
      have hs : HasSum (fun m : ℕ => M ^ h * r ^ (m + 1)) (M ^ h * (r * (1 - r)⁻¹)) := by
        have := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (M ^ h * r)
        convert this using 1
        · ext m; rw [pow_succ']; ring
        · ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable, hs.tsum_eq]
    simp_rw [houter]
    have hsM : HasSum (fun h : ℕ => M ^ h * (r * (1 - r)⁻¹)) (r / ((1 - r) * (1 - M))) := by
      have := (hasSum_geometric_of_lt_one hM0 hM1).mul_right (r * (1 - r)⁻¹)
      convert this using 1
      field_simp [show (1 - r : ℝ) ≠ 0 by linarith, show (1 - M : ℝ) ≠ 0 by linarith]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsM.summable, hsM.tsum_eq]
  have h2_ne_top : ∑' j : ℕ, ENNReal.ofReal (term2 j) ≠ ⊤ := by
    rw [h2_enn]; exact ENNReal.ofReal_ne_top
  have h2_summ : Summable term2 := by
    refine (ENNReal.summable_toReal h2_ne_top).congr fun j => ?_
    exact ENNReal.toReal_ofReal (hterm2_nn j)
  have h2_hasSum : HasSum term2 (r / ((1 - r) * (1 - M))) := by
    have h := congrArg ENNReal.toReal h2_enn
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_ofReal (div_nonneg hr0 (mul_nonneg (by linarith) (by linarith)))] at h
    have htsum : (∑' j : ℕ, term2 j) = r / ((1 - r) * (1 - M)) := by
      rw [← h]
      refine tsum_congr fun j => (ENNReal.toReal_ofReal (hterm2_nn j)).symm
    rw [← htsum]; exact h2_summ.hasSum
  have hcomb := h1.add (h2_hasSum.mul_left 2)
  convert hcomb using 1
  · ext j
    dsimp only [term2]
    have : ∑ h ∈ Finset.range (j + 1),
        (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)) =
        (∑ h ∈ Finset.range (j + 1), (M / τ) ^ h) +
        2 * ∑ h ∈ Finset.range (j + 1),
          (M / τ) ^ h * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; ring
  · field_simp [show (1 - r : ℝ) ≠ 0 by linarith, show (1 - M : ℝ) ≠ 0 by linarith]; ring

/-- **Lemma 11 (`lem:reciprocal-correctness`, Zero-terminated reciprocal series)**:
for any `μ : CostedPMF ℝ` with finite moments satisfying `r = E[Y] ∈ [0, 1)`, `M = E[Y^2] < 1`,
and `τ = Pr[Y ≠ 0] < 1`, `recipSeriesPMF μ` has finite moments and satisfies:
- `E[W] = (1 - r)⁻¹`,
- `E[W^2] = (1 + r) / ((1 - r) * (1 - M))`,
- `E[queries] = E_μ[queries] / (1 - τ)`,
- `E[steps] = (E_μ[steps] + 1) / (1 - τ)`. -/
theorem recipSeriesPMF_correctness (μ : CostedPMF ℝ) (hfin : HasFiniteMoments μ)
    (hr0 : 0 ≤ pmfMean μ) (hr1 : pmfMean μ < 1) (hM1 : pmfSecondMoment μ < 1)
    (hτ1 : pmfNonzeroProb μ < 1) :
    HasFiniteMoments (recipSeriesPMF μ) ∧
    pmfMean (recipSeriesPMF μ) = (1 - pmfMean μ)⁻¹ ∧
    pmfSecondMoment (recipSeriesPMF μ) =
      (1 + pmfMean μ) / ((1 - pmfMean μ) * (1 - pmfSecondMoment μ)) ∧
    pmfExpQueries (recipSeriesPMF μ) = pmfExpQueries μ / (1 - pmfNonzeroProb μ) ∧
    pmfExpSteps (recipSeriesPMF μ) = (pmfExpSteps μ + 1) / (1 - pmfNonzeroProb μ) := by
  set r := pmfMean μ
  set M := pmfSecondMoment μ
  set τ := pmfNonzeroProb μ
  have hτ0 : 0 ≤ τ := pmfProb_nonneg μ _
  have hM0 : 0 ≤ M := tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg x.1)
  have hs_prob : ∀ P : (ℝ × ℕ × ℕ) → Prop,
      open scoped Classical in
      Summable (fun z : ℝ × ℕ × ℕ => (μ z).toReal * (if P z then (1 : ℝ) else 0)) := by
    intro P
    refine Summable.of_nonneg_of_le
      (fun z => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (fun z => ?_) (pmf_toReal_summable μ)
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact ENNReal.toReal_nonneg
  by_cases hτz : τ = 0
  · -- Degenerate case `τ = 0`: `Y = 0` a.s., so `r = 0`, `M = 0`, `W = 1` deterministically.
    have hzero_ae : ∀ x : ℝ × ℕ × ℕ, x.1 ≠ 0 → (μ x).toReal = 0 := by
      intro x hx
      have hle : (μ x).toReal ≤ τ := by
        have h1 := Summable.le_tsum (hs_prob (fun z => z.1 ≠ 0)) x (fun z _ =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        change _ ≤ τ at h1
        simpa [hx] using h1
      linarith [pmf_toReal_nonneg μ x]
    have hr_zero : r = 0 := by
      refine (tsum_congr fun x => ?_).trans tsum_zero
      by_cases hx : x.1 = 0
      · simp [hx]
      · rw [hzero_ae x hx, zero_mul]
    have hM_zero : M = 0 := by
      refine (tsum_congr fun x => ?_).trans tsum_zero
      by_cases hx : x.1 = 0
      · simp [hx]
      · rw [hzero_ae x hx, zero_mul]
    let map1 (s : ℝ × ℕ × ℕ) : ℝ × ℕ × ℕ := (1, s.2.1, s.2.2 + 1)
    have hdef : recipSeriesPMF μ = μ.map map1 := by
      have hτ1' : pmfNonzeroProb μ < 1 := hτ1
      have hτz' : pmfNonzeroProb μ = 0 := hτz
      unfold recipSeriesPMF
      simp only [hτ1', ↓reduceDIte]
      simp only [hτz', ↓reduceDIte, map1]
    rw [hdef]
    have hsq := pmfExp_map_nonneg μ map1 (f := fun z => z.1 ^ 2)
      (fun _ => sq_nonneg _) (by simpa [map1] using pmf_toReal_summable μ)
    have hq := pmfExp_map_nonneg μ map1 (f := fun z => (z.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _) hfin.summable_queries
    have ht_summ :
        Summable (fun x : ℝ × ℕ × ℕ => (μ x).toReal * ((x.2.2 + 1 : ℕ) : ℝ)) := by
      have : (fun x : ℝ × ℕ × ℕ => (μ x).toReal * ((x.2.2 + 1 : ℕ) : ℝ)) =
          fun x => (μ x).toReal * (x.2.2 : ℝ) + (μ x).toReal := by ext x; push_cast; ring
      rw [this]; exact hfin.summable_steps.add (pmf_toReal_summable μ)
    have ht := pmfExp_map_nonneg μ map1 (f := fun z => (z.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _) ht_summ
    have hm1 := pmfExp_map_of_abs μ map1 (f := fun z => z.1)
      (by simpa [map1] using pmf_toReal_summable μ)
    refine ⟨⟨hsq.1, hq.1, ht.1⟩, ?_, ?_, ?_, ?_⟩
    · change pmfExp (μ.map map1) (fun z => z.1) = (1 - r)⁻¹
      rw [hm1.2]; unfold pmfExp
      simp only [Function.comp_apply, map1, mul_one, pmf_toReal_tsum, hr_zero, sub_zero, inv_one]
    · change pmfExp (μ.map map1) (fun z => z.1 ^ 2) = (1 + r) / ((1 - r) * (1 - M))
      rw [hsq.2]; unfold pmfExp
      simp only [Function.comp_apply, map1, one_pow, mul_one, pmf_toReal_tsum, hr_zero, hM_zero]
      norm_num
    · change pmfExp (μ.map map1) (fun z => (z.2.1 : ℝ)) = pmfExpQueries μ / (1 - τ)
      rw [hq.2, hτz, sub_zero, div_one]; rfl
    · change pmfExp (μ.map map1) (fun z => (z.2.2 : ℝ)) = (pmfExpSteps μ + 1) / (1 - τ)
      rw [ht.2, hτz, sub_zero, div_one]
      change (∑' x : ℝ × ℕ × ℕ, (μ x).toReal * ((x.2.2 + 1 : ℕ) : ℝ)) =
        pmfExpSteps μ + 1
      have heq : (fun x : ℝ × ℕ × ℕ => (μ x).toReal * ((x.2.2 + 1 : ℕ) : ℝ)) =
          fun x => (μ x).toReal * (x.2.2 : ℝ) + (μ x).toReal := by ext x; push_cast; ring
      rw [heq, hfin.summable_steps.tsum_add (pmf_toReal_summable μ), pmf_toReal_tsum μ]; rfl
  · -- Non-degenerate case `0 < τ < 1`.
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
    have h1τ_pos : 0 < 1 - τ := sub_pos.mpr hτ1
    let μ_nz : CostedPMF ℝ := μ.filter {x | x.1 ≠ 0} (by
      rcases pmf_exists_support_ne_zero hτz with ⟨x, hx, hne⟩; exact ⟨x, hne, hx⟩)
    let μ_z : CostedPMF ℝ := μ.filter {x | x.1 = 0} (by
      rcases pmf_exists_support_eq_zero hτ1 with ⟨x, hx, heq⟩; exact ⟨x, heq, hx⟩)
    let inner : ℕ → CostedPMF ℝ := fun j =>
      (recipIterPMF μ_nz j).bind fun s =>
        μ_z.map fun y => (s.1.1, s.2.1 + y.2.1, s.2.2 + y.2.2 + 1)
    have hdef : recipSeriesPMF μ = (geomPMF τ hτ0 hτ1).bind inner := by
      have hτ1' : pmfNonzeroProb μ < 1 := hτ1
      have hτz' : pmfNonzeroProb μ ≠ 0 := hτz
      unfold recipSeriesPMF
      simp only [hτ1', hτz', ↓reduceDIte]
      rfl
    -- Pointwise toReal formulas for `μ_nz` and `μ_z`.
    have hmass_nz :
        (∑' x : ℝ × ℕ × ℕ, ({x : ℝ × ℕ × ℕ | x.1 ≠ 0}).indicator μ x) =
          ENNReal.ofReal τ := by
      unfold τ pmfNonzeroProb pmfProb pmfExp
      dsimp only
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        (hs_prob (fun z => z.1 ≠ 0))]
      refine tsum_congr fun x => ?_
      by_cases hx : x.1 ≠ 0
      · simp [Set.indicator_of_mem, hx, ENNReal.ofReal_toReal (μ.apply_ne_top x)]
      · simp [Set.indicator_of_notMem, hx]
    have hmass_z :
        (∑' x : ℝ × ℕ × ℕ, ({x : ℝ × ℕ × ℕ | x.1 = 0}).indicator μ x) =
          ENNReal.ofReal (1 - τ) := by
      have hcompl : pmfProb μ (fun x => x.1 = 0) = 1 - τ := by
        have h := pmfProb_compl μ (fun x => x.1 ≠ 0)
        have heq : (fun x : ℝ × ℕ × ℕ => ¬x.1 ≠ 0) = fun x => x.1 = 0 := by
          ext x; exact not_not
        rwa [heq] at h
      rw [← hcompl]
      unfold pmfProb pmfExp
      dsimp only
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun x => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        (hs_prob (fun z => z.1 = 0))]
      refine tsum_congr fun x => ?_
      by_cases hx : x.1 = 0
      · simp [Set.indicator_of_mem, hx, ENNReal.ofReal_toReal (μ.apply_ne_top x)]
      · simp [Set.indicator_of_notMem, hx]
    have hμ_nz_toReal : ∀ x : ℝ × ℕ × ℕ,
        (μ_nz x).toReal = if x.1 ≠ 0 then (μ x).toReal / τ else 0 := fun x => by
      simp only [μ_nz, PMF.filter_apply, hmass_nz]
      by_cases hx : x.1 ≠ 0
      · have hmem : x ∈ {y : ℝ × ℕ × ℕ | y.1 ≠ 0} := hx
        rw [Set.indicator_of_mem hmem, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal (le_of_lt hτ_pos), div_eq_mul_inv]
        simp [hx]
      · have hnmem : x ∉ {y : ℝ × ℕ × ℕ | y.1 ≠ 0} := hx
        rw [Set.indicator_of_notMem hnmem, zero_mul, ENNReal.toReal_zero]
        simp [hx]
    have hμ_z_toReal : ∀ x : ℝ × ℕ × ℕ,
        (μ_z x).toReal = if x.1 = 0 then (μ x).toReal / (1 - τ) else 0 := fun x => by
      simp only [μ_z, PMF.filter_apply, hmass_z]
      by_cases hx : x.1 = 0
      · have hmem : x ∈ {y : ℝ × ℕ × ℕ | y.1 = 0} := hx
        rw [Set.indicator_of_mem hmem, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal (le_of_lt h1τ_pos), div_eq_mul_inv]
        simp [hx]
      · have hnmem : x ∉ {y : ℝ × ℕ × ℕ | y.1 = 0} := hx
        rw [Set.indicator_of_notMem hnmem, zero_mul, ENNReal.toReal_zero]
        simp [hx]
    -- Moments and costs of `μ_nz` and `μ_z`:
    have hfin_nz : HasFiniteMoments μ_nz := by
      refine ⟨?_, ?_, ?_⟩
      · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
          (hfin.summable_sq.div_const τ)
        rw [hμ_nz_toReal]; split_ifs
        · rw [div_mul_eq_mul_div]
        · rw [zero_mul]; exact div_nonneg (by positivity) (le_of_lt hτ_pos)
      · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
          (hfin.summable_queries.div_const τ)
        rw [hμ_nz_toReal]; split_ifs
        · rw [div_mul_eq_mul_div]
        · rw [zero_mul]; exact div_nonneg (by positivity) (le_of_lt hτ_pos)
      · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
          (hfin.summable_steps.div_const τ)
        rw [hμ_nz_toReal]; split_ifs
        · rw [div_mul_eq_mul_div]
        · rw [zero_mul]; exact div_nonneg (by positivity) (le_of_lt hτ_pos)
    have hq_z_summ : Summable (fun x : ℝ × ℕ × ℕ => (μ_z x).toReal * (x.2.1 : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
        (hfin.summable_queries.div_const (1 - τ))
      rw [hμ_z_toReal]; split_ifs
      · rw [div_mul_eq_mul_div]
      · rw [zero_mul]; exact div_nonneg (by positivity) (le_of_lt h1τ_pos)
    have ht_z_summ : Summable (fun x : ℝ × ℕ × ℕ => (μ_z x).toReal * (x.2.2 : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun x => ?_)
        (hfin.summable_steps.div_const (1 - τ))
      rw [hμ_z_toReal]; split_ifs
      · rw [div_mul_eq_mul_div]
      · rw [zero_mul]; exact div_nonneg (by positivity) (le_of_lt h1τ_pos)
    have ha_eq : pmfMean μ_nz = r / τ := by
      unfold r pmfMean pmfExp
      rw [← tsum_div_const]
      refine tsum_congr fun x => ?_
      rw [hμ_nz_toReal]; by_cases hx : x.1 = 0 <;> simp [hx, div_mul_eq_mul_div]
    have hb_eq : pmfSecondMoment μ_nz = M / τ := by
      unfold M pmfSecondMoment pmfExp
      rw [← tsum_div_const]
      refine tsum_congr fun x => ?_
      rw [hμ_nz_toReal]; by_cases hx : x.1 = 0 <;> simp [hx, div_mul_eq_mul_div]
    have hq_comb : τ * pmfExpQueries μ_nz + (1 - τ) * pmfExpQueries μ_z = pmfExpQueries μ := by
      unfold pmfExpQueries pmfExp
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hfin_nz.summable_queries.mul_left τ).tsum_add (hq_z_summ.mul_left (1 - τ))]
      refine tsum_congr fun x => ?_
      rw [hμ_nz_toReal, hμ_z_toReal]
      by_cases hx : x.1 = 0
      · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero, zero_add]
        field_simp [ne_of_gt h1τ_pos]
      · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, zero_mul, mul_zero, add_zero]
        field_simp [ne_of_gt hτ_pos]
    have ht_comb : τ * pmfExpSteps μ_nz + (1 - τ) * pmfExpSteps μ_z = pmfExpSteps μ := by
      unfold pmfExpSteps pmfExp
      rw [← tsum_mul_left, ← tsum_mul_left,
        ← (hfin_nz.summable_steps.mul_left τ).tsum_add (ht_z_summ.mul_left (1 - τ))]
      refine tsum_congr fun x => ?_
      rw [hμ_nz_toReal, hμ_z_toReal]
      by_cases hx : x.1 = 0
      · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero, zero_add]
        field_simp [ne_of_gt h1τ_pos]
      · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, zero_mul, mul_zero, add_zero]
        field_simp [ne_of_gt hτ_pos]
    have hinner_spec := fun j =>
      recipSeries_inner_spec μ_nz μ_z hfin_nz hq_z_summ ht_z_summ ha_eq hb_eq j
    have hgeom_toReal : ∀ j : ℕ, (geomPMF τ hτ0 hτ1 j).toReal = τ ^ j * (1 - τ) :=
      fun j => by
        change (ENNReal.ofReal (τ ^ j * (1 - τ))).toReal = _
        exact ENNReal.toReal_ofReal (by positivity)
    have hswap1_r := recipSeries_geom_swap1 hτ_pos hτ1 hr0 hr1
    have hswap2 := recipSeries_geom_swap2 hτ_pos hτ1 hr0 hr1 hM0 hM1
    have hgeom_j : HasSum (fun j : ℕ => (τ ^ j * (1 - τ)) * (j : ℝ)) (τ / (1 - τ)) := by
      have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := τ) (by
        rw [Real.norm_of_nonneg hτ0]; exact hτ1)).mul_right (1 - τ)
      convert h1 using 1
      · ext j; ring
      · field_simp [ne_of_gt h1τ_pos]
    have hgeom_1 : HasSum (fun j : ℕ => τ ^ j * (1 - τ)) 1 := by
      have h1 := (hasSum_geometric_of_lt_one hτ0 hτ1).mul_right (1 - τ)
      rwa [inv_mul_cancel₀ (ne_of_gt h1τ_pos)] at h1
    -- Bind over `j ~ geomPMF τ`:
    rw [hdef]
    have hsq_out := pmfExp_bind_nonneg (geomPMF τ hτ0 hτ1) inner (h := fun z => z.1 ^ 2)
      (fun _ => sq_nonneg _)
      (fun j => (hinner_spec j).1.summable_sq)
      (by
        have heq :
            (fun j : ℕ =>
              (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => z.1 ^ 2)) =
            fun j : ℕ => (τ ^ j * (1 - τ)) *
              ∑ h ∈ Finset.range (j + 1),
                (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)) := by
          ext j; rw [hgeom_toReal j]; exact congrArg _ (hinner_spec j).2.2.1
        rw [heq]; exact hswap2.summable)
    have hval_out := pmfExp_bind_of_abs (geomPMF τ hτ0 hτ1) inner (h := fun z => z.1)
      (fun j => (hinner_spec j).1.summable_abs)
      (Summable.of_nonneg_of_le
        (fun j => mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ => by positivity))
        (fun j => by
          have hle1 : pmfExp (inner j) (fun z => |z.1|) ≤ 1 + pmfSecondMoment (inner j) := by
            unfold pmfSecondMoment pmfExp
            have h1 : ∑' z, (inner j z).toReal * |z.1| ≤
                ∑' z, ((inner j z).toReal + (inner j z).toReal * z.1 ^ 2) :=
              (hinner_spec j).1.summable_abs.tsum_le_tsum (fun z => by
                have : |z.1| ≤ 1 + z.1 ^ 2 := by
                  rcases le_total 0 z.1 with h | h
                  · rw [abs_of_nonneg h]; nlinarith
                  · rw [abs_of_nonpos h]; nlinarith
                nlinarith [pmf_toReal_nonneg (inner j) z])
                ((pmf_toReal_summable _).add (hinner_spec j).1.summable_sq)
            rw [(pmf_toReal_summable _).tsum_add (hinner_spec j).1.summable_sq,
              pmf_toReal_tsum] at h1
            exact h1
          exact mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg)
        (by
          have heq :
              (fun j : ℕ =>
                (geomPMF τ hτ0 hτ1 j).toReal * (1 + pmfSecondMoment (inner j))) =
              fun j : ℕ => (τ ^ j * (1 - τ)) + (τ ^ j * (1 - τ)) *
                ∑ h ∈ Finset.range (j + 1),
                  (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)) := by
            ext j; rw [hgeom_toReal j, (hinner_spec j).2.2.1]; ring
          rw [heq]; exact hgeom_1.summable.add hswap2.summable))
    have hq_out := pmfExp_bind_nonneg (geomPMF τ hτ0 hτ1) inner (h := fun z => (z.2.1 : ℝ))
      (fun _ => Nat.cast_nonneg _)
      (fun j => (hinner_spec j).1.summable_queries)
      (by
        have heq :
            (fun j : ℕ =>
              (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => (z.2.1 : ℝ))) =
            fun j : ℕ => pmfExpQueries μ_nz * ((τ ^ j * (1 - τ)) * (j : ℝ)) +
              pmfExpQueries μ_z * (τ ^ j * (1 - τ)) := by
          ext j; rw [hgeom_toReal j]; change _ * pmfExpQueries (inner j) = _
          rw [(hinner_spec j).2.2.2.1]; ring
        rw [heq]; exact (hgeom_j.summable.mul_left _).add (hgeom_1.summable.mul_left _))
    have ht_out := pmfExp_bind_nonneg (geomPMF τ hτ0 hτ1) inner (h := fun z => (z.2.2 : ℝ))
      (fun _ => Nat.cast_nonneg _)
      (fun j => (hinner_spec j).1.summable_steps)
      (by
        have heq :
            (fun j : ℕ =>
              (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => (z.2.2 : ℝ))) =
            fun j : ℕ => (pmfExpSteps μ_nz + 1) * ((τ ^ j * (1 - τ)) * (j : ℝ)) +
              (pmfExpSteps μ_z + 1) * (τ ^ j * (1 - τ)) := by
          ext j; rw [hgeom_toReal j]; change _ * pmfExpSteps (inner j) = _
          rw [(hinner_spec j).2.2.2.2]; ring
        rw [heq]; exact (hgeom_j.summable.mul_left _).add (hgeom_1.summable.mul_left _))
    refine ⟨⟨hsq_out.1, hq_out.1, ht_out.1⟩, ?_, ?_, ?_, ?_⟩
    · change pmfExp ((geomPMF τ hτ0 hτ1).bind inner) (fun z => z.1) = (1 - r)⁻¹
      rw [hval_out.2]
      change (∑' j : ℕ, (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => z.1)) = _
      have heq :
          (fun j : ℕ => (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => z.1)) =
          fun j : ℕ => (τ ^ j * (1 - τ)) * ∑ h ∈ Finset.range (j + 1), (r / τ) ^ h := by
        ext j; rw [hgeom_toReal j]; exact congrArg _ (hinner_spec j).2.1
      rw [heq, hswap1_r.tsum_eq]
    · change pmfExp ((geomPMF τ hτ0 hτ1).bind inner) (fun z => z.1 ^ 2) =
        (1 + r) / ((1 - r) * (1 - M))
      rw [hsq_out.2]
      change (∑' j : ℕ,
        (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => z.1 ^ 2)) = _
      have heq :
          (fun j : ℕ =>
            (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => z.1 ^ 2)) =
          fun j : ℕ => (τ ^ j * (1 - τ)) *
            ∑ h ∈ Finset.range (j + 1),
              (M / τ) ^ h * (1 + 2 * ∑ m ∈ Finset.range (j - h), (r / τ) ^ (m + 1)) := by
        ext j; rw [hgeom_toReal j]; exact congrArg _ (hinner_spec j).2.2.1
      rw [heq, hswap2.tsum_eq]
    · change pmfExp ((geomPMF τ hτ0 hτ1).bind inner) (fun z => (z.2.1 : ℝ)) =
        pmfExpQueries μ / (1 - τ)
      rw [hq_out.2]
      change (∑' j : ℕ,
        (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => (z.2.1 : ℝ))) = _
      have heq :
          (fun j : ℕ =>
            (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => (z.2.1 : ℝ))) =
          fun j : ℕ => pmfExpQueries μ_nz * ((τ ^ j * (1 - τ)) * (j : ℝ)) +
            pmfExpQueries μ_z * (τ ^ j * (1 - τ)) := by
        ext j; rw [hgeom_toReal j]; change _ * pmfExpQueries (inner j) = _
        rw [(hinner_spec j).2.2.2.1]; ring
      rw [heq, (hgeom_j.summable.mul_left _).tsum_add (hgeom_1.summable.mul_left _),
        tsum_mul_left, tsum_mul_left, hgeom_j.tsum_eq, hgeom_1.tsum_eq, mul_one]
      rw [← hq_comb]; field_simp [ne_of_gt h1τ_pos]
    · change pmfExp ((geomPMF τ hτ0 hτ1).bind inner) (fun z => (z.2.2 : ℝ)) =
        (pmfExpSteps μ + 1) / (1 - τ)
      rw [ht_out.2]
      change (∑' j : ℕ,
        (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => (z.2.2 : ℝ))) = _
      have heq :
          (fun j : ℕ =>
            (geomPMF τ hτ0 hτ1 j).toReal * pmfExp (inner j) (fun z => (z.2.2 : ℝ))) =
          fun j : ℕ => (pmfExpSteps μ_nz + 1) * ((τ ^ j * (1 - τ)) * (j : ℝ)) +
            (pmfExpSteps μ_z + 1) * (τ ^ j * (1 - τ)) := by
        ext j; rw [hgeom_toReal j]; change _ * pmfExpSteps (inner j) = _
        rw [(hinner_spec j).2.2.2.2]; ring
      rw [heq, (hgeom_j.summable.mul_left _).tsum_add (hgeom_1.summable.mul_left _),
        tsum_mul_left, tsum_mul_left, hgeom_j.tsum_eq, hgeom_1.tsum_eq, mul_one]
      rw [← ht_comb]; field_simp [ne_of_gt h1τ_pos]; ring

end ReciprocalSeries

end Papers.arxiv_2608_08616
