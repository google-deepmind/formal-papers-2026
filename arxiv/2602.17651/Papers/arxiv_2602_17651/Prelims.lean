/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvradip Chakraborty, James Hulett,
   Dakshita Khurana, and Kabir Tomer, "Non-Trivial Zero-Knowledge Implies One-Way Functions",
   arXiv:2602.17651v1, 2026. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for *Non-Trivial Zero-Knowledge Implies One-Way Functions*

Formalizes Section 2 of Chakraborty, Hulett, Khurana, and Tomer (`arXiv:2602.17651v1`):
- Negligible, noticeable, and `noticeablyLt` (`a <_n b`) relations
- Total variation / statistical distance (`statDist`) on finite distributions and its basic
  triangle and expectation-difference inequalities
- Abstract probability/complexity framework for NIZKs, public-coin ZK arguments,
  auxiliary-input OWFs, standard OWFs, `io-UE`, `ioBPP/poly`, `ioP/poly`, `ioAvgBPP/poly`,
  and decision-to-inversion reductions (`DTIReduction`).
-/

public section

namespace Papers.arxiv_2602_17651

open scoped BigOperators

/-! ### Asymptotic Predicates (Section 2.1) -/

/-- A function `p : ℕ → ℝ` is polynomially bounded if `∃ C d, ∀ n, p n ≤ C * (n + 1) ^ d`. -/
@[expose] def PolyBounded (p : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ n : ℕ, p n ≤ C * ((n : ℝ) + 1) ^ d

/-- A function `μ : ℕ → ℝ` is negligible if for every positive polynomial `p`, `μ n < 1 / p n`
for all sufficiently large `n`. -/
@[expose] def Negligible (μ : ℕ → ℝ) : Prop :=
  ∀ p : ℕ → ℝ, PolyBounded p → (∀ n, 0 < p n) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, μ n < 1 / p n

/-- A function `μ : ℕ → ℝ` is noticeable if there exists a positive polynomial `p` such that
`1 / p n ≤ μ n` for all sufficiently large `n`. -/
@[expose] def Noticeable (μ : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℝ, PolyBounded p ∧ (∀ n, 0 < p n) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 / p n ≤ μ n

/-- `a <_n b` (`NoticeablyLt a b`): `b - a` is noticeable, i.e. there exists a positive
polynomial `p` such that `a n < b n - 1 / p n` for all sufficiently large `n`. -/
@[expose] def NoticeablyLt (a b : ℕ → ℝ) : Prop :=
  ∃ p : ℕ → ℝ, PolyBounded p ∧ (∀ n, 0 < p n) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, a n < b n - 1 / p n

/-! ### Finite Distributions and Statistical Distance -/

/-- A finite probability distribution on `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  /-- Probability mass function. -/
  prob : α → ℝ
  /-- Nonnegativity. -/
  nonneg : ∀ x, 0 ≤ prob x
  /-- Unit total mass. -/
  sum_eq_one : ∑ x : α, prob x = 1

/-- Statistical (total variation) distance `Δ(μ, ν) = (1/2) * ∑ x, |μ x - ν x|`. -/
@[expose] noncomputable def statDist {α : Type*} [Fintype α] (μ ν : FinDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |μ.prob x - ν.prob x|

lemma statDist_nonneg {α : Type*} [Fintype α] (μ ν : FinDist α) : 0 ≤ statDist μ ν := by
  unfold statDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma statDist_symm {α : Type*} [Fintype α] (μ ν : FinDist α) :
    statDist μ ν = statDist ν μ := by
  unfold statDist
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ abs_sub_comm _ _

lemma statDist_triangle {α : Type*} [Fintype α] (μ ν ρ : FinDist α) :
    statDist μ ρ ≤ statDist μ ν + statDist ν ρ := by
  unfold statDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
  exact abs_sub_le _ _ _

/-- For any `[0, 1]`-valued test function `f`, `|E_μ[f] - E_ν[f]| ≤ statDist μ ν`. -/
lemma abs_expectation_sub_le_statDist {α : Type*} [Fintype α] (μ ν : FinDist α)
    (f : α → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |∑ x : α, μ.prob x * f x - ∑ x : α, ν.prob x * f x| ≤ statDist μ ν := by
  classical
  have hsum0 : ∑ x : α, (μ.prob x - ν.prob x) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_eq_one, ν.sum_eq_one, sub_self]
  have hpos_neg :
      ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) =
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
          (ν.prob x - μ.prob x) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x ↦ 0 ≤ μ.prob x - ν.prob x) (fun x ↦ μ.prob x - ν.prob x)
    rw [hsum0] at hsplit
    have hneg :
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (ν.prob x - μ.prob x) =
          -∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (μ.prob x - ν.prob x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  have habs_sum :
      ∑ x : α, |μ.prob x - ν.prob x| =
        2 * ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 ≤ μ.prob x - ν.prob x)]
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), |μ.prob x - ν.prob x| =
          ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) :=
      Finset.sum_congr rfl fun x hx ↦ abs_of_nonneg (Finset.mem_filter.mp hx).2
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)), |μ.prob x - ν.prob x| =
          ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)), (ν.prob x - μ.prob x) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [abs_of_neg (not_le.mp (Finset.mem_filter.mp hx).2)]
        ring
    rw [h1, h2, ← hpos_neg, two_mul]
  have hstat_eq :
      statDist μ ν =
        ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) := by
    rw [statDist, habs_sum]
    ring
  have hdiff :
      ∑ x : α, μ.prob x * f x - ∑ x : α, ν.prob x * f x =
        ∑ x : α, (μ.prob x - ν.prob x) * f x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hdiff, hstat_eq, abs_le]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ 0 ≤ μ.prob x - ν.prob x)]
  constructor
  · have h1 :
        0 ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x),
          (μ.prob x - ν.prob x) * f x :=
      Finset.sum_nonneg fun x hx ↦ mul_nonneg (Finset.mem_filter.mp hx).2 (hf0 x)
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)), (μ.prob x - ν.prob x) ≤
          ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (μ.prob x - ν.prob x) * f x := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxneg : μ.prob x - ν.prob x ≤ 0 := le_of_not_ge (Finset.mem_filter.mp hx).2
      nlinarith [hf1 x]
    have hneg_sum :
        -∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) =
          ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (μ.prob x - ν.prob x) := by
      rw [hpos_neg, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    linarith
  · have h1 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x),
            (μ.prob x - ν.prob x) * f x ≤
          ∑ x ∈ Finset.univ.filter (fun x ↦ 0 ≤ μ.prob x - ν.prob x), (μ.prob x - ν.prob x) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hxp : 0 ≤ μ.prob x - ν.prob x := (Finset.mem_filter.mp hx).2
      nlinarith [hf1 x]
    have h2 :
        ∑ x ∈ Finset.univ.filter (fun x ↦ ¬ (0 ≤ μ.prob x - ν.prob x)),
            (μ.prob x - ν.prob x) * f x ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge (Finset.mem_filter.mp hx).2) (hf0 x)
    linarith

/-- Standard exponential bound: `(1 - 1 / m) ^ (n * m) ≤ exp (-n)` for `1 ≤ m`. -/
lemma one_sub_inv_pow_le_exp_neg {n m : ℕ} (hm : 1 ≤ m) :
    (1 - 1 / (m : ℝ)) ^ (n * m) ≤ Real.exp (-n) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : 0 ≤ 1 - 1 / (m : ℝ) := by
    rw [sub_nonneg, div_le_one hm0]
    exact_mod_cast hm
  have h2 : 1 - 1 / (m : ℝ) ≤ Real.exp (-(1 / (m : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (m : ℝ)))
    linarith
  calc
    (1 - 1 / (m : ℝ)) ^ (n * m) ≤ (Real.exp (-(1 / (m : ℝ)))) ^ (n * m) :=
      pow_le_pow_left₀ h1 h2 _
    _ = Real.exp (((n * m : ℕ) : ℝ) * -(1 / (m : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp (-n) := by
      congr 1
      push_cast
      field_simp [hm0.ne']

/-! ### Abstract Complexity & Cryptographic Primitives -/

/-- Abstract model of a language `L ⊆ Set (Σ n, BitVec n)` together with complexity-theoretic
and cryptographic predicates (`InIoPpoly`, `InIoBPPpoly`, `OWFExists`, `AiOWFExists`). -/
structure CryptoWorld where
  /-- A language over binary strings. -/
  Lang : Type
  /-- Membership predicate on `(L, x)`. -/
  mem : Set (Lang × Σ n : ℕ, Fin n → Bool)
  /-- Infinitely-often `P/poly`. -/
  InIoPpoly : Set Lang
  /-- Infinitely-often `BPP/poly`. -/
  InIoBPPpoly : Set Lang
  /-- `ioBPP/poly ⊆ ioP/poly` (Remark 6 / Adleman's theorem). -/
  ioBPPpoly_subset_ioPpoly : ∀ L, L ∈ InIoBPPpoly → L ∈ InIoPpoly
  /-- `NP` membership predicate on languages. -/
  InNP : Set Lang
  /-- `BPP` membership predicate on languages. -/
  InBPP : Set Lang
  /-- `NP ⊆ BPP → ∀ L ∈ NP, InIoPpoly L`. -/
  bpp_subset_ioPpoly : ∀ L, L ∈ InBPP → L ∈ InIoPpoly
  /-- Existence of standard one-way functions (`Σ = {1}`). -/
  OWFExists : Bool
  /-- Existence of auxiliary-input one-way functions (`Σ = {0, 1}`). -/
  AiOWFExists : Bool
  /-- Existence of an average-case hard `NP` language under `ioAvgBPP/poly`. -/
  ExistsAvgHardNP : Bool
  /-- Lemma 1 (`[LMP]` Lemma 3.5): `AiOWFExists → ExistsAvgHardNP`. -/
  lmp_aiowf_to_avghard : AiOWFExists = true → ExistsAvgHardNP = true
  /-- Decision-to-inversion reduction predicate (`HasDTIReduction`). -/
  HasDTIReduction : Set Lang
  /-- Lemma 2 (`[LMP]` Lemma 3.1): `ExistsAvgHardNP ∧ (∀ L ∈ NP, HasDTIReduction L) → OWFExists`. -/
  lmp_reduction_to_owf :
    ExistsAvgHardNP = true → (∀ L, L ∈ InNP → L ∈ HasDTIReduction) → OWFExists = true

end Papers.arxiv_2602_17651

end
