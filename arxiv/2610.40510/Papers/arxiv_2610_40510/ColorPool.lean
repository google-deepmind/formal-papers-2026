module

/-
Formalization of Lemma 4.29 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.ColorEndpoint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting off the nearly deterministic colors

The remaining colors are pooled into a single block of size `l`. We transfer
a small entropy allowance between the blocks. A different tangent to the
logarithm handles very small blocks, including a block of one color.
-/

public section
namespace Papers.arxiv_2610_40510.ColorEntropy

open Finset Real
open scoped Finset

variable {q : ℕ} {ν : Law q} {t : ℝ}

/-- Colors close to having a deterministic marginal. -/
@[expose] noncomputable def strong (ν : Law q) : Finset (Fin q) :=
  univ.filter fun a => z ν a ≤ 1 / 64

/-- The complementary block of colors. -/
@[expose] noncomputable def weak (ν : Law q) : Finset (Fin q) := (strong ν)ᶜ

lemma mem_strong {a : Fin q} : a ∈ strong ν ↔ z ν a ≤ 1 / 64 := by simp [strong]

lemma mem_weak {a : Fin q} : a ∈ weak ν ↔ 1 / 64 < z ν a := by
  simp [weak, mem_strong]

lemma card_split (ν : Law q) : #(strong ν) + #(weak ν) = q := by
  rw [weak, card_add_card_compl, Fintype.card_fin]

lemma card_le_q (s : Finset (Fin q)) : #s ≤ q :=
  s.card_le_univ.trans_eq (Fintype.card_fin _)

/-- Slope parameter for the linear bound on the log of the pooled mass. -/
@[expose] noncomputable def A (l : ℕ) : ℝ := if l < 64 then exp (-4) else 1

/-- Coefficient of the entropy allowance transferred between the blocks. -/
@[expose] noncomputable def allowance (l : ℕ) : ℝ :=
  (if l < 64 then 4 else 1) - 1 / 4

lemma A_bounds (l : ℕ) : exp (-4) ≤ A l ∧ A l ≤ 1 := by
  have h : exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  unfold A; split <;> simp [h]

lemma A_pos (l : ℕ) : 0 < A l := (Real.exp_pos _).trans_le (A_bounds l).1

lemma A_lower (l : ℕ) : 1 / 100 ≤ A l := by
  refine le_trans ?_ (A_bounds l).1
  rw [exp_neg, ← one_div, one_div_le_one_div (by norm_num) (Real.exp_pos _)]
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
  rw [← Real.exp_nat_mul] at h
  norm_num at h
  linarith

lemma allowance_pos (l : ℕ) : 0 < allowance l := by
  unfold allowance; split <;> norm_num

lemma allowance_sqrt (l : ℕ) : 3 * √(l : ℝ) ≤ allowance l * l := by
  have h := Real.sq_sqrt (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
  unfold allowance
  split
  · cases l with
    | zero => simp
    | succ n =>
      have h1 : (1 : ℝ) ≤ (n.succ : ℝ) := by simp
      nlinarith [Real.one_le_sqrt.mpr h1]
  · rename_i h1
    have hl : (64 : ℝ) ≤ l := by exact_mod_cast le_of_not_gt h1
    nlinarith [Real.sqrt_nonneg (l : ℝ)]

lemma pool_tangent (h : Large q) (l : ℕ) :
    log (A l) - 1 + (l : ℝ) / q / A l ≤
      -(allowance l + 1 / 4) * (1 - (l : ℝ) / q) := by
  by_cases hl : l < 64
  · have hl' : (l : ℝ) < 64 := by exact_mod_cast hl
    have h1 : (l : ℝ) / q ≤ A l := by
      refine le_trans ?_ (A_lower l)
      rw [div_le_iff₀ h.qpos]
      linarith [h.le_q, h.big]
    have h2 := (div_le_one (A_pos l)).mpr h1
    simp only [A, allowance, hl, ↓reduceIte, Real.log_exp] at h2 ⊢
    linarith [div_nonneg (Nat.cast_nonneg l) h.qpos.le]
  · rw [A, ite_eq_right hl, Real.log_one, allowance, ite_eq_right hl]
    ring_nf
    exact le_rfl

/-- Relative error used when bounding the weak-color likelihoods. -/
@[expose] noncomputable def tau : ℝ := 1 / 1000000000

lemma tau_pos : 0 < tau := by norm_num [tau]

lemma Regime.large_deviation (h : Regime q t) : 38 + 4 / tau ≤ tau * t := by
  norm_num [tau]
  linarith [h.lo, h.big]

end Papers.arxiv_2610_40510.ColorEntropy
