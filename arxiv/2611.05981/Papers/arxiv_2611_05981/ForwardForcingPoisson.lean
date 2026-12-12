module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.ForwardForcing
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Poisson branching law in Lemma 3.3

At each variable draw an independent Poisson number of forcing clauses.
A clause has an ordered family of independent child samples. At the depth
boundary a variable can succeed only when there are no forcing clauses.
Summing over all countable outcomes gives both scalar recurrences.
-/

namespace Papers.arxiv_2611_05981.ForwardForcing

public section

noncomputable section

open Filter Real ForcingDrift

variable {μ p W : ℝ} {k : ℕ} {T : Trial}

/-- Explicit Poisson point mass for the number of clauses forcing a variable. -/
@[expose] def countMass (μ : ℝ) (j : ℕ) := exp (-μ) * μ ^ j / j.factorial

/-- A Poisson count and that many independent forcing-clause samples.
On success include the parent variable in the size. -/
@[expose] def branch (μ : ℝ) (C : Trial) : Trial where
  Sample := Σ j : ℕ, (required C j).Sample
  mass x := countMass μ x.1 * (required C x.1).mass x.2
  select x := ((required C x.1).select x.2).map Nat.succ

/-- Ordered forward Poisson sample truncated after `t` selected edges
on any root-to-leaf path, with one extra offspring count at the boundary. -/
@[expose] def tree (k : ℕ) (μ : ℝ) : ℕ → Trial
  | 0 => branch μ (trivialTrial none)
  | t + 1 => branch μ (choices (tree k μ t) (k - 1))

theorem count_pgf (μ q : ℝ) :
    HasSum (fun j : ℕ ↦ countMass μ j * q ^ j) (exp (μ * (q - 1))) := by
  convert (NormedSpace.expSeries_div_hasSum_exp (μ * q)).mul_left (exp (-μ)) using 1
  · funext j
    rw [countMass, mul_pow]
    ring
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    congr 1
    ring

theorem count_total (μ : ℝ) : HasSum (countMass μ) 1 := by
  simpa only [one_pow, mul_one, sub_self, mul_zero, Real.exp_zero] using count_pgf μ 1

theorem count_pgf_moment (μ q : ℝ) :
    HasSum (fun j : ℕ ↦ countMass μ j * q ^ j * j) (exp (μ * (q - 1)) * (μ * q)) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  refine ((count_pgf μ q).mul_right (μ * q)).congr_fun fun j ↦ ?_
  rw [countMass, countMass, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ]
  field_simp

private theorem count_size (μ q W : ℝ) :
    HasSum (fun j : ℕ ↦ countMass μ j * (q ^ j + q ^ j * (j * W)))
      (exp (μ * (q - 1)) * (1 + μ * q * W)) := by
  have ht := (count_pgf μ q).add ((count_pgf_moment μ q).mul_right W)
  rw [mul_add, mul_one, ← mul_assoc (exp _) _ W]
  refine ht.congr_fun fun j ↦ ?_
  ring

private theorem grouped {B : ℕ → Type} {f : (Σ j, B j) → ℝ} {g : ℕ → ℝ} {a : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : HasSum g a) (h : ∀ j, HasSum (fun y ↦ f ⟨j, y⟩) (g j)) :
    HasSum f a := by
  refine hg.sigma_of_hasSum h ((summable_sigma_of_nonneg hf).mpr
    ⟨fun j ↦ (h j).summable, ?_⟩)
  simpa only [fun j ↦ (h j).tsum_eq] using hg.summable

private theorem count_nonneg (hμ : 0 ≤ μ) (j : ℕ) : 0 ≤ countMass μ j := by
  unfold countMass
  positivity

private theorem hit_nonneg (s : Option ℕ) : 0 ≤ hit s := by cases s <;> simp [hit]

private theorem cost_nonneg (s : Option ℕ) : 0 ≤ cost s := by cases s <;> simp [cost]

private theorem hit_map (s : Option ℕ) : hit (s.map Nat.succ) = hit s := by
  cases s <;> rfl

private theorem cost_map (s : Option ℕ) : cost (s.map Nat.succ) = hit s + cost s := by
  cases s <;> simp [hit, cost, add_comm]

/-- The forcing-clause success probability enters the ordinary Poisson
generating function and its first moment. -/
theorem Moments.branch (h : Moments T p W) (hμ : 0 ≤ μ) :
    Moments (branch μ T) (exp (μ * (p - 1))) (1 + μ * p * W) := by
  have hm (x : (ForwardForcing.branch μ T).Sample) : 0 ≤ (ForwardForcing.branch μ T).mass x :=
    mul_nonneg (count_nonneg hμ x.1) ((h.required x.1).nonneg x.2)
  refine ⟨hm, ?_, ?_, ?_⟩
  · refine grouped hm (count_total μ) fun j ↦ ?_
    simpa only [ForwardForcing.branch, mul_one] using
      (h.required j).total.mul_left (countMass μ j)
  · refine grouped (fun x ↦ mul_nonneg (hm x) (hit_nonneg _)) (count_pgf μ p) fun j ↦ ?_
    simpa only [ForwardForcing.branch, hit_map, mul_assoc] using
      (h.required j).success.mul_left (countMass μ j)
  · refine grouped (fun x ↦ mul_nonneg (hm x) (cost_nonneg _)) (count_size μ p W) fun j ↦ ?_
    refine (((h.required j).success.add (h.required j).size).mul_left
      (countMass μ j)).congr_fun fun y ↦ ?_
    simp only [ForwardForcing.branch, cost_map, mul_add, mul_assoc]

/-- Exact success probability and size moment, summed over the full
sample space at the prescribed depth. -/
theorem tree_moments (k : ℕ) (hμ : 0 ≤ μ) (t : ℕ) :
    Moments (tree k μ t) (prob k μ t) (weight k μ t) := by
  induction t with
  | zero =>
    rw [tree, prob, weight]
    simpa using (trivial_failure 0).branch hμ
  | succ t ih =>
    rw [tree, prob, weight, update, rate]
    have ht := (ih.choices (k - 1)).branch hμ
    rwa [sub_sub_cancel_left, mul_neg, ← neg_mul] at ht

end

end

end Papers.arxiv_2611_05981.ForwardForcing
