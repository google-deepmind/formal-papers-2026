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

public import Papers.arxiv_2611_05981.SoftFieldSplit
public import Papers.arxiv_2611_05981.SoftFieldPayoff
import Mathlib.Tactic.FieldSimp

/-!
# Field and size marks for the local reveal on a planted tree
-/

namespace Papers.arxiv_2611_05981.TreeFlow

public section

noncomputable section

open Real SoftField Finset

/-- The field is oriented toward the planted value. The second entry
counts the remaining free variables. -/
abbrev Mark := ℝ × ℕ

/-- A frozen vertex or a blocking clause has no free mark. -/
abbrev Message := Option Mark

/-- Evaluate a statistic on the free part of a distribution. -/
@[expose] def eval (f : Mark → ℝ) : Message → ℝ
  | none => 0
  | some z => f z

/-- The numerical contribution of a clause, ignoring the blocking indicator. -/
@[expose] def data (m : Message) : Mark := m.getD 0

/-- A clause with no free children can pin the parent. All remaining
clauses contribute their fields and free sizes additively. -/
@[expose] def combine {A : Type} (T : ℝ) (v : A → Message) (x : Cloud A) : Message :=
  let z := shift (data ∘ v) x
  if (∀ i, v (x.2 i) ≠ none) ∧ |z.1| ≤ T then some (z.1, 1 + z.2) else none

/-- Tilt each surviving clause by the negative field and drop the blockers. -/
@[expose] def tilt {A : Type} (p : A → ℝ) (v : A → Message) (i : A) :=
  p i * eval (fun z ↦ exp (-z.1)) (v i)

/-- At the root, undo the tilt after the window test and count the vertex. -/
@[expose] def undo (T : ℝ) (f : Mark → ℝ) (z : Mark) : ℝ :=
  if |z.1| ≤ T then exp z.1 * f (z.1, 1 + z.2) else 0

theorem probe_undo {f : Mark → ℝ} (hf : Probe f) (T : ℝ) : Probe (undo T f) := by
  obtain ⟨K, hK⟩ := hf.bound
  have hk := (hf.nonneg 0).trans (hK 0)
  constructor
  · intro z
    rw [undo]
    split
    · exact mul_nonneg (exp_pos _).le (hf.nonneg _)
    · exact le_rfl
  · refine ⟨exp T * K, fun z ↦ ?_⟩
    rw [undo]
    split
    · rename_i h
      exact mul_le_mul (exp_monotone ((le_abs_self _).trans h)) (hK _)
        (hf.nonneg _) (exp_pos _).le
    · positivity

variable {A : Type} {p : A → ℝ} {v : A → Message}

theorem eval_nonneg {f : Mark → ℝ} (h : ∀ z, 0 ≤ f z) (m : Message) :
    0 ≤ eval f m := by
  cases m with
  | none => exact le_rfl
  | some z => exact h z

theorem tilt_nonneg (hp : ∀ i, 0 ≤ p i) (v : A → Message) (i : A) :
    0 ≤ tilt p v i :=
  mul_nonneg (hp i) (eval_nonneg (fun _ ↦ (exp_pos _).le) _)

theorem tilt_factor (p : A → ℝ) (v : A → Message) (x : Cloud A)
    (h : ∀ i, v (x.2 i) ≠ none) :
    (∏ i, tilt p v (x.2 i)) =
    (∏ i, p (x.2 i)) * exp (-(shift (data ∘ v) x).1) := by
  rw [shift, Prod.fst_sum, ← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [tilt, Function.comp_apply]
  cases he : v (x.2 i) with
  | none => exact False.elim (h i he)
  | some z => rfl

theorem tilt_weight (p : A → ℝ) (v : A → Message) (T : ℝ) (f : Mark → ℝ)
    (x : Cloud A) :
    weight p x * eval f (combine T v x) =
      exp ((∑' i, tilt p v i) - ∑' i, p i) *
        (weight (tilt p v) x * undo T f (shift (data ∘ v) x)) := by
  by_cases h : ∀ i, v (x.2 i) ≠ none
  · simp only [combine, and_iff_right h, undo]
    split
    · rw [eval, weight, weight, tilt_factor p v x h, exp_sub, exp_neg, exp_neg, exp_neg]
      field_simp
    · simp [eval]
  · have he := h
    push Not at he
    obtain ⟨i, hi⟩ := he
    have hz : weight (tilt p v) x = 0 := by
      rw [weight, prod_eq_zero (mem_univ i) (by simp [tilt, hi, eval]), mul_zero]
    simp [combine, h, hz, eval]

end

end

end Papers.arxiv_2611_05981.TreeFlow
