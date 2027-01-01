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

public import Papers.arxiv_2611_05981.SquareClause

/-!
# Representing products of clause weights by additive shifts
-/

namespace Papers.arxiv_2611_05981.Square

public section

noncomputable section

open Finset Real Pinning

open Ordinary TreeUpdate

/-- Single root factor for risk `s` and falsifying root bit `b`. -/
@[expose] def factorAt (b r : Bool) (s : ℝ) := if b = r then 1 - s else 1

theorem factor_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (b r : Bool) :
    factorAt b r s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold factorAt
  split
  · exact ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  exact ⟨zero_le_one, le_rfl⟩

namespace Form

variable (R : Form) {s x y : ℝ} {N : ℕ}

theorem attach (hs : s ∈ Set.Icc (0 : ℝ) 1) (b : Bool) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    R.value (factorAt b false s * x) (factorAt b true s * y) =
      √(1 - s) * R.value (exp (-jump b s) * x) (exp (jump b s) * y) := by
  rcases hs.2.eq_or_lt with he|he
  · cases b <;> simp [factorAt, he, R.zero_left hy, R.zero_right hx]
  have hp := sqrt_pos.mpr (sub_pos.mpr he)
  rw [jump_eq hs, ← R.homogeneous hp.le]
  cases b <;> simp only [factorAt, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    neg_neg, exp_neg (log _), exp_log hp, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul,
    mul_self_sqrt (sub_nonneg.mpr hs.2)]

theorem product (b : Fin N → Bool) (s : Fin N → ℝ) (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) :
    R.value ((∏ i, factorAt (b i) false (s i)) * exp (-t))
      ((∏ i, factorAt (b i) true (s i)) * exp t) =
      (∏ i, √(1 - s i)) * R.field (t + ∑ i, jump (b i) (s i)) := by
  induction N generalizing t with
  | zero => simp [field]
  | succ N ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i ↦ factorAt (b i) true (s i)),
      mul_assoc, mul_assoc, R.attach (hs 0) (b 0)
        (mul_nonneg (prod_nonneg fun _ _ ↦ (factor_mem (hs _) _ _).1) (exp_pos _).le)
        (mul_nonneg (prod_nonneg fun _ _ ↦ (factor_mem (hs _) _ _).1) (exp_pos _).le)]
    rw [mul_left_comm (exp _), mul_left_comm (exp (jump _ _)), ← exp_add, ← exp_add,
      ← neg_add, ih (fun i ↦ b i.succ) (fun i ↦ s i.succ) (fun i ↦ hs i.succ)
        (jump (b 0) (s 0) + t)]
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc, add_comm (jump _ _) t, add_assoc]

variable {A : Type} {p : A → ℝ} {d : ℕ}

theorem perspective (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → Row A d) :
    F p x * R.test (root p x) =
      R.value (weight false (array p x) (labels x)) (weight true (array p x) (labels x)) := by
  rw [test, ← R.homogeneous (F_nonneg hp x), root_weight hp x]
  rw [mul_sub, mul_one, root_weight hp x, F, normalizer, add_sub_cancel_right]

end Form

end

end

end Papers.arxiv_2611_05981.Square
