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

public import Papers.arxiv_2611_05981.CoreGrid
import Mathlib.Tactic.Linarith

/-!
# Exponential deviations for counts of independent row types
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

variable {A : Type} [Fintype A] {n : ℕ} {b δ : ℝ}

open scoped Classical in
/-- Number of rows passing the prescribed tests. -/
@[expose] def tally (P : Fin n → A → Prop) (x : Fin n → A) :=
  (univ.filter fun i ↦ P i (x i)).card

theorem mgf (p : Fin n → Dist A) (P : Fin n → A → Prop) (z : ℝ) :
    ∑ x, (draw p).wt x * exp (z * (tally P x : ℝ)) =
      ∏ i, (1 + (p i).pr (P i) * (exp z - 1)) := by
  classical
  let f := fun i y ↦ if P i y then exp z else 1
  have hx (x : Fin n → A) : exp (z * (tally P x : ℝ)) = ∏ i ∈ univ, f i (x i) := by
    rw [mul_comm, exp_nat_mul]
    simp only [f, ← prod_filter, prod_const, tally]
  simp only [hx]
  rw [expect_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  have h (y : A) : (p i).wt y * f i y =
      (p i).wt y + (if P i y then (p i).wt y else 0) * (exp z - 1) := by
    by_cases he : P i y <;> simp [f, he]; ring
  rw [sum_congr rfl (fun y _ ↦ h y), sum_add_distrib, ← sum_mul, Dist.total, Dist.pr, sum_filter]

theorem row_bound {u z : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (hb : u ≤ b)
    (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) :
    1 + u * (exp z - 1) ≤ exp (b * z + 2 * z ^ 2) := by
  refine le_trans ?_ (add_one_le_exp _)
  nlinarith only [mul_le_mul_of_nonneg_left (exp_tilt hz hz') hu,
    mul_le_mul_of_nonneg_right hb hz, mul_le_mul_of_nonneg_right hv (sq_nonneg z)]

theorem deviation (p : Fin n → Dist A) (P : Fin n → A → Prop)
    (hp : ∀ i, (p i).pr (P i) ≤ b) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    (draw p).pr (fun x ↦ (b + δ) * n ≤ (tally P x : ℝ)) ≤ exp (-(δ ^ 2 / 8) * n) := by
  classical
  let z := δ / 4
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 / 2 := by unfold z; linarith
  have h : ∑ x, (draw p).wt x * exp (z * (tally P x : ℝ)) ≤
      exp (n * (b * z + 2 * z ^ 2)) := by
    rw [mgf, exp_nat_mul]
    refine le_trans (prod_le_prod₀ ?_ (fun i _ ↦
      row_bound (Dist.nonneg _ _) (Dist.le_one _ _) (hp i) hz hz')) ?_
    · have := sub_nonneg.mpr (one_le_exp_iff.mpr hz)
      exact fun i _ ↦ add_nonneg zero_le_one (mul_nonneg (Dist.nonneg _ _) this)
    · simp
  have he : exp (n * (b * z + 2 * z ^ 2)) =
      exp (-(δ ^ 2 / 8) * n) * exp (z * ((b + δ) * n)) := by
    rw [← exp_add]
    congr 1
    unfold z
    ring
  rw [he] at h
  apply le_of_mul_le_mul_right _ (exp_pos (z * ((b + δ) * n)))
  rw [Dist.pr, sum_filter, sum_mul]
  refine le_trans (sum_le_sum fun x _ ↦ ?_) h
  split
  next ht =>
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht hz)) ((draw p).pos x)
  · rw [zero_mul]
    exact mul_nonneg ((draw p).pos x) (exp_pos _).le

end

end

end Papers.arxiv_2611_05981.CoreLaw
