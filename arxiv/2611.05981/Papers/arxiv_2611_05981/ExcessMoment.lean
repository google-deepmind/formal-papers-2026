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

public import Papers.arxiv_2611_05981.ExcessMixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A product moment bound with one pinning cost
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
  {F : Formula n m} {A B S : Finset (Fin n)} {a z : ℝ} {c : Clause n} {j : ℕ}
  {f : Assignment n → RandomClause n k → ℝ} {g : RandomClause n k → ℝ} {p q : ℝ}
  {h : k ≤ n}

/-- Expectation under the draw and a uniform solution, with zero for unsatisfiable draws. -/
@[expose] def moment (h : k ≤ n) (F : FormulaDraw n k m → Assignment n → ℝ) :=
  ∑ d, drawMass h d * ∑ x, uniform d x * F d x

theorem Test.inner (r : Test h U f g p q) (I : Finset (Fin m)) (d : FormulaDraw n k m)
    (x : Assignment n) :
    ∑ b, drawMass h b * (uniform (replace I d b) x * mixed I f g (replace I d b) x) ≤
      share (pool d I) U x * (p ^ I.card * ∏ i ∈ univ \ I, g (d i)) := by
  have hn := prod_nonneg (s := univ \ I) (f := fun i ↦ g (d i)) fun _ _ ↦ r.g_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (r.f_fresh I x) hn) (share_nonneg ..))
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  exact (mul_le_mul_of_nonneg_left (r.replace_le I d b x) (drawMass_pos _ _).le).trans_eq
    (by ring)

theorem Test.mixed_le (r : Test h U f g p q) (I : Finset (Fin m)) :
    moment h (mixed I f g) ≤ 2 ^ U.card * (p ^ I.card * q ^ (m - I.card)) := by
  have hp := r.p_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (r.g_base I) (pow_nonneg hp _)) (by positivity))
  rw [moment, resample_eq h I, mul_sum, mul_sum]
  refine sum_le_sum fun d _ ↦ ?_
  rw [mul_left_comm (p ^ I.card), mul_left_comm (2 ^ U.card)]
  refine mul_le_mul_of_nonneg_left ?_ (drawMass_pos _ _).le
  simp only [mul_sum]
  rw [sum_comm]
  have hg := prod_nonneg (s := univ \ I) (f := fun i ↦ g (d i)) fun _ _ ↦ r.g_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (share_sum (pool d I) U)
    (mul_nonneg (pow_nonneg hp I.card) hg))
  rw [sum_mul]
  exact sum_le_sum fun x _ ↦ r.inner I d x

/-- Independent expansion of the marks. The factor for pinning U is paid just once. -/
theorem Test.moment_le (r : Test h U f g p q) (m : ℕ) :
    moment h (fun (d : FormulaDraw n k m) x ↦ ∏ i, (f x (d i) + g (d i))) ≤
      2 ^ U.card * (p + q) ^ m := by
  have he : moment h (fun (d : FormulaDraw n k m) x ↦ ∏ i, (f x (d i) + g (d i))) =
      ∑ I ∈ (univ : Finset (Fin m)).powerset, moment h (mixed I f g) := by
    unfold moment
    rw [sum_comm (s := univ.powerset)]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [← mul_sum, sum_comm (s := univ.powerset)]
    refine congrArg (_ * ·) (sum_congr rfl fun x _ ↦ ?_)
    rw [← mul_sum]
    exact congrArg (uniform d x * ·) (prod_add (fun i ↦ f x (d i)) (fun i ↦ g (d i)) univ)
  rw [he]
  refine (sum_le_sum (fun I _ ↦ r.mixed_le I)).trans_eq ?_
  rw [← mul_sum]
  have ht := sum_pow_mul_eq_add_pow p q (univ : Finset (Fin m))
  rw [card_fin] at ht
  exact congrArg (2 ^ U.card * ·) ht

end

end

end Papers.arxiv_2611_05981.Excess
