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

public import Papers.arxiv_2611_05981.WitnessWindow
public import Papers.arxiv_2611_05981.WitnessMargin
public import Papers.arxiv_2611_05981.ObstructionTilt

/-!
# Entropy estimates for choosing forced and unforced variables
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}
  {t D p δ a b β ν : ℝ} {h l s : ℕ}

open Filter ForcingDrift
open scoped Topology

theorem reciprocal_le (hp : 0 ≤ p) (hh : p ≤ 1 / 2) :
    (1 - p)⁻¹ ≤ exp (2 * p) := by
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - p)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (add_one_le_exp (2 * p)) (by linarith : 0 ≤ 1 - p))
  nlinarith only [hp, hh]

theorem choose_forced (s : ℕ) (hp : 0 ≤ p) (hh : p ≤ 1 / 2) (hn : 0 < N)
    (hm : N = n * p) (hq : 0 < q) :
    ((n - s).choose q : ℝ) * (p / (1 - p)) ^ q ≤
      exp (q * (1 - log (q / N)) + 2 * p * q) := by
  let a := (q : ℝ) / N
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hq) hn
  have he : n * (a * p) = (q : ℝ) := by
    rw [mul_left_comm, ← hm, show a = (q : ℝ) / N from rfl, div_mul_cancel₀ _ hn.ne']
  have hf := Obstruction.choose_exp n q (mul_nonneg ha.le hp)
  rw [he] at hf
  have hs : ((n - s).choose q : ℝ) * (a * p) ^ q ≤ exp q :=
    le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.sub_le n s)))
      (pow_nonneg (mul_nonneg ha.le hp) _)) hf
  have hb : (a⁻¹ * (1 - p)⁻¹) ^ q ≤ (a⁻¹ * exp (2 * p)) ^ q := by
    have hd : 0 < 1 - p := by linarith
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (reciprocal_le hp hh) (by positivity)) _
  have hd : p / (1 - p) = a * p * (a⁻¹ * (1 - p)⁻¹) := by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ha.ne', one_mul, div_eq_mul_inv]
  rw [hd, mul_pow, ← mul_assoc]
  have hh' : 0 < 1 - p := by linarith
  refine (mul_le_mul hs hb (by positivity)
    (exp_pos _).le).trans_eq ?_
  rw [← exp_log ha, ← exp_neg, ← exp_add, ← exp_nat_mul, ← exp_add]
  congr 1
  rw [show (q : ℝ) / N = a from rfl]
  ring

theorem choose_active (hs : 0 < s) (hr : r ≤ s) :
    (s.choose r : ℝ) ≤ exp (s * line (r / (s : ℝ))) := by
  have hp : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have he : s * line (r / (s : ℝ)) =
      r * log (7 / 2) + (↑(s - r : ℕ) : ℝ) * log (7 / 5) := by
    rw [line, Nat.cast_sub hr]
    field_simp
  rw [he, exp_add, exp_nat_mul, exp_nat_mul, exp_log (by norm_num), exp_log (by norm_num)]
  have hb : (2 / 7 : ℝ) ^ r * (5 / 7 : ℝ) ^ (s - r) * s.choose r ≤ 1 := by
    have hh := single_le_sum (f := fun i ↦
      (2 / 7 : ℝ) ^ i * (5 / 7 : ℝ) ^ (s - i) * s.choose i)
      (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hr))
    rwa [← add_pow, show (2 / 7 : ℝ) + 5 / 7 = 1 by norm_num, one_pow] at hh
  rw [show (7 / 2 : ℝ) = (2 / 7 : ℝ)⁻¹ by norm_num,
    show (7 / 5 : ℝ) = (5 / 7 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow, ← mul_inv,
    ← one_div, le_div_iff₀ (by positivity), mul_comm]
  exact hb

end

end

end Papers.arxiv_2611_05981.Witness
