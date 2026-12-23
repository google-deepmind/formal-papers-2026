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

public import Papers.arxiv_2611_05981.SpreadMoment
public import Papers.arxiv_2611_05981.ConnectTransferEvents
public import Papers.arxiv_2611_05981.Spread
import Mathlib.Tactic.FieldSimp

/-!
# Uniform proximity of coupled walks

Lemma 7.7(i). Iterate the one-step bound with a schedule of independent uniform
coordinates and fair bits. The resulting event is independent of all literal
signs and of all proposals once the update coordinates are known.
-/

namespace Papers.arxiv_2611_05981.Spread

public section

open Finset ConnectEvents

variable {n k m t : ℕ} {r : ℝ}

private theorem sum_schedules (f : List (Fin n) → ℝ) :
    ∑ us : Schedule n (t + 1), f ((List.ofFn us).map Prod.fst) =
      2 * ∑ vs : Schedule n t, ∑ v, f ((List.ofFn vs).map Prod.fst ++ [v]) := by
  let e := Fin.snocEquiv (n := t) (fun _ ↦ Fin n × Bool)
  rw [← Equiv.sum_comp e (fun us ↦ f ((List.ofFn us).map Prod.fst)), Fintype.sum_prod_type,
    sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun vs _ ↦ ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  have he (b : Bool) :
      (List.ofFn (e ((v, b), vs))).map Prod.fst = (List.ofFn vs).map Prod.fst ++ [v] := by
    rw [List.ofFn_succ']
    simp [e, Fin.snocEquiv, List.concat_eq_append]
  simp only [Fintype.sum_bool, he, two_mul]

private theorem schedule_card (n t : ℕ) :
    (Fintype.card (Schedule n (t + 1)) : ℝ) = 2 * n * Fintype.card (Schedule n t) := by
  simp only [Schedule, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  ring

/-- Iterate the exponential estimate with all schedules of length `t` equally likely. -/
theorem schedule_moment (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hr : r ≤ n / 4) (B : Finset (Fin n)) (t : ℕ) :
    ∑ us : Schedule n t, ∑ d : FormulaDraw n k m,
      potential hkn (tilt k n t) d (explored d B r ((List.ofFn us).map Prod.fst)) ≤
    Fintype.card (Schedule n t) * Real.exp B.card := by
  induction t with
  | zero =>
    simpa [explored, Schedule] using moment_zero hk hkn hm B
  | succ t ih =>
    rw [sum_schedules (fun vs ↦ ∑ d : FormulaDraw n k m,
      potential hkn (tilt k n (t + 1)) d (explored d B r vs)), schedule_card]
    calc
      _ ≤ 2 * ∑ vs : Schedule n t, n * ∑ d : FormulaDraw n k m,
          potential hkn (tilt k n t) d (explored d B r ((List.ofFn vs).map Prod.fst)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ moment_step hk hkn hm hr B _ t)
          (by norm_num)
      _ ≤ _ := by
        rw [← mul_sum, ← mul_assoc, mul_assoc (2 * (n : ℝ))]
        exact mul_le_mul_of_nonneg_left ih (by positivity)

private theorem pointwise_tail (hk : 1 ≤ k) (hkn : k ≤ n) (d : FormulaDraw n k m)
    (I : Finset (Fin n)) (r : ℝ) (t : ℕ) :
    drawMass hkn d * (if r ≤ (I.card : ℝ) then 1 else 0) * Real.exp (tilt k n t * r) ≤
      potential hkn (tilt k n t) d I := by
  have hp := drawMass_pos hkn d
  unfold potential
  split
  next hi =>
    rw [mul_one]
    have hh : I ⊆ near (drawFormula d) I := subset_union_left
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hi.trans (Nat.cast_le.mpr (card_le_card hh)))
        (tilt_pos hk (hk.trans hkn) t).le)) hp.le
  next => simp only [mul_zero, zero_mul]; positivity

/-- The stopped exploration reaches the threshold only with the stated probability.
This event bounds all choices of subformula, endpoints, signs and proposal bits. -/
theorem exploration_tail (hk : 1 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hr : r ≤ n / 4) (B : Finset (Fin n)) (t : ℕ) :
    (∑ d : FormulaDraw n k m, drawMass hkn d *
      scheduleRate (fun us : Schedule n t ↦
        r ≤ ((explored d B r ((List.ofFn us).map Prod.fst)).card : ℝ))) ≤
      Real.exp ((B.card : ℝ) - r / (scale k * Real.exp (scale k * t / n))) := by
  have hn := hk.trans hkn
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hpos : (0 : ℝ) < Fintype.card (Schedule n t) := Nat.cast_pos.mpr Fintype.card_pos
  have he : r / (scale k * Real.exp (scale k * t / n)) = tilt k n t * r := by
    rw [tilt, ite_eq_left ⟨hk, hn⟩, one_div, div_eq_inv_mul r]
  simp only [scheduleRate, ← mul_div_assoc, ← sum_div, mul_sum]
  rw [he, Real.exp_sub, div_le_iff₀ hpos, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _),
    sum_comm, sum_mul, mul_comm (Real.exp (B.card : ℝ))]
  refine le_trans ?_ (schedule_moment hk hkn hm hr B t)
  refine sum_le_sum fun us _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun d _ ↦ ?_
  exact pointwise_tail hk hkn d _ _ _

end

end Papers.arxiv_2611_05981.Spread
