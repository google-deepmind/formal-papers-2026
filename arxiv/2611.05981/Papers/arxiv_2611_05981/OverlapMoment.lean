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

public import Papers.arxiv_2611_05981.OverlapBasic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential moment of the overlap in Appendix A

Pairing each assignment with its flip at a given coordinate gives the Gaussian
even-moment recursion as an inequality. Summing the resulting bounds on the
Taylor coefficients gives the constant 66 for the quartic-weighted moment.
-/

namespace Papers.arxiv_2611_05981.Weighted

open Finset BooleanFunction Filter

variable {n : ℕ}

private theorem paired_powers (a b : ℝ) (r j : ℕ) (hj : j ≤ 2 * r) :
    a ^ j * b ^ (2 * r - j) + b ^ j * a ^ (2 * r - j) ≤ a ^ (2 * r) + b ^ (2 * r) := by
  have hprod : 0 ≤ (|a| ^ j - |b| ^ j) * (|a| ^ (2 * r - j) - |b| ^ (2 * r - j)) := by
    rcases le_total |a| |b| with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
  calc
    _ ≤ |a ^ j * b ^ (2 * r - j)| + |b ^ j * a ^ (2 * r - j)| :=
      add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ |a| ^ (2 * r) + |b| ^ (2 * r) := by
      simp only [abs_mul, abs_pow]
      have hp (x : ℝ) : x ^ j * x ^ (2 * r - j) = x ^ (2 * r) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      linarith only [hprod, hp |a|, hp |b|]
    _ = _ := by rw [(even_two_mul r).pow_abs, (even_two_mul r).pow_abs]

private theorem slope (a b ε : ℝ) (he : ε ^ 2 = 1) (hd : a - b = 2 * ε) (r : ℕ) :
    ε * (a ^ (2 * r + 1) - b ^ (2 * r + 1)) ≤
      (2 * r + 1 : ℝ) * (a ^ (2 * r) + b ^ (2 * r)) := by
  let s (x y : ℝ) := ∑ i ∈ range (2 * r + 1), x ^ i * y ^ (2 * r - i)
  have hm : s a b * (a - b) = a ^ (2 * r + 1) - b ^ (2 * r + 1) :=
    geom_sum₂_mul a b (2 * r + 1)
  have hs : s a b = s b a := geom_sum₂_comm a b (2 * r + 1)
  calc
    _ = (s a b + s a b) * ε ^ 2 := by rw [← hm, hd]; ring
    _ = s a b + s b a := by rw [he, mul_one, hs]
    _ ≤ ∑ _i ∈ range (2 * r + 1), (a ^ (2 * r) + b ^ (2 * r)) := by
      unfold s
      rw [← sum_add_distrib]
      exact sum_le_sum fun j hj ↦ paired_powers a b r j (Nat.le_of_lt_succ (mem_range.mp hj))
    _ = _ := by simp [mul_add]

private noncomputable def agreementSum (x y : Assignment n) := ∑ i, agreement x y i

private theorem agreement_flip (x y : Assignment n) (i : Fin n) :
    agreement x (flipCoord i y) i = -agreement x y i := by
  simp only [agreement, flipCoord_apply]
  cases x i <;> cases y i <;> simp

private theorem total_sub_flip (x y : Assignment n) (i : Fin n) :
    agreementSum x y - agreementSum x (flipCoord i y) = 2 * agreement x y i := by
  rw [agreementSum, agreementSum, ← sum_sub_distrib, sum_eq_single i]
  · rw [agreement_flip]
    ring
  · intro j _ h
    rw [agreement, agreement, flipCoord_of_ne y h, sub_self]
  · simp

private theorem sum_coord (x : Assignment n) (i : Fin n) (r : ℕ) :
    (∑ y, agreement x y i * agreementSum x y ^ (2 * r + 1)) ≤
      (2 * r + 1 : ℝ) * ∑ y, agreementSum x y ^ (2 * r) := by
  let e : Equiv.Perm (Assignment n) :=
    Function.Involutive.toPerm (flipCoord i) (flipCoord_flipCoord i)
  let f (y : Assignment n) := agreement x y i * agreementSum x y ^ (2 * r + 1)
  let g (y : Assignment n) := agreementSum x y ^ (2 * r)
  have h : ∑ y, (f y + f (e y)) ≤ ∑ y, (2 * r + 1 : ℝ) * (g y + g (e y)) := by
    refine sum_le_sum fun y _ ↦ ?_
    have hsq : agreement x y i ^ 2 = 1 := by
      rw [← sq_abs, abs_agreement, one_pow]
    change f y + f (flipCoord i y) ≤ (2 * r + 1 : ℝ) * (g y + g (flipCoord i y))
    unfold f g
    rw [agreement_flip, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    exact slope _ _ _ hsq (total_sub_flip x y i) r
  rw [sum_add_distrib, Equiv.sum_comp e f, ← mul_sum, sum_add_distrib, Equiv.sum_comp e g] at h
  change ∑ y, f y ≤ (2 * r + 1 : ℝ) * ∑ y, g y
  linarith only [h]

private theorem sum_rec (x : Assignment n) (r : ℕ) :
    (∑ y, agreementSum x y ^ (2 * (r + 1))) ≤
      n * ((2 * r + 1 : ℝ) * ∑ y, agreementSum x y ^ (2 * r)) := by
  calc
    _ = ∑ y, ∑ i, agreement x y i * agreementSum x y ^ (2 * r + 1) := by
      refine sum_congr rfl fun y _ ↦ ?_
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, pow_succ', ← sum_mul]
      rfl
    _ ≤ ∑ _i : Fin n, (2 * r + 1 : ℝ) * ∑ y, agreementSum x y ^ (2 * r) := by
      rw [sum_comm]
      exact sum_le_sum fun i _ ↦ sum_coord x i r
    _ = _ := by simp

private theorem sum_energy_rec (hn : 0 < n) (x : Assignment n) (r : ℕ) :
    (∑ y, energy x y ^ (r + 1)) ≤ (2 * r + 1 : ℝ) * ∑ y, energy x y ^ r := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he (y : Assignment n) : energy x y = agreementSum x y ^ 2 / n := by
    rw [energy, bias, ite_eq_left hn, agreementSum]
    field_simp
  simp only [he, div_pow, ← pow_mul, ← sum_div]
  refine (div_le_div_of_nonneg_right (sum_rec x r) (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

/-- Even moments of the normalized agreement sum, summed over all assignments. -/
public theorem energy_moment (hn : 0 < n) (x : Assignment n) (r : ℕ) :
    (∑ y, energy x y ^ r) ≤ (2 : ℝ) ^ n * 2 ^ r * r.factorial := by
  induction r with
  | zero => simp [Assignment]
  | succ r ih =>
    refine (sum_energy_rec hn x r).trans ?_
    have hl : (2 * r + 1 : ℝ) ≤ 2 * (r + 1) := by linarith
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    ring

private noncomputable def bound (n r : ℕ) : ℝ :=
  2 ^ n * ((8 * (r : ℝ) ^ 2 + 40 * r + 66) / 2 ^ r)

private theorem taylor_step (hn : 0 < n) (x : Assignment n) (r : ℕ) :
    (∑ y, (energy x y ^ 2 + 1) * ((energy x y / 4) ^ r / r.factorial)) ≤
      bound n r - bound n (r + 1) := by
  have hfac : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc
    _ = ((∑ y, energy x y ^ (r + 2)) + ∑ y, energy x y ^ r) / (4 ^ r * r.factorial) := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [div_pow, pow_add]
      ring
    _ ≤ _ := by
      refine (div_le_div_of_nonneg_right
        (add_le_add (energy_moment hn x (r + 2)) (energy_moment hn x r))
        (by positivity)).trans_eq ?_
      unfold bound
      rw [Nat.factorial_succ, Nat.factorial_succ, pow_add, pow_succ,
        show (4 : ℝ) ^ r = 2 ^ r * 2 ^ r by rw [← mul_pow]; norm_num]
      push_cast
      field_simp
      ring

/-- Appendix A's quartic-weighted exponential moment, with its stated constant. -/
public theorem quartic_square_moment (hn : 0 < n) (x : Assignment n) :
    (∑ y, (energy x y ^ 2 + 1) * Real.exp (energy x y / 4)) ≤ (2 : ℝ) ^ n * 66 := by
  let term (y : Assignment n) (r : ℕ) :=
    (energy x y ^ 2 + 1) * ((energy x y / 4) ^ r / r.factorial)
  have ht (y : Assignment n) :
      HasSum (term y) ((energy x y ^ 2 + 1) * Real.exp (energy x y / 4)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (energy x y / 4)).mul_left _
  refine le_of_tendsto (tendsto_finsetSum univ fun y _ ↦ (ht y).tendsto_sum_nat) ?_
  refine Eventually.of_forall fun l ↦ ?_
  change ∑ y, ∑ r ∈ range l, term y r ≤ _
  rw [sum_comm]
  calc
    _ ≤ ∑ r ∈ range l, (bound n r - bound n (r + 1)) :=
      sum_le_sum fun r _ ↦ taylor_step hn x r
    _ = bound n 0 - bound n l := sum_range_sub' _ _
    _ ≤ bound n 0 := sub_le_self _ (by unfold bound; positivity)
    _ = _ := by simp [bound]

/-- A uniform bound on the exponential moment of the squared normalized sum. -/
public theorem square_moment (hn : 0 < n) (x : Assignment n) :
    (∑ y : Assignment n, Real.exp (energy x y / 4)) ≤ (2 : ℝ) ^ n * 100 := by
  calc
    _ ≤ ∑ y, (energy x y ^ 2 + 1) * Real.exp (energy x y / 4) :=
      sum_le_sum fun y _ ↦ le_mul_of_one_le_left (Real.exp_pos _).le
        (le_add_of_nonneg_left (sq_nonneg _))
    _ ≤ _ := (quartic_square_moment hn x).trans
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

end Papers.arxiv_2611_05981.Weighted
