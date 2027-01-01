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

public import Papers.arxiv_2611_05981.Incidence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite exponential estimate for Lemma 8.8

Use the generating function at the square root of the clause width, and count the
possible sets of variables by retaining one term of the binomial expansion.
-/

namespace Papers.arxiv_2611_05981

public section

namespace AuxiliaryCore

open Finset

variable {n k m D : ℕ}

/-- Retain the term indexed by `D` in the expansion of `(1/x + 1)^n`. -/
private theorem choose_exp_upper (hD : D ≤ n) {x : ℝ} (hx : 0 < x) :
    (n.choose D : ℝ) ≤ Real.exp (n / x + Real.log x * D) := by
  rw [Real.exp_add, mul_comm _ (D : ℝ), Real.exp_nat_mul, Real.exp_log hx,
    ← div_le_iff₀ (pow_pos hx _)]
  calc
    _ = x⁻¹ ^ D * 1 ^ (n - D) * (n.choose D : ℝ) := by
      rw [one_pow, mul_one, inv_pow, div_eq_mul_inv, mul_comm]
    _ ≤ (x⁻¹ + 1) ^ n := by
      rw [add_pow]
      exact single_le_sum (f := fun i => x⁻¹ ^ i * 1 ^ (n - i) * (n.choose i : ℝ))
        (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hD))
    _ ≤ Real.exp x⁻¹ ^ n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = _ := by rw [← Real.exp_nat_mul, div_eq_mul_inv]

private theorem tail_exp_upper {p t a : ℝ} (hp : 0 ≤ p) (ht : 1 ≤ t) :
    (1 + (t - 1) * p) ^ m / t ^ (⌊a⌋₊ + 1) ≤
      Real.exp (t * (m * p) - Real.log t * a) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  rw [Real.exp_sub]
  refine div_le_div₀ (Real.exp_pos _).le ?_ (Real.exp_pos _) ?_
  · have htm := sub_nonneg.mpr ht
    rw [mul_left_comm, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [add_comm]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_self t zero_le_one) hp) _).trans
      (Real.add_one_le_exp _)
  · have hfloor : a ≤ ((⌊a⌋₊ + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one a).le
    refine (Real.exp_monotone (mul_le_mul_of_nonneg_left hfloor (Real.log_nonneg ht))).trans_eq ?_
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log ht']

open scoped Classical in
/-- Finite exponential estimate for the failure of sparse incidence in Lemma 8.8. -/
theorem sparseIncidence_exp {ε κ N : ℝ} (hk : 2 ≤ k) (hkn : k ≤ n) (hD : D ≤ n)
    (hN : 0 ≤ N) (he : 0 < ε) (hc : 0 < κ) :
    (∑ d : FormulaDraw n k m with ¬ SparseIncidence (drawFormula d) k D ε κ N,
      drawMass hkn d) ≤
      Real.exp ((n : ℝ) / (k : ℝ) ^ 3 + 3 * Real.log k * D +
        Real.sqrt k * (m * (k * (D : ℝ) / n)) - Real.log k / 2 * (ε * κ * N / (4 * k))) := by
  have hk1 : 1 ≤ k := by omega
  have hkr : 1 ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkpos := zero_lt_one.trans_le hkr
  let a := ε * κ * N / (4 * k)
  have ha : 0 ≤ a := by unfold a; positivity
  have hL : (⌊a⌋₊ : ℝ) * (k - 1 : ℕ) ≤ ε * κ * N / 4 := by
    refine (mul_le_mul (Nat.floor_le ha) (Nat.cast_le.mpr (Nat.sub_le k 1))
      (Nat.cast_nonneg _) ha).trans_eq ?_
    unfold a
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hkpos.ne']
  have ht := Real.one_le_sqrt.mpr hkr
  refine (sparseIncidence_failure hk1 hkn hD ht hL).trans ?_
  have hchoose := choose_exp_upper hD (pow_pos hkpos 3)
  rw [Real.log_pow, Nat.cast_ofNat] at hchoose
  have htail := tail_exp_upper (m := m) (a := a) (p := k * (D : ℝ) / n) (by positivity) ht
  rw [Real.log_sqrt hkpos.le] at htail
  rw [add_sub_assoc, Real.exp_add]
  have htm := sub_nonneg.mpr ht
  exact mul_le_mul hchoose htail (by positivity) (Real.exp_pos _).le

end AuxiliaryCore

end

end Papers.arxiv_2611_05981
