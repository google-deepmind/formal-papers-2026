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
public import Papers.arxiv_2611_05981.TreeDegrees
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contribution from large degrees in Lemma 7.6

At fixed width the generating function of a single degree at four is bounded
uniformly in the number of variables. The resulting exponential tail absorbs
both the linear cost of the first high-degree variable and the volume bound
for the part of the path before reaching it.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset Filter AuxiliaryCore
open scoped Topology

variable {n m k r D : ℕ}

/-- A bound for the contribution per variable of paths to a high degree. -/
@[expose] noncomputable def highCost (k r D : ℕ) : ℝ :=
  (1 + (k : ℝ)) * ballBound k D r / 2 ^ D * Real.exp (2 ^ k * (3 * (k : ℝ)))

theorem degree_four_moment (hk : 1 ≤ k) (hkn : k ≤ n) (v : Fin n) :
    (∑ d : FormulaDraw n k (2 ^ k * n), drawMass hkn d *
      (4 : ℝ) ^ (incidentClauses (drawFormula d) univ v).card) ≤
        Real.exp (2 ^ k * (3 * (k : ℝ))) := by
  have hn : 0 < n := by omega
  have hi (F : Formula n (2 ^ k * n)) : incidentClauses F univ v = incident F {v} := by
    ext j
    simp [incidentClauses, incident]
  simp_rw [hi]
  rw [incident_pgf]
  have hhit := hitMass_le hk hkn {v}
  rw [card_singleton, Nat.cast_one, mul_one] at hhit
  have hp : 0 ≤ hitMass k {v} := by unfold hitMass; positivity
  rw [show (4 : ℝ) - 1 = 3 by norm_num, add_comm]
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhit (by norm_num : (0 : ℝ) ≤ 3))
    (by positivity : (0 : ℝ) ≤ 2 ^ k * n)).trans_eq ?_
  field_simp

private theorem cost_exp (k r D l : ℕ) :
    ((if D < l then (1 + k * l) * ballBound k D r else 0 : ℕ) : ℝ) ≤
      (1 + (k : ℝ)) * ballBound k D r / 2 ^ D * 4 ^ l := by
  split
  · next h =>
    have hl : (l : ℝ) ≤ 2 ^ l := by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le
    have hD := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h.le
    have hl' : 1 + (k : ℝ) * l ≤ (1 + (k : ℝ)) * 2 ^ l := by
      rw [add_mul, one_mul]
      exact add_le_add (one_le_pow₀ (by norm_num)) (mul_le_mul_of_nonneg_left hl (by positivity))
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)) hD
      (by positivity) (by positivity)).trans_eq ?_
    ring
  · simp only [Nat.cast_zero]
    positivity

/-- Count all roots that see a variable of degree greater than `D`. The
variable can be chosen as the first one on the path with this property. -/
theorem highRoots_mean (hk : 1 ≤ k) (hkn : k ≤ n) (r D : ℕ) :
    (∑ d : FormulaDraw n k (2 ^ k * n), drawMass hkn d *
      (highRoots (drawFormula d) r D).card) ≤ n * highCost k r D := by
  let L := (1 + (k : ℝ)) * ballBound k D r / 2 ^ D
  have hL : 0 ≤ L := by unfold L; positivity
  have hh (d : FormulaDraw n k (2 ^ k * n)) :
      ((highRoots (drawFormula d) r D).card : ℝ) ≤
        ∑ v, L * 4 ^ (incidentClauses (drawFormula d) univ v).card := by
    have hw : ∀ j, (drawFormula d j).vars.card ≤ k := fun j ↦
      (mem_powersetCard.mp (d j).1.property).2.le
    refine (Nat.cast_le.mpr (highRoots_card hw r D)).trans ?_
    rw [Nat.cast_sum]
    exact sum_le_sum (fun v _ ↦ cost_exp k r D _)
  refine (sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (hh d) (drawMass_pos hkn d).le).trans ?_
  simp only [mul_sum, mul_left_comm (drawMass hkn _) L]
  rw [sum_comm]
  refine le_trans (b := ∑ _ : Fin n, highCost k r D) (sum_le_sum fun v _ ↦ ?_) ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (degree_four_moment hk hkn v) hL
  · rw [sum_const, card_fin, nsmul_eq_mul]

private theorem ball_polynomial (hk : 1 ≤ k) (hD : 1 ≤ D) (r : ℕ) :
    (ballBound k D r : ℝ) ≤ (r + 2 : ℝ) * (k : ℝ) ^ (r + 2) * D ^ (r + 2) := by
  have hv : (1 : ℝ) ≤ k * (D : ℝ) := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hk) (by exact_mod_cast hD)
  rw [ballBound, Nat.cast_sum]
  refine le_trans (b := ∑ _ ∈ range (r + 2), ((k : ℝ) * D) ^ (r + 2)) ?_ ?_
  · refine sum_le_sum fun i hi ↦ ?_
    rw [Nat.cast_pow, Nat.cast_mul]
    exact pow_le_pow_right₀ hv (mem_range.mp hi).le
  · rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, mul_pow, mul_assoc]

/-- For fixed width and radius the cost of high degrees tends to zero. -/
theorem highCost_small (hk : 1 ≤ k) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, highCost k r D ≤ ε := by
  let C := (1 + (k : ℝ)) * ((r + 2 : ℝ) * (k : ℝ) ^ (r + 2)) *
    Real.exp (2 ^ k * (3 * (k : ℝ)))
  have ht : Tendsto (fun D : ℕ ↦ C * ((D : ℝ) ^ (r + 2) * (2⁻¹ : ℝ) ^ D)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (r + 2)
        (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)).const_mul C
  filter_upwards [ht.eventually_le_const hε, eventually_ge_atTop 1] with D h hD
  refine le_trans ?_ h
  unfold highCost C
  rw [inv_pow]
  have hb := ball_polynomial hk hD r
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 1 + k))
      (by positivity : 0 ≤ ((2 : ℝ) ^ D)⁻¹)) (Real.exp_pos _).le).trans_eq ?_
  ring

end

end Papers.arxiv_2611_05981
