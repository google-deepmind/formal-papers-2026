module

/-
Formalization of Lemma 4.28 of "Zero-freeness for Random Regular Graphs up to the Replica
Symmetry Breaking Threshold" by Zejia Chen, Chunyang Wang and Xinyuan Zhang
(arXiv:2610.40510v2).
-/

public import Papers.arxiv_2610_40510.IndepDensity
public import Papers.arxiv_2610_40510.IndepTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second-moment rate is at most twice the first-moment rate

For a pair of independent sets of common density `x`, tilt the product of
the single-set edge laws by the vertex likelihood at each endpoint. Its
total mass differs from one by a quadratic in the deviation of the overlap
from independence. The vertex mutual information pays for this quadratic.
-/

public section
namespace Papers.arxiv_2610_40510.IndepMoment

open Real Finset ColorEntropy
open scoped Matrix

/-- Exponential first-moment rate for independent sets at density `x`. -/
@[expose] noncomputable def rate (d : ℕ) (x : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (ent x + ent (1 - x)) - (d : ℝ) / 2 * (ent (1 - 2 * x) + 2 * ent x)

/-- Joint membership law of two sets of equal density and overlap `y`. -/
@[expose] noncomputable def pairLaw (x y : ℝ) : Fin 4 → ℝ :=
  ![1 - 2 * x + y, x - y, x - y, y]

private noncomputable def factor (x : ℝ) : Fin 4 → ℝ :=
  ![(1 - 2 * x) / (1 - x) ^ 2, 1 / (1 - x), 1 / (1 - x), 1 / (1 - 2 * x)]

private noncomputable def weight (x y : ℝ) (i : Fin 4) : ℝ :=
  pairLaw x y i * factor x i

variable {d : ℕ} {x y : ℝ}

private lemma factor_pos (hx : x < 1 / 2) (i : Fin 4) : 0 < factor x i := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - 2 * x := by linarith
  fin_cases i
  · exact div_pos h2 (pow_pos h1 _)
  · exact div_pos zero_lt_one h1
  · exact div_pos zero_lt_one h1
  exact div_pos zero_lt_one h2

private lemma weighted_log {a b : ℝ} (hb : 0 < b) :
    a * log (a * b) = ent a + a * log b := by
  by_cases ha : a = 0
  · simp [ha, ent_zero]
  rw [ent, Real.log_mul ha hb.ne', mul_add]

private lemma weight_log_sum (hx : x < 1 / 2) (y : ℝ) :
    ∑ i, pairLaw x y i * log (weight x y i) =
      ∑ i, ent (pairLaw x y i) + (ent (1 - 2 * x) - 2 * ent (1 - x)) := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - 2 * x := by linarith
  simp only [weight, weighted_log (factor_pos hx _), sum_add_distrib]
  congr 1
  simp [Fin.sum_univ_succ, pairLaw, factor, Real.log_div h2.ne' (pow_pos h1 2).ne',
    Real.log_pow, ent]
  ring

private lemma weight_mass (hx : x < 1 / 2) (y : ℝ) :
    tiltMass (weight x y) = 1 + (y - x ^ 2) ^ 2 / (1 - x) ^ 4 := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - 2 * x := by linarith
  rw [tilt_mass_eq]
  simp [weight, pairLaw, factor]
  field_simp
  ring

private lemma vertex_log_sum (x y : ℝ) :
    ∑ i, ent (pairLaw x y i) = info x y + 2 * (ent x + ent (1 - x)) := by
  simp [Fin.sum_univ_succ, pairLaw, info]
  ring

lemma pair_rate (h : Suitable d x) {Q : Fin 4 → Fin 4 → ℝ}
    (hm : IsEdgeMarginal (pairLaw x y) Q) (hs : ∀ i j, 0 < Q i j → allowed i j) :
    profileEntropicRate d (pairLaw x y) Q ≤ 2 * rate d x := by
  have hw (i : Fin 4) : 0 ≤ weight x y i := mul_nonneg (hm.1 i) (factor_pos h.half i).le
  have hp (i : Fin 4) (hi : 0 < pairLaw x y i) : 0 < weight x y i :=
    mul_pos hi (factor_pos h.half i)
  have he := tilt_bound hm hs hw hp
  rw [weight_mass h.half, weight_log_sum h.half, vertex_log_sum] at he
  have hy : 0 ≤ y := hm.1 3
  have hyx : y ≤ x := sub_nonneg.mp (show 0 ≤ x - y from hm.1 1)
  have hi := info_dominates h hy hyx
  change ((d : ℝ) - 1) * (∑ i, ent (pairLaw x y i)) -
    (d : ℝ) / 2 * (∑ i, ∑ j, ent (Q i j)) ≤ _
  rw [vertex_log_sum, rate]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg d : (0 : ℝ) ≤ d), hi]

end Papers.arxiv_2610_40510.IndepMoment
