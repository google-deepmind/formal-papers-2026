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

public import Papers.arxiv_2611_05981.WitnessDecay
public import Papers.arxiv_2611_05981.CoreTilt

/-!
# Concentration of the cardinality of the unforced set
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
variable {z : ℝ}

theorem mass_nonneg (hp : 0 ≤ p) (hh : p ≤ 1) (U : Finset (Fin n)) : 0 ≤ setMass p U :=
  mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hh) _)

theorem mass_sum (n : ℕ) (p : ℝ) : ∑ U : Finset (Fin n), setMass p U = 1 := by
  simpa only [setMass, Fintype.card_fin, add_sub_cancel, add_sub_cancel_left,
    one_pow] using Fintype.sum_pow_mul_eq_add_pow (Fin n) p (1 - p)

theorem mass_mgf (n : ℕ) (p z : ℝ) :
    ∑ U : Finset (Fin n), setMass p U * exp (U.card * z) = (p * exp z + (1 - p)) ^ n := by
  have he (U : Finset (Fin n)) : setMass p U * exp (U.card * z) =
      (p * exp z) ^ U.card * (1 - p) ^ (n - U.card) := by
    rw [setMass, exp_nat_mul, mul_pow, mul_right_comm]
  simp_rw [he]
  simpa only [Fintype.card_fin] using Fintype.sum_pow_mul_eq_add_pow (Fin n) (p * exp z) (1 - p)

/-- A Chernoff weight for a deviation of the number of unforced variables. -/
@[expose] def tailWeight (p N ε z : ℝ) (U : Finset (Fin n)) :=
  setMass p U * exp (z * (U.card - N) - ε ^ 2 / 4 * N)

theorem tail_nonneg (hp : 0 ≤ p) (hh : p ≤ 1) (N ε z : ℝ) (U : Finset (Fin n)) :
    0 ≤ tailWeight p N ε z U :=
  mul_nonneg (mass_nonneg hp hh U) (exp_pos _).le

theorem tail_sum (hp : 0 ≤ p) (hh : p ≤ 1) (hm : N = n * p)
    (hz : exp z ≤ 1 + z + 2 * z ^ 2) (he : z ^ 2 = ε ^ 2 / 16) :
    ∑ U : Finset (Fin n), tailWeight p N ε z U ≤ exp (-(ε ^ 2 / 8) * N) := by
  have ht (U : Finset (Fin n)) : tailWeight p N ε z U =
      setMass p U * exp (U.card * z) * exp (-(z * N) - ε ^ 2 / 4 * N) := by
    rw [tailWeight, mul_assoc, ← exp_add]
    congr 2
    ring
  simp_rw [ht]
  rw [← sum_mul, mass_mgf]
  refine (mul_le_mul_of_nonneg_right (CoreLaw.bin_moment hp hh z n) (exp_pos _).le).trans ?_
  rw [← exp_add, ← hm, exp_le_exp]
  have hn : 0 ≤ N := by rw [hm]; positivity
  rw [he] at hz
  linarith only [mul_le_mul_of_nonneg_left hz hn]

theorem negative_tilt (hz : 0 ≤ z) : exp (-z) ≤ 1 + -z + 2 * (-z) ^ 2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hp : 0 ≤ 1 + -z + 2 * (-z) ^ 2 := by nlinarith [sq_nonneg (z - 1)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp z) hp)
  linarith only [sq_nonneg z, pow_nonneg hz 3]

theorem atypical_le (hp : 0 ≤ p) (hh : p ≤ 1) (hm : 0 < N) (he : 0 ≤ ε)
    (hu : ¬ |(U.card : ℝ) / N - 1| ≤ ε) :
    setMass p U ≤ tailWeight p N ε (ε / 4) U + tailWeight p N ε (-(ε / 4)) U := by
  rw [abs_le, not_and_or] at hu
  rcases hu with hlo | hhi
  · have hl : (U.card : ℝ) ≤ (1 - ε) * N :=
      (div_le_iff₀ hm).mp (by linarith only [hlo])
    refine le_add_of_nonneg_of_le (tail_nonneg hp hh _ _ _ _) ?_
    exact le_mul_of_one_le_right (mass_nonneg hp hh U) (one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hl he]))
  · have hl : (1 + ε) * N ≤ (U.card : ℝ) :=
      (le_div_iff₀ hm).mp (by linarith only [hhi])
    refine le_add_of_le_of_nonneg ?_ (tail_nonneg hp hh _ _ _ _)
    exact le_mul_of_one_le_right (mass_nonneg hp hh U) (one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hl he]))

theorem mass_tails (hp : 0 ≤ p) (hh : p ≤ 1) (hm : N = n * p)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ∑ U : Finset (Fin n),
      (tailWeight p N ε (ε / 4) U + tailWeight p N ε (-(ε / 4)) U) ≤
        2 * exp (-(ε ^ 2 / 8) * N) := by
  rw [sum_add_distrib, two_mul]
  exact add_le_add
    (tail_sum hp hh hm (CoreLaw.exp_tilt (by positivity) (by linarith)) (by ring))
    (tail_sum hp hh hm (negative_tilt (by positivity)) (by ring))

end

end

end Papers.arxiv_2611_05981.Witness
