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

public import Papers.arxiv_2611_05981.PlantExpansion

/-!
# A weighted count for the Hamming ball in the confinement theorem
-/

namespace Papers.arxiv_2611_05981.Shatter

public section

noncomputable section

open Finset Real CoreLaw

variable {n k m j q r l h : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N η α u ξ T ρ : ℝ}

open AuxiliaryCore Filter
open scoped Topology
open ForcingDrift
variable {i s : ℕ}
open Planted
variable {a b δ ζ : ℝ}

theorem binary_weight (x : Assignment n) (a : ℝ) :
    ∑ y : Assignment n, a ^ hammingDist x y = (a + 1) ^ n := by
  let f (v : Fin n) (z : Bool) := if x v ≠ z then a else 1
  have he (y : Assignment n) : a ^ hammingDist x y = ∏ v, f v (y v) := by
    rw [← card_delta, delta, ← prod_const, prod_filter]
  have hp (v) : ∑ z, f v z = a + 1 := by
    cases h : x v <;> simp [f, h, add_comm]
  simp_rw [he]
  rw [← Fintype.prod_sum f]
  simp only [hp, prod_const, card_fin]

theorem weighted_volume (n l : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (TauCeti.hammingBallVolume 2 n l : ℝ) * a ^ l ≤ exp (n * a) := by
  let x : Assignment n := fun _ ↦ false
  have hc : (TauCeti.hammingBall x l).card = TauCeti.hammingBallVolume 2 n l := by
    rw [TauCeti.card_hammingBall, Fintype.card_bool, Fintype.card_fin]
  rw [← hc, ← nsmul_eq_mul, ← sum_const, exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (add_one_le_exp a) n)
  rw [← binary_weight x]
  exact le_trans (sum_le_sum (fun y hy ↦
    pow_le_pow_of_le_one ha ha' (TauCeti.mem_hammingBall.mp hy)))
    (sum_le_univ_sum_of_nonneg fun _ ↦ pow_nonneg ha _)

theorem sphere_cost (hk : Large k) (hn : k ≤ n) :
    (TauCeti.hammingBallVolume 2 n ⌊radius k n⌋₊ : ℝ) ≤ exp (n / (6 * log k)) := by
  have hl := hk.lpos
  have hb := hk.bpos
  have ht : 1 ≤ log k := by linarith only [hk.hl]
  have ha : 1 / log k ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ht)
  have hr := Nat.floor_le (radius_pos hk hn).le
  have he := weighted_volume n ⌊radius k n⌋₊ (by positivity : 0 ≤ 1 / log k ^ 2) ha
  have hw : 1 / log k ^ 2 = exp (-(2 * log (log k))) := by
    rw [exp_neg, two_mul, exp_add, exp_log hl, sq, one_div]
  rw [← div_eq_mul_one_div, ← radius, hw, ← exp_nat_mul] at he
  refine le_of_mul_le_mul_right (he.trans ?_) (exp_pos _)
  rw [← exp_add, exp_le_exp]
  have hu : radius k n * (1 + 2 * log (log k)) ≤ n / (6 * log k) := by
    rw [radius, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hs : 6 * (1 + 2 * log (log k)) ≤ log k := by
      linarith only [hk.hbl, hk.hl]
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (Nat.cast_nonneg n) hl.le)]
  linarith only [hu, mul_le_mul_of_nonneg_right hr hb.le]

end

end

end Papers.arxiv_2611_05981.Shatter
