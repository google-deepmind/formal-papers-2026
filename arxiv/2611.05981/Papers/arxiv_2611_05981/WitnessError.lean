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

public import Papers.arxiv_2611_05981.WitnessLaw
public import Papers.arxiv_2611_05981.WitnessTilt
import Mathlib.Tactic.Linarith

/-!
# An explicit error term for clauses with three or more incidences
-/

namespace Papers.arxiv_2611_05981.Witness

public section

noncomputable section

open Finset Real SoftField

open AuxiliaryCore

variable {n k m j q r : ℕ} {U W S R V A L B : Finset (Fin n)} {v w : Fin n}
  {x y : Assignment n} {c : RandomClause n k} {d : FormulaDraw n k j}
  {ε κ N u ξ T ρ : ℝ}
  {τ : ℝ}
  {t D p δ a b β ν : ℝ} {h l s : ℕ}

/-- Explicit coefficient for the error of order N/λ in the conditional first moment. -/
@[expose] def overhead (T : ℝ) := 432 * exp (2 * T) ^ 3

theorem overhead_pos (T : ℝ) : 0 < overhead T := by unfold overhead; positivity

theorem surcharge_cap (hk : 0 < k) (hn : k ≤ n) (m : ℕ) (x : Assignment n)
    (he : rate n k m = t) (ht : 12 * exp (2 * T) ≤ t)
    (hp : k * exp (-t) * t ≤ 1) (hN : N = n * exp (-t)) (hw : (W.card : ℝ) ≤ 3 * N) :
    surcharge k m x W T ≤ overhead T * (N / t) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans_le hn)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hq : (k : ℝ) * W.card / n ≤ 3 * (k * exp (-t)) := by
    rw [div_le_iff₀ hn']
    rw [hN] at hw
    linarith only [mul_le_mul_of_nonneg_left hw hk'.le]
  have hs := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * exp (2 * T) by positivity)
  have hb : 2 * exp (2 * T) * ((k : ℝ) * W.card / n) ≤ 1 / 2 := by
    refine hs.trans ?_
    linarith only [hp, mul_le_mul_of_nonneg_left ht (show 0 ≤ k * exp (-t) by positivity)]
  refine (surcharge_bound hk hn m x hb).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hs 3) (by norm_num : (0 : ℝ) ≤ 2))
      (show 0 ≤ t * (n / k) by positivity)).trans ?_
  have ha := pow_le_one₀ (by positivity) hp (n := 2)
  have hn0 : 0 < N := hN.symm ▸ mul_pos hn' (exp_pos _)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (mul_nonneg (overhead_pos T).le (div_nonneg hn0.le ht'.le)) ha)
  rw [overhead, hN]
  field_simp
  ring

/-- Matrix intensity with w fixed variables in the enlarged set. -/
@[expose] def rho (n k m w : ℕ) := ((n - w).choose (k - 2) : ℝ) * unitRate n k m

theorem rho_ratio (hk : 0 < k) (hkn : k ≤ n) (m w : ℕ) :
    rho n k m w =
      rate n k m * ((n - w).choose (k - 2) : ℝ) / ((n - 1).choose (k - 1) : ℝ) := by
  have he : 0 < ((n - 1).choose (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [rho, ← unit_rate hk hkn, eq_div_iff he.ne']
  ring

/-- Expected number of clauses of the two-true-literal pool. -/
@[expose] def twins (l : ℕ) (ρ : ℝ) := (l.choose 2 : ℝ) * ρ

/-- The exponent of the conditional first moment, excluding the matrix
and choice factors. Here D is the logarithm of the reciprocal tilt. -/
@[expose] def cost (q l h : ℕ) (t ρ N T D κ : ℝ) :=
  -twins l ρ + T * κ * N + overhead T * (N / t) + 25 * exp (-T) * N +
    (T + D) * h + exp (-D) * (q * t + twins l ρ)

/-- Upper bound on the conditional probability for a single pair of sets. -/
@[expose] def perPair (q l h : ℕ) (t ρ N u T D κ : ℝ) :=
  (exp (-t) / (1 - exp (-t))) ^ q *
    ((exp u - 1) ^ q * coupon l (ρ / u)) * exp (cost q l h t ρ N T D κ)

theorem setMass_pos (ht : 0 < t) (U : Finset (Fin n)) :
    0 < setMass (exp (-t)) U :=
  mul_pos (pow_pos (exp_pos _) _) (pow_pos
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))) _)

theorem perPair_pos (ht : 0 < t) (hs : Shape q l ρ N u) (h : ℕ) (T D κ : ℝ) :
    0 < perPair q l h t ρ N u T D κ := by
  have hc := coupon_pos (div_pos hs.rate hs.positive)
    (lt_of_le_of_lt (hs.identity.trans_le hs.upper) (by norm_num))
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hs.positive)
  unfold perPair
  positivity

theorem setMass_odds (ht : 0 < t) (hd : Disjoint S U) :
    setMass (exp (-t)) (U ∪ S) = setMass (exp (-t)) U *
      (exp (-t) / (1 - exp (-t))) ^ S.card := by
  have hc := card_union_of_disjoint hd.symm
  have hle := (card_le_univ (U ∪ S)).trans_eq (Fintype.card_fin n)
  have ha : n - U.card = (n - (U.card + S.card)) + S.card := by omega
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  rw [setMass, setMass, hc, ha, pow_add, pow_add, div_pow]
  field_simp

end

end

end Papers.arxiv_2611_05981.Witness
