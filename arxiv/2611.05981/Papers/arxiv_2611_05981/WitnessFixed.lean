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

public import Papers.arxiv_2611_05981.WitnessError

/-!
# The conditional estimate for one proposed pair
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

/-- Finite conditions on the unforced probability, the enlarged set and
the two exponential tilts. -/
structure Bounds (n k w : ℕ) (t N T D : ℝ) : Prop where
  width : 2 ≤ k
  fits : k ≤ n
  large : 12 * exp (2 * T) ≤ t
  rare : k * exp (-t) * t ≤ 1
  mean : N = n * exp (-t)
  size : (w : ℝ) ≤ 3 * N
  row : log 2 ≤ T
  energy : 0 ≤ D

theorem Bounds.positive (h : Bounds n k s t N T D) : 0 < t :=
  lt_of_lt_of_le (by positivity) h.large

theorem Bounds.row_nonneg (h : Bounds n k s t N T D) : 0 ≤ T :=
  (log_nonneg (by norm_num)).trans h.row

theorem Bounds.half (h : Bounds n k s t N T D) : exp (-T) ≤ 1 / 2 := by
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp h.row)

theorem combine_exponents (q l h n m : ℕ) (t ρ N T D κ a : ℝ)
    (ha : a ≤ overhead T * (N / t)) :
    exp (-(m : ℝ)) * exp (T * (κ * N + h) + D * h) *
      exp (m - n * t - twins l ρ * (1 - exp (-D)) + q * t * exp (-D) + a) *
      exp (25 * exp (-T) * N) ≤ exp (-(n * t)) * exp (cost q l h t ρ N T D κ) := by
  simp only [← exp_add, exp_le_exp, cost]
  linarith only [ha]

theorem fixed_algebra (hs : Shape q l ρ N u) (ht : 0 < t) (hd : Disjoint S U)
    (hq : S.card = q) (h m : ℕ) (D κ : ℝ) {e a : ℝ}
    (he : e = m - n * t - twins l ρ * (1 - exp (-D)) + q * t * exp (-D) + a)
    (ha : a ≤ overhead T * (N / t)) :
    exp (-(m : ℝ)) * exp (T * (κ * N + h) + D * h) * (exp e *
      ((exp t - 1) ^ (n - (U ∪ S).card) *
        ((exp u - 1) ^ q * coupon l (ρ / u) * exp (25 * exp (-T) * N)))) ≤
        setMass (exp (-t)) U * perPair q l h t ρ N u T D κ := by
  have hc := coupon_pos (div_pos hs.rate hs.positive)
    (lt_of_le_of_lt (hs.identity.trans_le hs.upper) (by norm_num))
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  have hu := sub_pos.mpr (one_lt_exp_iff.mpr hs.positive)
  conv_rhs =>
    rw [perPair, ← mul_assoc, ← mul_assoc, ← hq, ← setMass_odds ht hd, ← normalizer, hq]
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_right (combine_exponents q l h n m t ρ N T D κ a ha)
    (show 0 ≤ (exp t - 1) ^ (n - (U ∪ S).card) * ((exp u - 1) ^ q * coupon l (ρ / u))
      by positivity)
  convert h₁ using 1 <;> ring

theorem realized_le (hb : Bounds n k (U.card + q) (rate n k m) N T D)
    (hs : Shape q (q + r) (rho n k m (U.card + q)) N u)
    (hd : Disjoint S U) (hr : R ⊆ U) (hq : S.card = q) (hr' : R.card = r)
    (x : Assignment n) (ε κ : ℝ) (h : ℕ) :
    chance (intensity (k := k) m x) (realized x ε κ N h U S R) ≤
      setMass (exp (-rate n k m)) U *
        perPair q (q + r) h (rate n k m) (rho n k m (U.card + q)) N u T D κ := by
  have hw : (U ∪ S).card = U.card + q := by rw [card_union_of_disjoint hd.symm, hq]
  have hl : (S ∪ R).card = q + r := by rw [card_union_of_disjoint (hd.mono_right hr), hq, hr']
  have he : entryRate k m (U ∪ S) = rho n k m (U.card + q) := by
    rw [entryRate, hw, rho]
  have hm := Shape.estimate (↥S) (↥(S ∪ R))
    (by simpa only [Fintype.card_coe, hq, hl] using hs :
      Shape (Fintype.card (↥S)) (Fintype.card (↥(S ∪ R))) (rho n k m (U.card + q)) N u)
    (exp_pos _) hb.half
  rw [Fintype.card_coe, Fintype.card_coe, hq, hl, ← he] at hm
  have hc := surcharge_cap (by have := hb.width; omega : 0 < k) hb.fits m x rfl
    hb.large hb.rare hb.mean (show ((U ∪ S).card : ℝ) ≤ 3 * N by rw [hw]; exact hb.size)
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hb.positive)
  refine (realized_chance hb.width hb.fits m x hr S hb.row_nonneg hb.energy ε κ N h).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by positivity)) (exp_pos _).le) (by positivity)) ?_
  rw [he]
  refine fixed_algebra hs hb.positive hd hq h m D κ ?_ hc
  rw [idleMass_eq hb.width hb.fits m x (union_subset subset_union_right
    (hr.trans subset_union_left)), he, hq, hl, twins]

end

end

end Papers.arxiv_2611_05981.Witness
