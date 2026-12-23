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

public import Papers.arxiv_2611_05981.GiantComponent
public import Papers.arxiv_2611_05981.RandomFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# From mean failure to a typical formula

The last step of the proof of Theorem 1.1 uses two different probabilities.
The outer law is the uniform draw of indexed signed clauses. For a fixed draw
the inner law averages the algorithm over independent uniform endpoints.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

noncomputable section

variable {n k m L : ℕ}

/-- The conditional failure probability of the algorithm. Use the convention
of §7 on formulas with no solutions. -/
@[expose] def pairFailure (F : Formula n m) (p : Assignment n → Assignment n → ℝ) : ℝ :=
  let S := solutions F univ
  if S.Nonempty then 1 - (∑ x ∈ S, ∑ y ∈ S, p x y) / (S.card : ℝ) ^ 2 else 1

/-- Successful pairs come with short paths. -/
@[expose] def SoundAt (F : Formula n m) (p : Assignment n → Assignment n → ℝ) (L : ℕ) : Prop :=
  ∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, 0 < p x y →
    ∃ w, SatisfyingPath F univ x y w ∧ w.length ≤ L

/-- The two finite success conclusions of Theorem 1.1. -/
def Typical (F : Formula n m) (p : Assignment n → Assignment n → ℝ) (L : ℕ) : Prop :=
  0 < n ∧ (solutions F univ).Nonempty ∧ pairFailure F p ≤ 1 / (n : ℝ) ∧
  ∃ x ∈ solutions F univ,
    1 - 1 / (n : ℝ) ≤ (solutionBall F L x).card / ((solutions F univ).card : ℝ) ∧
    solutionBall F L x ⊆ region F 1 0 x ∧
    ∀ y ∈ solutionBall F L x, ∀ z ∈ solutionBall F L x,
      ∃ w, SatisfyingPath F univ y z w ∧ StaysIn (solutionBall F L x) y w ∧ w.length ≤ 2 * L

/-- Improving the success rate on every solution pair preserves typicality.
The component and its diameter are properties of the formula alone. -/
theorem Typical.mono {F : Formula n m} {p q : Assignment n → Assignment n → ℝ}
    (h : Typical F p L)
    (hpq : ∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, p x y ≤ q x y) :
    Typical F q L := by
  refine ⟨h.1, h.2.1, le_trans ?_ h.2.2.1, h.2.2.2⟩
  simp only [pairFailure, h.2.1, ↓reduceIte]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ hpq x hx y hy) (by positivity)) _

theorem pairFailure_nonneg {F : Formula n m} {p : Assignment n → Assignment n → ℝ}
    (hp : ∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, p x y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ pairFailure F p := by
  unfold pairFailure
  dsimp only
  split
  next h =>
    have hn : 0 < ((solutions F univ).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h)
    rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _x ∈ solutions F univ, ∑ _y ∈ solutions F univ, (1 : ℝ) :=
        sum_le_sum fun x hx => sum_le_sum fun y hy => (hp x hx y hy).2
      _ = _ := by simp [sq]
  next => exact zero_le_one

theorem typical_of_pairFailure {F : Formula n m} {p : Assignment n → Assignment n → ℝ}
    (hn : 0 < n) (hs : (solutions F univ).Nonempty)
    (hp : ∀ x ∈ solutions F univ, ∀ y ∈ solutions F univ, p x y ∈ Set.Icc (0 : ℝ) 1)
    (hok : SoundAt F p L) (hf : pairFailure F p ≤ 1 / (n : ℝ)) : Typical F p L := by
  refine ⟨hn, hs, hf, giantComponent_of_pair_success hn hs p hp hok ?_⟩
  simp only [pairFailure, hs, ↓reduceIte] at hf
  linarith

/-- The solution-count cutoff of §2, with denominators cleared. -/
@[expose] def CountCut (d : FormulaDraw n k m) : Prop :=
  (2 : ℝ) ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m ≤ cutoffFactor n k m * (drawSolutions d).card

theorem CountCut.nonempty {d : FormulaDraw n k m} (hk : 0 < k) (h : CountCut d) :
    (drawSolutions d).Nonempty := by
  by_contra he
  have h0 := not_nonempty_iff_eq_empty.mp he
  have hpos := expectedCount_pos (n := n) (m := m) hk
  unfold CountCut at h
  rw [h0, card_empty, Nat.cast_zero, mul_zero] at h
  exact hpos.not_ge h

open scoped Classical in
/-- Final Markov step in §7. The two estimates needed on the random formula
are explicit premises. -/
theorem typical_connectivity (hk : 0 < k) (hkn : k ≤ n)
    (p : FormulaDraw n k m → Assignment n → Assignment n → ℝ)
    (hp : ∀ d, ∀ x ∈ drawSolutions d, ∀ y ∈ drawSolutions d, p d x y ∈ Set.Icc (0 : ℝ) 1)
    (hok : ∀ d, SoundAt (drawFormula d) (p d) L)
    (hcount : ∑ d : FormulaDraw n k m with ¬ CountCut d, drawMass hkn d ≤ 1 / (2 * (n : ℝ)))
    (hmean : ∑ d : FormulaDraw n k m with CountCut d,
      drawMass hkn d * pairFailure (drawFormula d) (p d) ≤ 1 / (4 * (n : ℝ) ^ 2)) :
    1 - 1 / (n : ℝ) ≤ ∑ d with Typical (drawFormula d) (p d) L, drawMass hkn d := by
  have hn := hk.trans_le hkn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbound : (1 : ℝ) ≤
      (∑ d with Typical (drawFormula d) (p d) L, drawMass hkn d) +
      (∑ d : FormulaDraw n k m with ¬ CountCut d, drawMass hkn d) +
      n * ∑ d : FormulaDraw n k m with CountCut d,
        drawMass hkn d * pairFailure (drawFormula d) (p d) := by
    apply (sum_drawMass (m := m) hkn).symm.trans_le
    rw [sum_filter, sum_filter, sum_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro d _
    have hw := drawMass_pos hkn d
    split
    next =>
      have hf := pairFailure_nonneg (F := drawFormula d) (hp d)
      split_ifs <;> simp only [mul_zero, add_zero] <;> nlinarith [mul_nonneg hn'.le
        (mul_nonneg hw.le hf)]
    next hnt =>
      by_cases hc : CountCut d
      · rw [ite_eq_right (not_not.mpr hc), ite_eq_left hc, zero_add]
        have hfail : 1 / (n : ℝ) < pairFailure (drawFormula d) (p d) :=
          lt_of_not_ge fun h => hnt (typical_of_pairFailure hn (hc.nonempty hk) (hp d) (hok d) h)
        have hh := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hn').mp hfail).le hw.le
        linarith
      · simp [hc]
  have hscale : (n : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) + 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
    field_simp
    norm_num
  linarith [mul_le_mul_of_nonneg_left hmean hn'.le]

end

end

end Papers.arxiv_2611_05981
