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

public import Papers.arxiv_2611_05981.RandomFormula
public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clause weights in Appendix A

Use the high-degree expansion of the weight in the proof of Lemma 2.8.
The product of the two Walsh characters compares the actual literal signs
to the unique falsifying pattern, giving a factor of minus one at true literals.
-/

namespace Papers.arxiv_2611_05981.Weighted

public section

open Finset
open BooleanFunction (walshChar)

variable {n k : ℕ}

/-- Number of nonconstant Fourier characters of degree at most three. -/
@[expose] def low (k : ℕ) : ℕ := k.choose 1 + k.choose 2 + k.choose 3

/-- The constant Fourier coefficient of the clause weight. -/
@[expose] noncomputable def center (k : ℕ) : ℝ := 1 - ((2 : ℝ) ^ k)⁻¹ * (1 + low k)

/-- Subsets of the literal positions indexing degrees four and above. -/
@[expose] def high (s : Scope n k) : Finset (Finset ↥s.val) :=
  univ.filter fun A ↦ 4 ≤ A.card

/-- Clause weight in the proof of Lemma 2.8. -/
@[expose] noncomputable def weight (x : Assignment n) (c : RandomClause n k) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ A ∈ high c.1,
    (1 - walshChar A c.2 * walshChar A (forbiddenSigns c.1 x))

theorem weight_zero {x : Assignment n} {c : RandomClause n k}
    (h : ¬(sat (drawClause c) x).Nonempty) : weight x c = 0 := by
  obtain ⟨s, a⟩ := c
  have he := of_not_not (mt (sat_drawClause_iff s a x).mpr h)
  subst a
  simp [weight]

private theorem card_pos_set (s : Scope n k) : Fintype.card ↥s.val = k := by
  rw [Fintype.card_coe, (mem_powersetCard.mp s.property).2]

/-- Counting the removed levels, including the constant character. -/
theorem card_high (s : Scope n k) : (high s).card + (1 + low k) = 2 ^ k := by
  have hlevel (j : ℕ) : #{A : Finset ↥s.val | A.card = j} = k.choose j := by
    have he : univ.filter (fun A : Finset ↥s.val ↦ A.card = j) =
        powersetCard j univ := by
      ext
      simp [mem_powersetCard]
    rw [he, card_powersetCard, card_univ, card_pos_set]
  have hu (A : Finset ↥s.val) :
      (if 4 ≤ A.card then 1 else 0) +
        ((if A.card = 0 then 1 else 0) +
          ((if A.card = 1 then 1 else 0) + (if A.card = 2 then 1 else 0) +
            (if A.card = 3 then 1 else 0))) = (1 : ℕ) := by
    split_ifs <;> omega
  have hsum := sum_congr (s₁ := univ) rfl (fun A _ ↦ hu A)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, hlevel, Nat.choose_zero_right,
    sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_finset, card_pos_set] at hsum
  exact hsum

theorem center_eq_card (s : Scope n k) :
    center k = ((2 : ℝ) ^ k)⁻¹ * (high s).card := by
  have hsize : ((high s).card : ℝ) + (1 + low k) = 2 ^ k := by exact_mod_cast card_high s
  unfold center
  rw [sub_eq_iff_eq_add, ← mul_add, hsize, inv_mul_cancel₀ (by positivity)]

/-- The degree-four-and-higher Walsh sum, before scaling by the sign probability. -/
@[expose] noncomputable def fluctuation (s : Scope n k) (u a : ↥s.val → Bool) : ℝ :=
  ∑ A ∈ high s, walshChar A a * walshChar A u

theorem weight_expansion (x : Assignment n) (s : Scope n k) (a : ↥s.val → Bool) :
    weight x ⟨s, a⟩ = center k - ((2 : ℝ) ^ k)⁻¹ * fluctuation s (forbiddenSigns s x) a := by
  simp only [weight, fluctuation, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    mul_sub, center_eq_card s]

theorem sum_fluctuation (s : Scope n k) (u : ↥s.val → Bool) :
    ∑ a, fluctuation s u a = 0 := by
  unfold fluctuation
  rw [sum_comm]
  refine sum_eq_zero fun A ha ↦ ?_
  have hne : A ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by
    have h := (mem_filter.mp ha).2
    omega))
  have hz := BooleanFunction.sum_walshChar_mul_walshChar A ∅
  simp only [BooleanFunction.walshChar_empty, mul_one, ite_eq_right hne] at hz
  rw [← sum_mul, hz, zero_mul]

theorem sum_fluctuation_mul (s : Scope n k) (u v : ↥s.val → Bool) :
    ∑ a, fluctuation s u a * fluctuation s v a =
      (2 : ℝ) ^ k * ∑ A ∈ high s, walshChar A u * walshChar A v := by
  have hA (A : Finset ↥s.val) (ha : A ∈ high s) :
      ∑ a, walshChar A a * fluctuation s v a = (2 : ℝ) ^ k * walshChar A v := by
    simp only [fluctuation, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, BooleanFunction.sum_walshChar_mul_walshChar, card_pos_set,
      ite_mul, zero_mul, sum_ite_eq, ite_eq_left ha]
  calc
    _ = ∑ A ∈ high s, (∑ a, walshChar A a * fluctuation s v a) * walshChar A u := by
      simp only [sum_mul]
      rw [sum_comm (s := high s)]
      refine sum_congr rfl fun a _ ↦ ?_
      unfold fluctuation
      rw [sum_mul]
      exact sum_congr rfl fun A _ ↦ mul_right_comm _ _ _
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun A ha ↦ by rw [hA A ha, mul_assoc, mul_comm (walshChar A v)]

theorem sum_weight (s : Scope n k) (x : Assignment n) :
    (∑ a, weight x (⟨s, a⟩ : RandomClause n k)) = (2 : ℝ) ^ k * center k := by
  simp only [weight_expansion, sum_sub_distrib, sum_const, card_univ, card_signs,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum, sum_fluctuation, mul_zero, sub_zero]

/-- Averaging the signs of two weights removes all pairs of distinct characters.
The coincident-assignment case gives the second moment. -/
theorem sum_weight_mul_weight (s : Scope n k) (x y : Assignment n) :
    (∑ a, weight x (⟨s, a⟩ : RandomClause n k) * weight y (⟨s, a⟩ : RandomClause n k)) =
      (2 : ℝ) ^ k * (center k ^ 2 + (((2 : ℝ) ^ k)⁻¹) ^ 2 *
        ∑ A ∈ high s, walshChar A (forbiddenSigns s x) * walshChar A (forbiddenSigns s y)) := by
  have hp (a : ↥s.val → Bool) :
      weight x (⟨s, a⟩ : RandomClause n k) * weight y (⟨s, a⟩ : RandomClause n k) =
      center k ^ 2 - (((2 : ℝ) ^ k)⁻¹ * center k) * fluctuation s (forbiddenSigns s x) a -
        (((2 : ℝ) ^ k)⁻¹ * center k) * fluctuation s (forbiddenSigns s y) a +
        (((2 : ℝ) ^ k)⁻¹) ^ 2 *
          (fluctuation s (forbiddenSigns s x) a * fluctuation s (forbiddenSigns s y) a) := by
    rw [weight_expansion, weight_expansion]
    ring
  simp only [hp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, card_signs,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_sum, sum_fluctuation, mul_zero, sub_zero,
    sum_fluctuation_mul]
  ring

theorem sum_weight_sq (s : Scope n k) (x : Assignment n) :
    (∑ a, weight x (⟨s, a⟩ : RandomClause n k) ^ 2) =
      (2 : ℝ) ^ k * (center k * (center k + ((2 : ℝ) ^ k)⁻¹)) := by
  simp only [sq, sum_weight_mul_weight, BooleanFunction.walshChar_mul_self, sum_const,
    nsmul_eq_mul, mul_one, center_eq_card s]
  ring

private theorem clause_average (hkn : k ≤ n) {f : RandomClause n k → ℝ} {μ : ℝ}
    (hf : ∀ s : Scope n k, ∑ a, f ⟨s, a⟩ = (2 : ℝ) ^ k * μ) :
    (∑ c, f c) / Fintype.card (RandomClause n k) = μ := by
  have hpos : 0 < n.choose k := Nat.choose_pos hkn
  simp only [Fintype.sum_sigma, hf, sum_const, card_univ, card_scope, nsmul_eq_mul,
    card_randomClause, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- First moment of a clause in Appendix A, including the widths below four. -/
theorem weight_mean (hkn : k ≤ n) (x : Assignment n) :
    (∑ c : RandomClause n k, weight x c) / Fintype.card (RandomClause n k) = center k :=
  clause_average hkn fun s ↦ sum_weight s x

/-- Second moment of the same clause under the uniform signed draw. -/
theorem weight_sq_mean (hkn : k ≤ n) (x : Assignment n) :
    (∑ c : RandomClause n k, weight x c ^ 2) / Fintype.card (RandomClause n k) =
      center k * (center k + ((2 : ℝ) ^ k)⁻¹) :=
  clause_average hkn fun s ↦ sum_weight_sq s x

end

end Papers.arxiv_2611_05981.Weighted
