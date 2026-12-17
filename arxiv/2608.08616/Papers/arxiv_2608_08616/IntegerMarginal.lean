/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution:
   Formalization of: Hongyang Liu, Chunyang Wang, Yitong Yin, Yiyao Zhang, and Can Zhou,
   "A Counting and Sampling Lovász Local Lemma", arXiv:2608.08616v3,
   https://arxiv.org/abs/2608.08616 (author-contributed under the Google CLA and Apache-2.0).
-/

public import Papers.arxiv_2608_08616.ArithmeticTrees
public import Papers.arxiv_2608_08616.BudgetMarginal
public import Papers.arxiv_2608_08616.IntegerReciprocal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 with integer arithmetic

The search, active lists and recursive calls are shared with the original program.
The integer version uses the digit costs in `intProduct` and `intReciprocal`, and
changes a sign by inspecting the parity of the size of the tree. The proof prices
the two lists independently, then uses the exponential moment of the selected size.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2608_08616.Budgeted

/-- Change just the sign bit for an odd exponent. -/
@[expose] def paritySign (n : ℕ) (x : ℤ) : ℤ := if n % 2 = 0 then x else -x

lemma paritySign_cast (n : ℕ) (x : ℤ) : (paritySign n x : ℝ) = (-1 : ℝ) ^ n * (x : ℝ) := by
  unfold paritySign
  rcases Nat.even_or_odd n with h | h
  · rw [ite_eq_left (Nat.even_iff.mp h), h.neg_one_pow, one_mul]
  · have hne : n % 2 ≠ 0 := by obtain ⟨k, hk⟩ := h; omega
    rw [ite_eq_right hne, h.neg_one_pow]
    simp

/-- Signed integer operations in the shared control flow of Algorithm 2. -/
@[expose] noncomputable def integerOps : MarginalOps ℤ where
  indicator b := if b then 1 else 0
  recip := intReciprocal
  prod := intProduct
  multiply := intMul
  sign := paritySign

private lemma continuation_arithmetic {A D r l a b t : ℕ}
    (ht : 0 < t) (hr : r ≤ (D + 1) ^ 2 * t) (hl : l ≤ (D + 1) ^ 2 * t)
    (hab : 1 + a + b ≤ 1 + 7 * (D + 1) ^ 2 * t) :
    a + (b + (r * (2 * A + 4) + (r * 3 + 2) ^ 2 +
      (l * (2 * marginalDigitBound A D + 4) + (l * 3 + 2) ^ 2) +
      (r * 3 + 2) * (l * 3 + 2) + 1)) ≤ treeDigitBound A D t := by
  let x := (D + 1) ^ 2 * t
  have hx : 0 < x := by unfold x; positivity
  have ha : 1 + a + b ≤ 8 * x := by rw [mul_assoc] at hab; unfold x at *; omega
  have hr' : r * 3 + 2 ≤ 5 * x := by unfold x at *; omega
  have hl' : l * 3 + 2 ≤ 5 * x := by unfold x at *; omega
  have hz : x ≤ x ^ 2 := Nat.le_self_pow (by decide) x
  calc
    _ = (1 + a + b) + (r * (2 * A + 4) + (r * 3 + 2) ^ 2 +
        (l * (2 * marginalDigitBound A D + 4) + (l * 3 + 2) ^ 2) +
        (r * 3 + 2) * (l * 3 + 2)) := by ring
    _ ≤ 8 * x + (x * (2 * A + 4) + (5 * x) ^ 2 +
        (x * (2 * marginalDigitBound A D + 4) + (5 * x) ^ 2) +
        (5 * x) * (5 * x)) := by gcongr
    _ ≤ _ := by
      unfold treeDigitBound
      dsimp only
      unfold x at *
      nlinarith

variable {V : Type*} {Q : V → Type*} {C : Type*} [DecidableEq V]
  [∀ v, Fintype (Q v)] [∀ v, Nonempty (Q v)] [Fintype V]
  {m : DrawMode}

private lemma singleton_profile (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) {c : C} {k : ℕ} (hc : Φ.violProb c ≤ 1 / 40)
    (hk : (Φ.vbl c).card ≤ k) :
    ((testScope m Φ c).map 0 fun z => if z.1 then (1 : ℤ) else 0).intReciprocal.IntProfile
      Int.cast (singletonRecipPMF Φ c) (2 * (m.factor * (4 * (k + 1))) + 4) 3 := by
  have hw : work (drawChecked Φ c (blankAssign V Q)) ≤ ↑(4 * (k + 1) : ℕ) := by
    rw [work, costExp_drawChecked, unifAvg_const]
    simp only [zero_add, one_mul, add_zero]
    exact_mod_cast (show 2 * (Φ.vbl c).card + 1 ≤ 4 * (k + 1) by omega)
  have hi := (testScope_realizes hq Φ c).priced hw
  have ha := hi.map (g := Int.cast) 0 0 (fun z => if z.1 then (1 : ℤ) else 0)
    (fun z => if z.1 then (1 : ℝ) else 0) (fun z => by simp [apply_ite])
  have hm := singletonViolPMF_moments Φ c
  refine Priced.reciprocal (μ := singletonViolPMF Φ c) ha hm.finite ?_ ?_
  · rwa [singletonViolPMF_nonzeroProb]
  · rw [hm.secondMoment]
    linarith

variable [Finite C] [DecidableEq C] [LinearOrder C]

/-- The signed marginal estimator uses integer registers throughout. -/
@[expose] noncomputable def intMarginal (m : DrawMode) (Φ : CSPFormula V Q C) (𝒞 : Finset C)
    (c₀ : C) : Budgeted ℤ :=
  marginalWith integerOps m Φ 𝒞 c₀

/-- Each call has the original output law under the integer embedding and at most the
original expected oracle count. The work bound includes generating all the operands. -/
theorem intMarginal_priced (hq : ∀ v, m.fits (Q v))
    (Φ : CSPFormula V Q C) {𝒞 : Finset C} {p : ℝ} {D k : ℕ}
    (hLLL : Φ.SatisfiesCountingLLL 𝒞 p D) (hD : 1 ≤ D)
    (hk : ∀ c ∈ 𝒞, (Φ.vbl c).card ≤ k) :
    ∀ 𝒟 ⊆ 𝒞, ∀ c₀ ∈ 𝒟, (intMarginal m Φ 𝒟 c₀).Priced Int.cast
      (randMargEstPMF Φ 𝒟 c₀) (marginalDigitBound (m.factor * (4 * (k + 1))) D) := by
  have hp := countingLLL_p_lt_inv_40 hD hLLL.lll
  have hcorr := randMargEstPMF_correctness Φ hLLL hD
  let A := m.factor * (4 * (k + 1))
  suffices h : ∀ n : ℕ, ∀ 𝒟 ⊆ 𝒞, 𝒟.card = n → ∀ c₀ ∈ 𝒟,
      (intMarginal m Φ 𝒟 c₀).Priced Int.cast (randMargEstPMF Φ 𝒟 c₀)
        (marginalDigitBound A D) by exact fun 𝒟 hsub => h 𝒟.card 𝒟 hsub rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro 𝒟 h𝒟 hcard c₀ hc₀
    have hd := hLLL.mono h𝒟
    have hs := (select_realizes hq Φ 𝒟 c₀).priced
      (selectTreePMF_work_le Φ hc₀ hd hD (fun c hc => hk c (h𝒟 hc)))
    rw [intMarginal, marginalWith, randMargEstPMF, ite_eq_left hc₀, dite_eq_left hc₀]
    rw [show marginalDigitBound A D = A + (2 * A + 128 * (D + 1) ^ 2) by
      unfold marginalDigitBound; omega]
    refine hs.branch (t := fun o => o.elim 0 fun T => treeDigitBound A D T.card)
      (fun z hz => ?_) (selectTreePMF_digit_budget Φ hc₀ hd hD A)
    cases ht : z.val with
    | none =>
      simpa [integerOps] using priced_ret (fun x : ℤ => (x : ℝ)) 0
    | some T =>
      have hT := selectTreePMF_support_some_mem Φ hc₀ hz ht
      obtain ⟨hsT, hr, _⟩ := (Φ.mem_twoTrees_iff _ _ _).mp hT
      dsimp only [integerOps, Option.elim]
      rw [prep_cost]
      refine Priced.mono ((rejected_computes _ _ _ _).then_priced
        ((subproblems_computes _ _ _ _).then_priced
          (Priced.map (IntProfile.priced (IntProfile.mul
            (intProduct_cast (T := 2 * A + 4) (W := 3) _ ?_)
            (intProduct_cast (T := 2 * marginalDigitBound A D + 4) (W := 3) _ ?_)
            Int.cast_mul)) 1 1 _ _ (paritySign_cast _)) _) _) ?_
      · intro c hc
        rw [rejectedScan_val Φ hT, Finset.mem_sort] at hc
        have hm := (canonicalTreeState_spec Φ hc₀ hr).rejected_sub hc
        exact singleton_profile hq Φ ((hd.violProb_le c hm).trans hp.le) (hk c (h𝒟 hm))
      · intro e he
        rw [buildChildren_val] at he
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        have hlt := nbrTwoPrefix_card_lt Φ hr hsT (i.1 + 1)
        have hsub := ((nbrTwoPrefix_subset Φ hr hsT (i.1 + 1)).trans
          (Finset.erase_subset _ _)).trans h𝒟
        have hi := nbrTwoList_getElem_mem_prefix Φ 𝒟 c₀ T i
        have hm := hcorr _ hsub _ hi
        have hv := (hLLL.violProb_le _ (hsub hi)).trans hp.le
        simp only [hlt, ↓reduceDIte]
        exact (ih _ (hcard ▸ hlt) _ hsub rfl _ hi).reciprocal hm.finite
          (hm.nonzeroProb_le.trans hv) (by linarith [hm.secondMoment_le])
      · refine continuation_arithmetic (Finset.card_pos.mpr ⟨_, hr⟩) ?_ ?_ ?_
        · rw [rejectedScan_val Φ hT, Finset.length_sort]
          exact (card_canonicalRejected_le Φ hd.depDeg_le hT).trans (by gcongr; omega)
        · rw [buildChildren_val, List.length_map, List.length_finRange]
          exact nbrTwoList_length_le Φ hd.depDeg_le hT
        · exact_mod_cast randTreePrep_le Φ hd.depDeg_le hT

end Papers.arxiv_2608_08616.Budgeted
