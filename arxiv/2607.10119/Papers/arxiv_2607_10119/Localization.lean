module

/-
Copyright 2026 Chunyang Wang
Released under Apache 2.0 license as described in the file LICENSE.

Source: Chunyang Wang, Yuichi Yoshida, and Zihan Zhang, arXiv:2607.10119v1.
-/

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Averaging over color reveals

The combinatorial part of the local-to-global argument in Section 3 counts
each remaining pair once for each color that can be revealed outside it.
-/

namespace Papers.arxiv_2607_10119

open scoped BigOperators

public section

variable {C : Type*} [DecidableEq C]

/-- Each selected subset is counted once for every element outside it. -/
theorem sum_erase_powersetCard (S : Finset C) (k : ℕ) (H : Finset C → ℝ) :
    (∑ c ∈ S, ∑ A ∈ (S.erase c).powersetCard k, H A) =
      (↑(S.card - k) : ℝ) * ∑ A ∈ S.powersetCard k, H A := by
  classical
  calc
    _ = ∑ c ∈ S, ∑ A ∈ S.powersetCard k, if c ∉ A then H A else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← Finset.sum_filter]
      congr 1
      ext A
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_erase]
      tauto
    _ = ∑ A ∈ S.powersetCard k, ∑ c ∈ S, if c ∉ A then H A else 0 :=
      Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA
      rw [← Finset.sum_filter, Finset.filter_notMem_eq_sdiff, Finset.sum_const,
        Finset.card_sdiff_of_subset hsub, hcard, nsmul_eq_mul]

/-- The constant obtained by iterating the one-color entropy bounds, with the
terminal average expressed as a sum over the `n.choose 2` remaining pairs.
The value for palettes with fewer than two colors is set to zero. -/
@[expose] noncomputable def localizationConstant (K : ℕ → ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then (∏ i ∈ Finset.Icc 3 n, (i : ℝ) * K i) / (n.choose 2 : ℝ) else 0

/-- The remaining-pair normalization in the form used in Theorem 1.5. -/
theorem localizationConstant_eq (K : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    localizationConstant K n =
      2 / ((n : ℝ) * ((n : ℝ) - 1)) * ∏ i ∈ Finset.Icc 3 n, (i : ℝ) * K i := by
  rw [localizationConstant, ite_eq_left hn, Nat.cast_choose_two, div_div_eq_mul_div,
    div_mul_eq_mul_div]
  ring

private theorem chordal_localization_prod (n : ℕ) (hn : 2 ≤ n) :
    (∏ i ∈ Finset.Icc 3 n, (i : ℝ) / ((i : ℝ) - 2)) = (n.choose 2 : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.Icc_eq_empty (by decide : ¬ (3 : ℕ) ≤ 2)]
  | succ n hn ih =>
    have hi : Finset.Icc 3 (n + 1) = insert (n + 1) (Finset.Icc 3 n) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn' : 2 ≤ n + 1 := by omega
    have hpos : 0 < (n + 1 - 2 : ℕ) := by omega
    have hcast : (0 : ℝ) < (n + 1 - 2 : ℕ) := by exact_mod_cast hpos
    have hden : ((n + 1 - 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - 2 := by
      rw [Nat.cast_sub hn', Nat.cast_ofNat]
    rw [hi, Finset.prod_insert (by simp [Finset.mem_Icc]), ih, ← hden,
      div_mul_eq_mul_div, div_eq_iff hcast.ne']
    exact_mod_cast (mul_comm _ _).trans (Nat.choose_mul_succ_eq n 2)

/-- The local-to-global product telescopes to one for the chordal ACSE constants. -/
theorem chordal_localizationConstant (n : ℕ) (hn : 2 ≤ n) :
    localizationConstant (fun i ↦ 1 / ((i : ℝ) - 2)) n = 1 := by
  rw [localizationConstant, ite_eq_left hn]
  have hterm (i : ℕ) : (i : ℝ) * (1 / ((i : ℝ) - 2)) = (i : ℝ) / ((i : ℝ) - 2) := by
    rw [← mul_div_assoc, mul_one]
  simp only [hterm, chordal_localization_prod n hn]
  exact div_self (by exact_mod_cast (Nat.choose_pos hn).ne')

private theorem localizationConstant_succ (K : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    K (n + 1) * localizationConstant K n * (↑(n + 1 - 2) : ℝ) =
      localizationConstant K (n + 1) := by
  have hc : (n.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  have hc' : ((n + 1).choose 2 : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ n + 1)).ne'
  have hcount :
      (n.choose 2 : ℝ) * (↑(n + 1) : ℝ) =
        ((n + 1).choose 2 : ℝ) * (↑(n + 1 - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq n 2
  have hinterval : Finset.Icc 3 (n + 1) = insert (n + 1) (Finset.Icc 3 n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 3 n := by simp [Finset.mem_Icc]
  have hn' : 2 ≤ n + 1 := by omega
  simp only [localizationConstant, ite_eq_left hn, ite_eq_left hn', hinterval,
    Finset.prod_insert hnot]
  field_simp
  linear_combination (K (n + 1) * (∏ i ∈ Finset.Icc 3 n, (i : ℝ) * K i)) * (-hcount)

/-- Iterating the one-color inequality yields the remaining-pair bound used
in the proof of Theorem 1.5. This statement isolates the counting and
iteration from the identification of the conditional coloring laws. -/
theorem remaining_pair_bound (H : Finset C → ℝ) (K : ℕ → ℝ)
    (hK : ∀ n, 3 ≤ n → 0 ≤ K n)
    (hstep : ∀ S : Finset C, 3 ≤ S.card → H S ≤ K S.card * ∑ c ∈ S, H (S.erase c))
    (S : Finset C) (hS : 2 ≤ S.card) :
    H S ≤ localizationConstant K S.card * ∑ A ∈ S.powersetCard 2, H A := by
  by_cases htwo : S.card = 2
  · have hp : S.powersetCard 2 = {S} := htwo ▸ Finset.powersetCard_self S
    simp [htwo, hp, localizationConstant]
  · let n := S.card - 1
    have hn : 2 ≤ n := by omega
    have hcard : S.card = n + 1 := by omega
    have hthree : 3 ≤ S.card := by omega
    have herase (c : C) (hc : c ∈ S) : (S.erase c).card = n :=
      Finset.card_erase_of_mem hc
    have hlt (c : C) (hc : c ∈ S) : (S.erase c).card < S.card := by
      rw [herase c hc, hcard]
      omega
    calc
      H S ≤ K S.card * ∑ c ∈ S, H (S.erase c) := hstep S hthree
      _ ≤ K S.card * ∑ c ∈ S, localizationConstant K n *
          ∑ A ∈ (S.erase c).powersetCard 2, H A := by
        apply mul_le_mul_of_nonneg_left _ (hK _ hthree)
        apply Finset.sum_le_sum
        intro c hc
        have hchild : 2 ≤ (S.erase c).card := (herase c hc).symm ▸ hn
        have ih := remaining_pair_bound H K hK hstep (S.erase c) hchild
        simpa only [herase c hc] using ih
      _ = localizationConstant K S.card * ∑ A ∈ S.powersetCard 2, H A := by
        rw [← Finset.mul_sum, sum_erase_powersetCard, ← mul_assoc, ← mul_assoc, hcard,
          localizationConstant_succ K n hn]
termination_by S.card
decreasing_by exact hlt _ ‹_›

end

end Papers.arxiv_2607_10119
