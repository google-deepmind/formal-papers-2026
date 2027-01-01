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

public import Papers.arxiv_2611_05981.ExcessEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform bound on excessive incidences at a typical solution
-/

namespace Papers.arxiv_2611_05981.Excess

public section

noncomputable section

open Finset Real Obstruction Augmentation

open LocalRepair Filter

variable {n k m t : ℕ} {d : FormulaDraw n k m} {x : Assignment n}
  {K I J : Finset (Fin m)} {U : Finset (Fin n)} {v : Fin n}
  {F : Formula n m} {A B S : Finset (Fin n)} {a z : ℝ} {c : Clause n} {j : ℕ}

/-- All witnesses on a given number of variables. -/
@[expose] def atSize (j : ℕ) (d : FormulaDraw n k m) (x : Assignment n) :=
  ∃ U ∈ powersetCard j univ, denseOn U (threshold k) d x

/-- The obstruction required in the exploration argument of Section 5. -/
@[expose] def unsafeSet (k : ℕ) (F : Formula n m) (x : Assignment n) :=
  ∃ U : Finset (Fin n), (U.card : ℝ) ≤ sizeLimit n k ∧ Dense (threshold k) U F x

theorem fixed_set (hk : Scale k) (hn : Range n k) (h : k ≤ n)
    (hd : (m : ℝ) / n ≤ repairDensity k) (hj : 0 < j) (hl : (j : ℝ) ≤ sizeLimit n k)
    (he : U.card = j) :
    mass h (denseOn (m := m) U (threshold k)) ≤
      2 ^ j * exp (2 * j) / (boost n k j ^ (j - 1) * sqrt n ^ threshold k) := by
  subst j
  obtain ⟨hz, ha, ht⟩ := hn.weights hk hj hl
  have hp := zero_lt_one.trans_le hz
  have hb := hp.trans_le ha
  rw [le_div_iff₀' (by positivity)]
  refine (dense_markov h hn.pos U (threshold k) m hz ha ht).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_monotone ?_) (by positivity)
  rw [increment, mul_add, two_mul (U.card : ℝ)]
  exact add_le_add (boost_cost hk hn.pos hj hd)
    (hn.plain_cost hk (capacity hk.toLarge hn.pos hd) hl)

theorem atSize_le (hk : Scale k) (hn : Range n k) (h : k ≤ n)
    (hd : (m : ℝ) / n ≤ repairDensity k) (hj : 0 < j) (hl : (j : ℝ) ≤ sizeLimit n k) :
    mass h (atSize (m := m) j) ≤ 1 / (n : ℝ) ^ 6 := by
  refine le_trans (any_bound h (powersetCard j univ)
    (fun U ↦ denseOn (m := m) U (threshold k)) (fun _ hu ↦
      fixed_set hk hn h hd hj hl (mem_powersetCard.mp hu).2)) ?_
  have hp := hn.pos
  have hb : 0 < boost n k j := by have := hk.kpos; unfold boost; positivity
  rw [card_powersetCard, card_fin, ← mul_div_assoc, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (weighted_choices hk hj n) (by positivity)) ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [← mul_assoc]; exact count_absorb hk hp hl)
    (by positivity)

theorem unsafe_mass (hk : Scale k) (hn : Range n k) (h : k ≤ n)
    (hd : (m : ℝ) / n ≤ repairDensity k) :
    mass h (fun (d : FormulaDraw n k m) x ↦ unsafeSet k (drawFormula d) x) ≤ 1 / (n : ℝ) ^ 5 := by
  let L := (Icc 1 n).filter fun j : ℕ ↦ (j : ℝ) ≤ sizeLimit n k
  refine le_trans (mass_union h L atSize ?_) ?_
  · rintro d x ⟨U, hl, hp⟩
    have hc : U.card ≤ n := by simpa using card_le_univ U
    exact ⟨U.card, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, hc⟩, hl⟩, U,
      mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, hp⟩
  · have ht : L.card ≤ n := (card_le_card (filter_subset _ _)).trans
      (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    have hp := hn.pos
    refine le_trans (sum_le_card_nsmul L _ (1 / (n : ℝ) ^ 6) ?_) ?_
    · intro j hj
      exact atSize_le hk hn h hd (mem_Icc.mp (mem_filter.mp hj).1).1 (mem_filter.mp hj).2
    · rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)).trans_eq
        (by field_simp)

/-- The exceptional mass in the looseness argument is at most n⁻⁵. -/
theorem eventual_unsafe :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k →
      mass h (fun (d : FormulaDraw n k m) x ↦ unsafeSet k (drawFormula d) x) ≤ 1 / (n : ℝ) ^ 5 := by
  filter_upwards [eventual_scale] with k hk
  filter_upwards [eventual_range k] with n hn
  exact fun h _ hd ↦ unsafe_mass hk hn h hd

end

end

end Papers.arxiv_2611_05981.Excess
