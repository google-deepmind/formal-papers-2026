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

public import Papers.arxiv_2611_05981.PoissonComparison
import Papers.arxiv_2611_05981.ExceptionTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2611_05981.Sampling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A single omitted clause in Lemma 7.7(ii)

Fix the initial and terminal assignments. On each scope there is exactly one
sign pattern falsified at the start. An exceptional omitted clause must contain
a subset of size `k - 1` wholly outside the disagreement set. Counting all such
subsets gives the union bound without imposing an ordering on the scope.
-/

namespace Papers.arxiv_2611_05981

public section

open Finset

variable {n k m : ℕ} {ρ : ℝ}

/-- The sole clause on scope `s` that is false at `z`. -/
@[expose] def omittedClause (z : Assignment n) (s : Scope n k) : RandomClause n k :=
  ⟨s, forbiddenSigns s z⟩

/-- The true variables of the omitted clause are precisely the changed ones
in the scope. -/
theorem sat_omittedClause (z x : Assignment n) (s : Scope n k) :
    sat (drawClause (omittedClause z s)) x = s.val ∩ delta z x := by
  ext v
  by_cases hv : v ∈ s.val
  · simp [omittedClause, drawClause, forbiddenSigns, hv, Bool.eq_not_iff, ne_comm]
  · simp [omittedClause, drawClause, hv]

private theorem scope_count (hk : 1 ≤ k) (D : Finset (Fin n)) :
    #{s ∈ powersetCard k univ | (s ∩ D).card ≤ 1} ≤
      Dᶜ.card.choose (k - 1) * (n - (k - 1)) := by
  let extend (A : Finset (Fin n)) := (powersetCard k univ).filter (A ⊆ ·)
  have hsub : (powersetCard k univ).filter (fun s ↦ (s ∩ D).card ≤ 1) ⊆
      (powersetCard (k - 1) Dᶜ).biUnion extend := by
    intro s hs
    obtain ⟨hs, hcard⟩ := mem_filter.mp hs
    have hsize := (mem_powersetCard.mp hs).2
    have hdiff := card_sdiff_add_card_inter s D
    obtain ⟨A, ha, hA⟩ := exists_subset_card_eq (show k - 1 ≤ (s \ D).card by omega)
    refine mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨?_, hA⟩, mem_filter.mpr
      ⟨hs, ha.trans sdiff_subset⟩⟩
    exact fun _ h ↦ mem_compl.mpr (mem_sdiff.mp (ha h)).2
  refine (card_le_card hsub).trans ?_
  rw [← card_powersetCard]
  refine card_biUnion_le_card_mul _ _ _ fun A ha ↦ ?_
  have hA := (mem_powersetCard.mp ha).2
  unfold extend
  rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by omega), card_fin, hA,
    show k - (k - 1) = 1 by omega, Nat.choose_one_right]

noncomputable section

/-- Probability over a uniform scope, conditional on the clause being false at `z`. -/
@[expose] def exceptionalScopeProb (k : ℕ) (z x : Assignment n) : ℝ :=
  (∑ s : Scope n k, if (sat (drawClause (omittedClause z s)) x).card ≤ 1
    then (1 : ℝ) else 0) / Fintype.card (Scope n k)

/-- Lemma 7.7(ii). Each possible set of `k - 1` agreeing variables has
`n - (k - 1)` extensions. After normalization this costs a factor of `k`. -/
theorem exceptionalScope_bound (hk : 1 ≤ k) (hkn : k ≤ n) (z x : Assignment n) :
    exceptionalScopeProb k z x ≤ k * (1 - (hammingDist z x : ℝ) / n) ^ (k - 1) := by
  let D := delta z x
  have hn : 0 < n := hk.trans hkn
  have hsmall : k - 1 ≤ n := by omega
  have hden : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hden' : (0 : ℝ) < n.choose (k - 1) := Nat.cast_pos.mpr (Nat.choose_pos hsmall)
  have hcard : (Dᶜ.card : ℝ) / n = 1 - (hammingDist z x : ℝ) / n := by
    have h := card_compl_add_card D
    rw [Fintype.card_fin, show D.card = hammingDist z x from card_delta _ _] at h
    have h' : (Dᶜ.card : ℝ) + hammingDist z x = n := by exact_mod_cast h
    field_simp
    linarith
  have hchoose : (n.choose (k - 1) : ℝ) * (↑(n - (k - 1)) : ℝ) = n.choose k * (k : ℝ) := by
    have h := (Nat.choose_succ_right_eq n (k - 1)).symm
    rw [Nat.sub_add_cancel hk] at h
    exact_mod_cast h
  rw [← hcard]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scopeInAgreementSet hn hsmall Dᶜ)
    (Nat.cast_nonneg k))
  simp only [exceptionalScopeProb, sat_omittedClause, card_scope]
  rw [sum_coe_sort _ (fun s ↦ if (s ∩ D).card ≤ 1 then (1 : ℝ) else 0), sum_boole]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (scope_count hk D)) hden.le).trans_eq ?_
  rw [Nat.cast_mul]
  field_simp
  linear_combination (↑(Dᶜ.card.choose (k - 1)) : ℝ) * hchoose

/-- The exponential version of the single-clause estimate. -/
theorem exceptionalScope_exp (hk : 1 ≤ k) (hkn : k ≤ n) (z x : Assignment n) :
    exceptionalScopeProb k z x ≤ k * Real.exp (-((k : ℝ) - 1) * hammingDist z x / n) := by
  have hn : 0 < n := hk.trans hkn
  have hdist : hammingDist z x ≤ n := by
    rw [← card_delta]
    simpa using card_le_univ (delta z x)
  have hq : 0 ≤ 1 - (hammingDist z x : ℝ) / n :=
    sub_nonneg.mpr (div_le_one_of_le₀ (Nat.cast_le.mpr hdist) (by positivity))
  refine (exceptionalScope_bound hk hkn z x).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
  refine (pow_le_pow_left₀ hq (show 1 - (hammingDist z x : ℝ) / n ≤
    Real.exp (-(hammingDist z x : ℝ) / n) by
      simpa only [sub_eq_add_neg, neg_div, add_comm] using
        Real.add_one_le_exp (-(hammingDist z x : ℝ) / n)) _).trans_eq ?_
  rw [← Real.exp_nat_mul, Nat.cast_sub hk, Nat.cast_one]
  congr 1
  ring

/-- For any test on a signed clause, conditioning on falsity reduces the sum to
one term per scope. This identity involves no independence assumption on the test. -/
theorem sum_falsified (z : Assignment n) (f : RandomClause n k → ℝ) :
    (∑ c with ¬(sat (drawClause c) z).Nonempty, f c) =
      ∑ s : Scope n k, f (omittedClause z s) := by
  rw [sum_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [sat_drawClause_iff, not_not, Ne, Fintype.sum_ite_eq', omittedClause]

/-- Exactly one sign pattern per scope contributes to the conditioning event. -/
theorem card_falsified (k : ℕ) (z : Assignment n) :
    #{c : RandomClause n k | ¬(sat (drawClause c) z).Nonempty} = n.choose k := by
  have h := sum_falsified (k := k) z (fun _ ↦ 1)
  simp only [sum_const, card_univ, card_scope, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- The scope average equals the finite conditional probability for a uniformly
signed random clause. The conditioning count is positive for `k ≤ n`. -/
theorem exceptionalScope_conditional (k : ℕ) (z x : Assignment n) :
    (∑ c : RandomClause n k with ¬(sat (drawClause c) z).Nonempty,
      if (sat (drawClause c) x).card ≤ 1 then (1 : ℝ) else 0) /
      #{c : RandomClause n k | ¬(sat (drawClause c) z).Nonempty} =
        exceptionalScopeProb k z x := by
  rw [sum_falsified, card_falsified, exceptionalScopeProb, card_scope]

/-- Probability of a clause being both omitted at `z` and exceptional at `x`
in one unconditioned uniform signed draw. -/
@[expose] def exceptionalClauseMass (k : ℕ) (z x : Assignment n) : ℝ :=
  (∑ c : RandomClause n k, if ¬(sat (drawClause c) z).Nonempty ∧
    (sat (drawClause c) x).card ≤ 1 then (1 : ℝ) else 0) / Fintype.card (RandomClause n k)

theorem exceptionalClauseMass_eq (k : ℕ) (z x : Assignment n) :
    exceptionalClauseMass k z x = ((2 : ℝ) ^ k)⁻¹ * exceptionalScopeProb k z x := by
  rw [exceptionalClauseMass, ← exceptionalScope_conditional, sum_filter, card_randomClause,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, card_falsified]
  simp only [ite_and, div_eq_mul_inv, mul_inv]
  ring

/-- The Hamming-distance threshold from Lemma 7.7(ii) makes the exponential factor
at most the prescribed power of the repair scale. -/
theorem exceptionalScope_far (hk : 1 ≤ k) (hkn : k ≤ n) (hρ : 0 < ρ)
    {z x : Assignment n} (hd : 8 * Real.log (1 / ρ) * n / k ≤ hammingDist z x) :
    exceptionalScopeProb k z x ≤ k * ρ ^ (8 * (1 - 1 / (k : ℝ))) := by
  have hn : 0 < n := hk.trans hkn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (exceptionalScope_exp hk hkn z x).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
  rw [Real.rpow_def_of_pos hρ, Real.exp_le_exp]
  calc
    _ = -((k : ℝ) - 1) / n * hammingDist z x := by ring
    _ ≤ -((k : ℝ) - 1) / n * (8 * Real.log (1 / ρ) * n / k) :=
      mul_le_mul_of_nonpos_left hd (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sub_nonneg.mpr hk')) (by positivity))
    _ = _ := by
      rw [one_div ρ, Real.log_inv]
      field_simp

open Augmentation

/-- The same single-clause event in the weighted sum used by Poisson thinning. -/
theorem exceptionalClause_weight_eq (hkn : k ≤ n) (z x : Assignment n) :
    (∑ c : RandomClause n k, if ¬(sat (drawClause c) z).Nonempty ∧
      (sat (drawClause c) x).card ≤ 1 then clauseWeight hkn c else 0) =
      exceptionalClauseMass k z x := by
  have hw (c : RandomClause n k) :
      clauseWeight hkn c = (Fintype.card (RandomClause n k) : ℝ)⁻¹ := by
    simpa [drawMass, Fintype.card_fun] using prod_clauseWeight hkn (fun _ : Fin 1 ↦ c)
  simp only [exceptionalClauseMass, div_eq_mul_inv, sum_mul, ite_mul, zero_mul, one_mul, hw]

/-- Joint mass of omission and exception for an arbitrary pair of assignments. -/
theorem exceptionalClause_weight (hk : 1 ≤ k) (hkn : k ≤ n) (z x : Assignment n) :
    (∑ c : RandomClause n k, if ¬(sat (drawClause c) z).Nonempty ∧
      (sat (drawClause c) x).card ≤ 1 then clauseWeight hkn c else 0) ≤
      ((2 : ℝ) ^ k)⁻¹ * (k * Real.exp (-((k : ℝ) - 1) * hammingDist z x / n)) := by
  rw [exceptionalClause_weight_eq, exceptionalClauseMass_eq]
  exact mul_le_mul_of_nonneg_left (exceptionalScope_exp hk hkn z x) (by positivity)

/-- The weighted intensity bound after the walk reaches the required distance. -/
theorem exceptionalClause_weight_mean (hk : 4 ≤ k) (hkn : k ≤ n) (hm : m ≤ 2 ^ k * n)
    (hρ : 0 < ρ) (hsmall : k * ρ ≤ 1) {z x : Assignment n}
    (hd : 8 * Real.log (1 / ρ) * n / k ≤ hammingDist z x) :
    m * (∑ c : RandomClause n k, if ¬(sat (drawClause c) z).Nonempty ∧
      (sat (drawClause c) x).card ≤ 1 then clauseWeight hkn c else 0) ≤ ρ ^ 5 * n := by
  have hdist : hammingDist z x ≤ n := by
    rw [← card_delta]
    simpa using card_le_univ (delta z x)
  have hkρ : ρ ≤ 1 / (k : ℝ) := (le_div_iff₀' (by positivity)).mpr hsmall
  rw [exceptionalClause_weight_eq, exceptionalClauseMass_eq, ← mul_assoc]
  refine le_trans ?_ (exception_mean hk hρ hkρ hm hd hdist)
  rw [mul_assoc _ (k : ℝ)]
  exact mul_le_mul_of_nonneg_left (exceptionalScope_bound (by omega) hkn z x) (by positivity)

end

end

end Papers.arxiv_2611_05981
