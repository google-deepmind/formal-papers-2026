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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import PaperLib.Analysis.Convex.Maclaurin

/-! # Uniform sampling of scopes without replacement -/

namespace Papers.arxiv_2611_05981

public section

open Finset

/-- Lemma 2.5. The sum divided by the number of possible scopes is the expectation
of the product for a uniform sample of size `d`. The empty sample has product one. -/
theorem samplingWithoutReplacement {N d : ℕ} (_hN : 0 < N) (hd : d ≤ N)
    (a : Fin N → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ I ∈ powersetCard d univ, ∏ i ∈ I, a i) / (N.choose d : ℝ) ≤
      ((∑ i, a i) / N) ^ d := by
  obtain _ | d := d
  · simp
  · have hu : (univ : Finset (Fin N)).card = N := card_fin N
    simpa only [esymmSum_def, hu] using
      univ.esymmSum_div_choose_le_avg_pow (Nat.succ_pos d) (hd.trans hu.ge)
        (fun i _ ↦ ha i)

/-- The overlap estimate used in the pair bound in Appendix A. The probability that the
entire scope lies in an agreement set `A` is at most the with-replacement probability. -/
theorem scopeInAgreementSet {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (A : Finset (Fin n)) :
    (A.card.choose k : ℝ) / n.choose k ≤ ((A.card : ℝ) / n) ^ k := by
  let a : Fin n → ℝ := fun i ↦ if i ∈ A then 1 else 0
  have ha : ∀ i, 0 ≤ a i := by intro i; unfold a; split <;> simp
  have hsum : ∑ i, a i = (A.card : ℝ) := by
    unfold a
    rw [sum_ite_mem]
    simp
  have hprod (I : Finset (Fin n)) : ∏ i ∈ I, a i = if I ⊆ A then 1 else 0 := by
    split
    · exact prod_eq_one fun i hi ↦ ite_eq_left (‹I ⊆ A› hi)
    · obtain ⟨i, hi, hA⟩ := not_subset.mp ‹¬ I ⊆ A›
      exact prod_eq_zero hi (ite_eq_right hA)
  have hfilter : (powersetCard k (univ : Finset (Fin n))).filter (· ⊆ A) =
      powersetCard k A := by
    ext I
    simp [mem_powersetCard, and_comm]
  have h := samplingWithoutReplacement hn hk a ha
  simp only [hprod, hsum, ← sum_filter, hfilter, sum_const, card_powersetCard, nsmul_eq_mul,
    mul_one] at h
  exact h

end

end Papers.arxiv_2611_05981
