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

public import Papers.arxiv_2611_05981.RepairIndependentRisk
public import Papers.arxiv_2611_05981.RepairIndependentLaw
import Mathlib.Tactic.Linarith

/-!
# Small sets for an independent superformula, Lemma 7.11
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Independent

public section

noncomputable section

open Finset Filter Augmentation Connectivity ConnectEvents Spread

variable {n k m j : ℕ} {z : Assignment n} {ρ : ℝ}

open SoftField Neighborhood
open scoped NNReal

/-- Product of the two independent ordered Poisson draws in Lemma 7.11.
Their means are given by `planted_total` and `ordinary_total`. -/
@[expose] def joint (h : k ≤ n) (a : ℝ≥0) (z : Assignment n)
    (x : Cloud (RandomClause n k) × Cloud (RandomClause n k)) :=
  weight (planted h a z) x.1 * weight (ordinary h a) x.2

theorem joint_prob (hk : 0 < k) (h : k ≤ n) (a : ℝ≥0) (z : Assignment n) :
    Prob (joint h a z) := by
  have hp := cloud_prob (planted_pos hk h a z) (hasSum_fintype _).summable
  have hq := cloud_prob (ordinary_pos h a) (hasSum_fintype _).summable
  refine ⟨fun x ↦ mul_nonneg (hp.pos x.1) (hq.pos x.2), ?_⟩
  have ht := hp.total.mul hq.total
    (summable_mul_of_summable_norm hp.total.summable.norm hq.total.summable.norm)
  rw [one_mul] at ht
  exact ht

open scoped Classical in
theorem joint_failure (hk : 0 < k) (h : k ≤ n) (a : ℝ≥0) (z : Assignment n) :
    taggedRisk h a z = avg (joint h a z) (fun x ↦
      if ¬Good z (repairScale k) (bag x.1.2) (bag x.2.2) then 1 else 0) := by
  let f (p : Multiset (RandomClause n k) × Multiset (RandomClause n k)) :=
    if ¬Good z (repairScale k) p.1 p.2 then (1 : ℝ) else 0
  have hf : Pay f := by intro p; unfold f; split <;> simp
  simpa only [taggedRisk, f, sources, avg, joint] using product_law hk h a z hf.probe

open scoped Classical in
theorem joint_complement (hk : 0 < k) (h : k ≤ n) (a : ℝ≥0) (z : Assignment n) :
    avg (joint h a z) (fun x ↦
      if Good z (repairScale k) (bag x.1.2) (bag x.2.2) then 1 else 0) +
        taggedRisk h a z = 1 := by
  rw [joint_failure hk]
  have hp := joint_prob hk h a z
  let E (x : Cloud (RandomClause n k) × Cloud (RandomClause n k)) :=
    Good z (repairScale k) (bag x.1.2) (bag x.2.2)
  have hg : Pay (fun x ↦ if E x then (1 : ℝ) else 0) := by
    intro x
    by_cases hx : E x <;> simp [hx]
  have hb : Pay (fun x ↦ if ¬E x then (1 : ℝ) else 0) := by
    intro x
    by_cases hx : E x <;> simp [hx]
  refine ((hp.summable hg).hasSum.add (hp.summable hb).hasSum).unique ?_
  exact hp.total.congr_fun fun x ↦ by by_cases hx : E x <;> simp [hx]

open scoped Classical in
/-- Lemma 7.11. One event controls all three counts simultaneously for every
intermediate formula, for every allowed set, and with all clause repetitions.
Both size thresholds are uniform in the mean and the fixed assignment. -/
theorem small_sets :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (a : ℝ≥0),
      (a : ℝ) / n ≤ repairDensity k → ∀ z : Assignment n,
      1 - Real.exp (-(repairScale k ^ 8) * n) ≤
        avg (joint h a z) (fun x ↦
          if Good z (repairScale k) (bag x.1.2) (bag x.2.2) then 1 else 0) := by
  filter_upwards [real_estimate, eventually_gt_atTop 0] with k he hk
  filter_upwards [he] with n hn h a ha z
  linarith only [joint_complement hk h a z, hn h a ha z]

end

end

end Papers.arxiv_2611_05981.LocalRepair.Independent
