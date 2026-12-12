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

public import Papers.arxiv_2611_05981.RepairThin
public import Papers.arxiv_2611_05981.RepairAvoid

/-!
# The tree-packing estimate of Lemma 3.3 suffices for the repair guarantee
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open Filter Augmentation ConnectEvents Spread Connectivity

/-- Probability bound of Lemma 3.3 at its original scale, before set avoidance. -/
@[expose] def PackingBound (hkn : k ≤ n) (m : ℕ) : Prop :=
  ∀ z : Assignment n, risk hkn m (fun S ↦ ¬TreePacking z S) ≤
    Real.exp (-(n : ℝ) / (32 * (k : ℝ) ^ (8 * ⌈Real.log k ^ 6⌉₊)))

private theorem scales (hk : 320 ≤ k) :
    repairScale k ≤ 1 / (16 * (k : ℝ) ^ (2 * ⌈Real.log k ^ 6⌉₊)) ∧
    10 * repairScale k ^ 8 ≤ 1 / (32 * (k : ℝ) ^ (8 * ⌈Real.log k ^ 6⌉₊)) := by
  have h : (320 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) < k := by linarith only [h]
  have hs := Nat.ceil_pos.mpr (pow_pos (Real.log_pos h1) 6)
  rw [repairScale, ite_eq_left (show 2 ≤ k by omega), inv_pow, ← pow_mul,
    ← one_div, ← one_div]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right (show (16 : ℝ) ≤ k by linarith) (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1.le (by omega)
  · rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, ← mul_assoc, show (10 : ℝ) * 32 = 320 by norm_num]
    refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ h1.le (by omega)

theorem risk_mono {hkn : k ≤ n} {E G : Multiset (RandomClause n k) → Prop}
    (h : ∀ S, E S → G S) : risk hkn m E ≤ risk hkn m G := by
  classical
  rw [risk_eq, risk_eq]
  simpa using poisson_union (fun c ↦ (clauseWeight_pos hkn c).le) (sum_clauseWeight hkn)
    m (univ : Finset Unit) (fun _ ↦ G) E (fun S he ↦ ⟨(), mem_univ _, h S he⟩)

theorem PackingBound.trees {hkn : k ≤ n} (h : PackingBound hkn m) (hk : 320 ≤ k)
    (z : Assignment n) :
    risk hkn m (scarceTrees (repairScale k) z) ≤ Real.exp (-10 * repairScale k ^ 8 * n) := by
  obtain ⟨hb, he⟩ := scales hk
  refine le_trans ?_ ((h z).trans (Real.exp_monotone ?_))
  · apply risk_mono
    rintro S ⟨B, hB, ha⟩ hp
    refine ha.not_ge (hp.avoid B (hB.trans ?_))
    rw [div_eq_mul_inv, mul_comm (n : ℝ), ← one_div]
    exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)
  · rw [neg_div, div_eq_mul_one_div, mul_comm (n : ℝ), neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n))

end

end

end Papers.arxiv_2611_05981.LocalRepair
