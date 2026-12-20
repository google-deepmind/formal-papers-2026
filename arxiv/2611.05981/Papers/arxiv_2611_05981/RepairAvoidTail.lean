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

public import Papers.arxiv_2611_05981.RepairAvoidTrees
public import Papers.arxiv_2611_05981.RepairPacking
public import Papers.arxiv_2611_05981.EscapeTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of roots admitting small complete trees

Only one-true clauses enter the local test of Lemma 3.3. The padded
Poisson law at intensity `k² + 1` per variable preserves these clauses,
so the bounded differences estimate applies uniformly in the original
clause count. We keep a factor of four in the exponent for changing the Poisson mean.
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset Filter Augmentation ConnectEvents Spread Escape ProbabilityTheory
open scoped NNReal

variable {n k s r : ℕ}

private theorem insertion_bound (hk : 2 ≤ k) (hr : 3 * (r + 3) ≤ ⌈Real.log k ^ 6⌉₊) :
    ((2 * k * ballBound k (k ^ 4) (r + 1) : ℕ) : ℝ) ≤
      (k : ℝ) ^ (3 * ⌈Real.log k ^ 6⌉₊) := by
  have h : 2 * k * ballBound k (k ^ 4) (r + 1) ≤ k ^ (3 * ⌈Real.log k ^ 6⌉₊) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ hk) (packing_ball hk hr)).trans ?_
    rw [← sq, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast h

private theorem packing_rate (hk : 4096 ≤ k) (hs : 2 ≤ s) :
    ∀ᶠ n : ℕ in atTop, 3 * Real.exp (-((1 / 8) ^ 2 * n) /
        (128 * ((k : ℝ) ^ 2 + 1 + 1) * ((k : ℝ) ^ (3 * s)) ^ 2)) ≤
      Real.exp (-(n : ℝ) / (8 * (k : ℝ) ^ (8 * s))) := by
  have hk' : (4096 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ k := by linarith only [hk']
  have h2 : 2048 * ((k : ℝ) ^ 2 + 1 + 1) ≤ (k : ℝ) ^ (2 * s) := by
    refine le_trans ?_ (pow_le_pow_right₀ h1 (show 3 ≤ 2 * s by omega))
    have hh : (2 : ℝ) ≤ (k : ℝ) ^ 2 :=
      (by linarith only [hk'] : (2 : ℝ) ≤ k).trans (le_self_pow₀ h1 (by decide))
    linarith only [hh, mul_le_mul_of_nonneg_right hk' (sq_nonneg (k : ℝ))]
  have he : 128 * ((k : ℝ) ^ 2 + 1 + 1) * ((k : ℝ) ^ (3 * s)) ^ 2 ≤
      (1 / 8) ^ 2 * (4 * (k : ℝ) ^ (8 * s)) := by
    rw [← pow_mul, show 8 * s = 2 * s + 3 * s * 2 by omega, pow_add]
    linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (k : ℝ) ^ (3 * s * 2) by positivity)]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (Real.log 3 * (8 * (k : ℝ) ^ (8 * s)))] with n hn
  have hl : Real.log 3 ≤ (n : ℝ) / (8 * (k : ℝ) ^ (8 * s)) :=
    (le_div_iff₀ (by positivity)).mpr hn
  have hr : 2 * ((n : ℝ) / (8 * (k : ℝ) ^ (8 * s))) ≤ ((1 / 8) ^ 2 * n) /
      (128 * ((k : ℝ) ^ 2 + 1 + 1) * ((k : ℝ) ^ (3 * s)) ^ 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_add]
  apply Real.exp_monotone
  rw [neg_div, neg_div]
  linarith only [hl, hr]

/-- The mean estimate for the good roots implies the high-probability
packing bound, hence also simultaneous set avoidance. -/
theorem eventual_packing_margin :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m r : ℕ),
      m ≤ 2 ^ k * n → 3 * (r + 3) ≤ ⌈Real.log k ^ 6⌉₊ →
      (∀ z, 7 * (n : ℝ) / 8 ≤ poissonMass (clauseWeight hkn) (treeTotal r z) m) →
        ∀ z : Assignment n, risk hkn m (fun S ↦ ¬TreePacking z S) ≤
          Real.exp (-(n : ℝ) / (8 * (k : ℝ) ^ (8 * ⌈Real.log k ^ 6⌉₊))) := by
  filter_upwards [eventually_ge_atTop 4096,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with k hk hl
  change 2 ≤ Real.log k at hl
  have hs : 2 ≤ ⌈Real.log k ^ 6⌉₊ := by
    have h0 := Nat.le_ceil (Real.log k ^ 6)
    have h1 := pow_le_pow_left₀ (by norm_num) hl 6
    have h2 : (2 : ℝ) ≤ ⌈Real.log k ^ 6⌉₊ := by linarith only [h0, h1]
    exact_mod_cast h2
  let ν : ℝ≥0 := (k : ℝ≥0) ^ 2 + 1
  let L := (k : ℝ) ^ (3 * ⌈Real.log k ^ 6⌉₊)
  have hL : 1 ≤ L := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
  have hpad := padded_tail ν hL (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  filter_upwards [hpad, packing_rate hk hs, eventually_ge_atTop 1] with n ht hrate hn
  intro hkn m r hm hr hμ z
  let b := 3 * (n : ℝ) / 4
  refine le_trans (risk_mono (G := fun S ↦ treeTotal r z S < b) (fun _ h ↦
    lt_of_not_ge (fun he ↦ h (TreePacking.of_score (by omega) hr he)))) ?_
  rw [risk_eq]
  obtain ⟨v, hv, hv', he⟩ := active_weights hn hkn hm z
  have he' : ∀ c, active z c → ((m : ℝ≥0) : ℝ) * clauseWeight hkn c =
      ((ν * n : ℝ≥0) : ℝ) * v c := by
    simpa only [ν, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_pow,
      NNReal.coe_one] using he
  have hw := fun c ↦ (clauseWeight_pos hkn c).le
  have hw' := sum_clauseWeight hkn
  have hp := pad_bounded hn hw hw' hv hv' he' (treeTotal_mem r z)
    (fun S c ↦ (treeTotal_insert r z S c).1)
  have hmean : b + 1 / 8 * n ≤ ∑' j, (poissonMeasure (ν * n)).real {j} *
      fixedMass v (treeTotal r z) j := by
    rw [← hp]
    refine le_trans ?_ (hμ z)
    unfold b
    exact le_of_eq (by ring)
  have htail := ht v hv hv' (treeTotal r z) (treeTotal_mem r z)
    (fun S c ↦ (treeTotal_insert r z S c).2.trans (insertion_bound (by omega) hr)) b hmean
  have htest := poisson_pad (F := fun S ↦ if treeTotal r z S < b then 1 else 0)
    hw hw' hv hv' he' (fun S ↦ by split <;> simp)
    (fun S c hc ↦ by rw [(treeTotal_insert r z S c).1 hc])
  refine htest.le.trans (htail.trans ?_)
  simpa only [ν, L, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_one] using hrate

theorem eventual_packing_of_mean :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m r : ℕ),
      m ≤ 2 ^ k * n → 3 * (r + 3) ≤ ⌈Real.log k ^ 6⌉₊ →
      (∀ z, 7 * (n : ℝ) / 8 ≤ poissonMass (clauseWeight hkn) (treeTotal r z) m) →
        PackingBound hkn m := by
  filter_upwards [eventual_packing_margin, eventually_gt_atTop 0] with k h hk
  filter_upwards [h] with n ht
  intro hkn m r hm hr hμ z
  refine (ht hkn m r hm hr hμ z).trans (Real.exp_monotone ?_)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end

end Papers.arxiv_2611_05981.LocalRepair
