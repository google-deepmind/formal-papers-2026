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

public import Papers.arxiv_2611_05981.SupportTilt
public import Papers.arxiv_2611_05981.RepairFull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding the mean while preserving the failure exponent for forcing trees
-/

namespace Papers.arxiv_2611_05981.PoissonSupport

public section

noncomputable section

open Real Finset MeasureTheory ProbabilityTheory SoftField
open scoped NNReal ENNReal

open LocalRepair Augmentation Neighborhood Connectivity Filter
open ForcingDrift

variable {n k m : ℕ}

/-- Failure of the packing at a fixed assignment. -/
@[expose] def bad (k : ℕ) (z : Assignment n) : Multiset (RandomClause n k) → ℝ :=
  hit (fun S ↦ ¬TreePacking z S)

theorem bad_pay (k : ℕ) (z : Assignment n) : Pay (bad k z) := by
  intro S
  unfold bad hit
  split <;> simp

/-- The exponent in the stated failure bound. -/
@[expose] def price (n k : ℕ) := (n : ℝ) / (32 * (k : ℝ) ^ (8 * ⌈log k ^ 6⌉₊))

theorem eventual_integer :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → ∀ z : Assignment n,
        poissonMass (clauseWeight h) (bad k z) m ≤ exp (-(4 * price n k)) := by
  filter_upwards [eventually_large, eventual_depth, eventual_root_risk, eventual_packing_margin,
    eventual_forward_comparison] with k hk hd hr hp hf
  filter_upwards [hr, hp, hf, eventually_gt_atTop 0] with n hr' hp' hf' hn
  intro h m hm z
  obtain ⟨r, hs, hl, hc⟩ := hd n m hm
  have hμ (x : Assignment n) :
      7 * (n : ℝ) / 8 ≤ poissonMass (clauseWeight h) (treeTotal r x) m := by
    refine mean_of_root h m r x ?_ (hr' h m r hm hl x)
    intro v
    have ht := ForwardForcing.tree_bound k (forcingMean_mem hk hm).1 r (pow_pos hk.lpos 6)
    linarith only [hc.trans (ht.trans (hf' h m hm r hl x v))]
  refine (hp' h m r (capacity hk hn hm) hs hμ z).trans_eq ?_
  congr 1
  unfold price
  ring

theorem exists_integer (hk : ForcingDrift.Large k) (hn : 0 < n) (hl : 1 ≤ (n : ℝ) * repairDensity k)
    (a : ℝ≥0) (ha : (a : ℝ) ≤ ForcingDrift.mean k) :
    ∃ m : ℕ, 1 ≤ (m : ℝ) ∧ (m : ℝ) / n ≤ repairDensity k ∧
      |(fullMean n k a : ℝ) - m| ≤ 1 := by
  let t : ℝ := fullMean n k a
  have ht : t ≤ n * repairDensity k := by
    rw [repairDensity_eq hk.hk, ← mul_assoc]
    unfold t fullMean
    push_cast
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hp : 0 ≤ t := NNReal.coe_nonneg _
  let m := max 1 ⌊t⌋₊
  have he : (m : ℝ) = max 1 (⌊t⌋₊ : ℝ) := by simp [m]
  refine ⟨m, ?_, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_, ?_⟩
  · rw [he]
    exact le_max_left ..
  · rw [he, mul_comm]
    exact max_le hl ((Nat.floor_le hp).trans ht)
  · rw [abs_le, he]
    change -1 ≤ t - _ ∧ t - _ ≤ 1
    constructor
    · rw [le_sub_comm]
      exact max_le (by linarith) (by linarith [Nat.floor_le hp])
    · have hh : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith [le_max_right (1 : ℝ) (⌊t⌋₊ : ℝ)]

theorem eventual_fractional :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (a : ℝ≥0),
      (a : ℝ) ≤ ForcingDrift.mean k → ∀ z : Assignment n,
        avg (atom (fullMean n k a)) (fixedMass (clauseWeight h) (bad k z)) ≤
          exp (-price n k) := by
  filter_upwards [eventual_integer, eventually_large] with k hi hk
  have hd : 0 < repairDensity k := by
    rw [repairDensity_eq hk.hk]
    exact mul_pos (div_pos (by positivity) hk.kpos) hk.mean_pos
  have hp := hk.kpos
  filter_upwards [hi, eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / repairDensity k),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (32 * (k : ℝ) ^ (8 * ⌈log k ^ 6⌉₊))]
    with n hi' hn hl hs
  intro h a ha z
  obtain ⟨m, hm, hm', he⟩ := exists_integer hk hn ((div_le_iff₀ hd).mp hl) a ha
  have ht : 1 ≤ price n k := (le_div_iff₀ (by positivity)).mpr (by rwa [one_mul])
  refine tilt (b := m) (by simpa using hm) (by simpa using he) ht ?_ (hi' h m hm' z)
  exact fixedMass_mem (fun c ↦ (clauseWeight_pos h c).le) (sum_clauseWeight h) (bad_pay k z)

end

end

end Papers.arxiv_2611_05981.PoissonSupport
