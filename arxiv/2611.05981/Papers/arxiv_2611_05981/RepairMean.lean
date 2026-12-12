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

public import Papers.arxiv_2611_05981.RepairPacking
public import Papers.arxiv_2611_05981.ForcingDriftSize

/-!
# The scalar forcing-tree recurrence at the density of Lemma 7.4
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

open Finset

noncomputable section

variable {n m k : ℕ} {F : Formula n m} {I : Finset (Fin m)} {x : Assignment n}
  {W : Finset (Fin n)}

open Filter Augmentation ConnectEvents Spread Connectivity ForcingDrift

/-- Mean number of clauses forcing a given variable in the signed Poisson draw. -/
@[expose] def forcingMean (n k m : ℕ) : ℝ := (m : ℝ) / n * k / 2 ^ k

theorem repairDensity_eq (hk : 2 ≤ k) : repairDensity k = 2 ^ k / (k : ℝ) * mean k := by
  rw [repairDensity, ite_eq_left hk, mean, base, eps, ← mul_div_assoc]

theorem forcingMean_mem (hk : Large k) (hm : (m : ℝ) / n ≤ repairDensity k) :
    forcingMean n k m ∈ Set.Icc (0 : ℝ) (mean k) := by
  have hp := hk.kpos
  unfold forcingMean
  rw [repairDensity_eq hk.hk] at hm
  refine ⟨by positivity, ?_⟩
  field_simp at hm ⊢
  linarith only [hm]

theorem capacity (hk : Large k) (hn : 0 < n) (hm : (m : ℝ) / n ≤ repairDensity k) :
    m ≤ 2 ^ k * n := by
  have hp := hk.kpos
  have hμ : mean k ≤ k := by
    nlinarith only [hk.mean_le, hk.hlk, hk.hl]
  have h : (m : ℝ) / n ≤ 2 ^ k := by
    rw [repairDensity_eq hk.hk] at hm
    refine hm.trans ((mul_le_mul_of_nonneg_left hμ (by positivity)).trans ?_)
    rw [div_mul_cancel₀ _ hp.ne']
  exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp h

private theorem radius (hk : Large k) {r : ℕ} (hr : (r : ℝ) ≤ 26 * Real.log k) :
    3 * (r + 3) ≤ ⌈Real.log k ^ 6⌉₊ := by
  have hl : 1 ≤ Real.log k := by linarith only [hk.hl]
  have h : ((3 * (r + 3) : ℕ) : ℝ) ≤ Real.log k ^ 6 := by
    push_cast
    refine le_trans ?_ (pow_le_pow_right₀ hl (by decide : 2 ≤ 6))
    nlinarith only [hr, hk.hl]
  exact_mod_cast h.trans (Nat.le_ceil _)

/-- Choose a single depth that gives the desired tree estimate and fits inside
the cutoff for the sensitivity and concentration arguments. -/
theorem eventual_depth :
    ∀ᶠ k : ℕ in atTop, ∀ n m : ℕ, (m : ℝ) / n ≤ repairDensity k →
      let μ := forcingMean n k m
      ∃ r : ℕ, 3 * (r + 3) ≤ ⌈Real.log k ^ 6⌉₊ ∧ (r : ℝ) ≤ 26 * Real.log k ∧
        15 / 16 ≤ prob k μ r * (1 - weight k μ r / Real.log k ^ 6) := by
  filter_upwards [eventually_large, eventual_recurrence] with k hk hr
  intro n m hm
  obtain ⟨r, hd, _, _, hs⟩ := hr _ (forcingMean_mem hk hm)
  exact ⟨r, radius hk hd, hd, hs⟩

/-- Reduction of the full repair probability bound to the packing estimate alone. -/
theorem eventual_repair_of_packing :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → PackingBound hkn m →
      ∀ (z : Assignment n) (t D : ℕ) (η : ℝ), poissonMass (clauseWeight hkn)
        (repairFailureRate t (repairScale k) (regularSet n k D (repairScale k) η) (rule k) z) m ≤
          Real.exp (-(repairScale k ^ 8) * n) := by
  filter_upwards [eventually_large, eventual_repair_of_trees, eventually_ge_atTop 320]
    with k hk ht hk'
  filter_upwards [ht, eventually_gt_atTop 0] with n h hn
  intro hkn m hm hp z
  exact h hkn m hm (capacity hk hn hm) z (hp.trees hk' z)

end

end

end Papers.arxiv_2611_05981.LocalRepair
