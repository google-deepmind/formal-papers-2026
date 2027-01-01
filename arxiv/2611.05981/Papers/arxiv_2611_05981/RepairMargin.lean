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

public import Papers.arxiv_2611_05981.RepairFull

/-!
# Exponential margin for changing the Poisson mean in Lemma 7.4
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Real Finset Filter Augmentation ConnectEvents Spread Escape Connectivity
open scoped NNReal

theorem repair_margin :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → ∀ (z : Assignment n) (t D : ℕ) (η : ℝ),
      poissonMass (clauseWeight hkn)
        (repairFailureRate t (repairScale k) (regularSet n k D (repairScale k) η)
          (rule k) z) m ≤ 4 * exp (-10 * repairScale k ^ 8 * n) := by
  classical
  filter_upwards [eventual_sizeBounds, eventual_forcing, eventual_signed_links,
    eventual_packing, eventual_blocked_of_stable, ForcingDrift.eventually_large,
    eventually_ge_atTop 320] with k hs hf hl hp ha hk hk'
  filter_upwards [hs, hf, hl, hp] with n hb hf' hl' hp'
  intro hkn m hm z t D η
  have hm' := capacity hk hb.hn hm
  have hn := (hp' hkn m hm).trees hk' z
  have he := ha n hkn m hm' z (unavailable z) (unavailable_stable z)
  refine (failure_le hkn m t D η hb z (covers_trees _ z)).trans ?_
  refine le_trans (add_le_add (risk_union hkn m _ _) le_rfl) ?_
  rw [show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num, add_mul, add_mul, one_mul]
  refine add_le_add (add_le_add hn ?_) (add_le_add ?_ ?_)
  · unfold excessBlocked
    rw [risk_eq]
    exact he
  · unfold excessForcing
    rw [risk_eq]
    exact hf' hkn m hm z
  rw [risk_eq]
  apply hl' hkn m hm' z
  intro j d h
  obtain ⟨U, hu, hu', hv⟩ := h
  exact ⟨U, hu, hu', by rwa [link_sum_bag] at hv⟩

theorem round_below {n : ℕ} {M : ℝ} (hn : 0 < n) (hl : 1 ≤ (n : ℝ) * M)
    {a : ℝ≥0} (ha : (a : ℝ) / n ≤ M) :
    ∃ m : ℕ, 1 ≤ (m : ℝ) ∧ (m : ℝ) / n ≤ M ∧ |(a : ℝ) - m| ≤ 1 := by
  let m := max 1 ⌊(a : ℝ)⌋₊
  have he : (m : ℝ) = max 1 (⌊(a : ℝ)⌋₊ : ℝ) := by simp [m]
  have ht := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp ha
  have hp := Nat.floor_le a.coe_nonneg
  refine ⟨m, ?_, (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_, ?_⟩
  · rw [he]
    exact le_max_left ..
  · rw [he]
    exact max_le (by rwa [mul_comm]) (hp.trans ht)
  rw [abs_le, he]
  constructor
  · rw [le_sub_comm]
    exact max_le (by linarith only [a.coe_nonneg]) (by linarith only [hp])
  linarith only [Nat.lt_floor_add_one (a : ℝ), le_max_right (1 : ℝ) (⌊(a : ℝ)⌋₊ : ℝ)]

theorem round_mean {k n : ℕ} (hn : 0 < n) (hl : 1 ≤ (n : ℝ) * repairDensity k)
    {a : ℝ≥0} (ha : (a : ℝ) / n ≤ repairDensity k) :
    ∃ m : ℕ, 1 ≤ (m : ℝ) ∧ (m : ℝ) / n ≤ repairDensity k ∧ |(a : ℝ) - m| ≤ 1 :=
  round_below hn hl ha

end

end

end Papers.arxiv_2611_05981.LocalRepair
