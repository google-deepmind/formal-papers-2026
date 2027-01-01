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

public import Papers.arxiv_2611_05981.RepairIndependentMarginal
public import Papers.arxiv_2611_05981.RepairIndependentCover
public import Papers.arxiv_2611_05981.RepairIndependentUnion
public import Papers.arxiv_2611_05981.RepairReal

/-!
# Simultaneous small-set bounds under the tagged law
-/

namespace Papers.arxiv_2611_05981.LocalRepair.Independent

public section

noncomputable section

open Finset Filter Augmentation Connectivity ConnectEvents Spread

variable {n k m j : ℕ} {z : Assignment n} {ρ : ℝ}

open ForcingDrift
open scoped NNReal

theorem capacity_two (hk : Large k) (hn : 0 < n) (hm : (m : ℝ) / n ≤ repairDensity k) :
    m + m ≤ 2 ^ k * n := by
  have hμ : mean k + mean k ≤ k := by
    nlinarith only [hk.mean_le, hk.hlk, hk.hl]
  rw [repairDensity_eq hk.hk] at hm
  have hh : (↑(m + m : ℕ) : ℝ) / n ≤ 2 ^ k := by
    rw [Nat.cast_add, add_div]
    refine (add_le_add hm hm).trans ?_
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left hμ (by positivity)).trans_eq (div_mul_cancel₀ _ hk.kpos.ne')
  exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hh

theorem tagged_estimate :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → ∀ z : Assignment n,
      cost h m (fault (repairScale k) z) ≤ 4 * Real.exp (-10 * repairScale k ^ 8 * n) := by
  classical
  filter_upwards [eventual_packing, eventual_forcing, eventual_signed_links, eventual_blocked,
    eventually_large, eventually_ge_atTop 320] with k hp hf hl hb hk hk'
  filter_upwards [hp, hf, hl, eventually_gt_atTop 0] with n hp' hf' hl' hn h m hm z
  have hcap := capacity_two hk hn hm
  have ht := (hp' h m hm).trees hk' z
  have hd := hb n h m hcap z
  have hforce : risk h m (excessForcing (repairScale k) z) ≤
      Real.exp (-10 * repairScale k ^ 8 * n) := by
    unfold excessForcing
    rw [risk_eq]
    exact hf' h m hm z
  have hlink : risk h (m + m) (excessLinks (repairScale k) z) ≤
      Real.exp (-10 * repairScale k ^ 8 * n) := by
    rw [risk_eq]
    apply hl' h (m + m) hcap z
    rintro j d ⟨U, hu, hu', hv⟩
    exact ⟨U, hu, hu', by rwa [link_sum_bag] at hv⟩
  rw [← first_cost] at ht hforce
  rw [← plain_cost h m] at hlink
  have h₁ := (cost_union h m _ _).trans (add_le_add hforce hlink)
  have h₂ := (cost_union h m _ _).trans (add_le_add hd h₁)
  exact ((cost_union h m _ _).trans (add_le_add ht h₂)).trans (by linarith)

open scoped Classical in
/-- The probability of at least one violation in an allowed intermediate formula. -/
@[expose] def taggedRisk (h : k ≤ n) (a : ℝ≥0) (z : Assignment n) :=
  Neighborhood.avg (PoissonSupport.atom (a + a)) (fixedMass (prob h) (fun S ↦
    if ¬Good z (repairScale k) (accept z (first S)) (extra S) then 1 else 0))

theorem real_estimate :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (h : k ≤ n) (a : ℝ≥0),
      (a : ℝ) / n ≤ repairDensity k → ∀ z : Assignment n,
      taggedRisk h a z ≤ Real.exp (-(repairScale k ^ 8) * n) := by
  classical
  filter_upwards [eventual_rounding, tagged_estimate] with k hr ht
  filter_upwards [hr, ht] with n hn hu h a ha z
  unfold taggedRisk
  refine double_mean hn.1 hn.2.1 hn.2.2 ha (prob_pos h) (prob_total h)
    (fun _ ↦ by split <;> simp) ?_
  intro m hm
  refine le_trans ?_ (hu h m hm z)
  let E := fun S : Multiset (Tagged n k) ↦ ¬Good z (repairScale k) (accept z (first S)) (extra S)
  have he : ∀ S, E S → fault (repairScale k) z S := fun _ hv ↦
    Classical.byContradiction fun hh ↦ hv (good_of_no_fault hh)
  have hm' := cost_mono (h := h) (m := m) he
  rw [cost_eq h m E] at hm'
  exact hm'

end

end

end Papers.arxiv_2611_05981.LocalRepair.Independent
