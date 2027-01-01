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

public import Papers.arxiv_2611_05981.ExploreStep
public import Papers.arxiv_2611_05981.RepairLocalLimit

/-!
# One-root comparison for the complete forcing tree
-/

namespace Papers.arxiv_2611_05981.LocalRepair

public section

noncomputable section

open Finset Augmentation ForwardForcing

open Filter ConnectEvents Connectivity ForcingDrift

variable {n k m b r : ℕ} {hkn : k ≤ n} {z : Assignment n}
  {v : Fin n} {ε : ℝ} {T : Trial}

/-- Test the size cutoff on the branching trial. On success, the selected
subtree lies in the required neighborhood of the original draw. -/
theorem small_of_sim (h : Simulates hkn m z ∅ ∅ T (rootW r z v) b ε) :
    smallMass T (Real.log k ^ 6) ≤ risk hkn m (treeExists r z v) + ε := by
  classical
  let p : Option ℕ → ℝ := fun x ↦ if small (Real.log k ^ 6) x then 1 else 0
  have hp (x) : p x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold p
    split <;> simp
  have ht : testMean T p = smallMass T (Real.log k ^ 6) := by
    simp [testMean, p, smallMass, mul_ite]
  have hc : Continues hkn m z ∅ ∅ (fun _ ↦ True) (treeExists r z v) (rootW r z v) b p := by
    intro x U D _ _ _ hx
    unfold p
    split
    · rename_i hs
      obtain ⟨s, he, hl⟩ := hs
      rw [mul_one]
      apply risk_mono
      intro S hS
      obtain ⟨F, hr, hF, _, hsize, hd⟩ := (hx S hS).2 s he
      refine ⟨hS, ?_⟩
      rw [← hr]
      exact treeExists_of_levels F hF ((Nat.cast_le.mpr hsize).trans hl) hd
    · rw [mul_zero]
      exact row_risk_nonneg _ _ _
  have hs := h _ _ _ (by intro _ _ _ _ _; simp) hp hc
  rw [row_risk_univ, one_mul, ht] at hs
  simpa only [true_and] using sub_le_iff_le_add.mp hs

/-- Uniformity over bounded depths and means, all roots and assignments. -/
theorem eventual_small_comparison (hk : 2 ≤ k) (M : ℝ) (R : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ R, ∀ (hkn : k ≤ n) (m : ℕ), forcingMean n k m ≤ M →
      ∀ (z : Assignment n) (v : Fin n), smallMass (tree k (forcingMean n k m) r)
        (Real.log k ^ 6) ≤ risk hkn m (treeExists r z v) + ε := by
  refine (eventually_all_finite (Set.finite_Iic R)).2 ?_
  intro r _
  obtain ⟨_, ht⟩ := eventual_explore hk M r he
  filter_upwards [ht 0] with n hn
  intro hkn m hm z v
  exact small_of_sim (hn hkn m hm z ∅ ∅ (by simp) v (by simp))

/-- The fixed-root estimate used for Lemma 3.3, including the finite
Poisson draw and all depths needed for the repair argument. -/
theorem eventual_forward_comparison :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (hkn : k ≤ n) (m : ℕ),
      (m : ℝ) / n ≤ repairDensity k → ForwardComparison hkn m := by
  filter_upwards [eventually_large] with k hk
  filter_upwards [eventual_small_comparison hk.hk (mean k) ⌈26 * Real.log k⌉₊
    (show (0 : ℝ) < 1 / 32 by norm_num)] with n hn
  intro hkn m hm r hr
  exact hn r (by exact_mod_cast hr.trans (Nat.le_ceil _)) hkn m (forcingMean_mem hk hm).2

end

end

end Papers.arxiv_2611_05981.LocalRepair
