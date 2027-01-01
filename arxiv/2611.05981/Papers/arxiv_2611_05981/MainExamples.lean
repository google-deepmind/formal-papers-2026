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

public import Papers.arxiv_2611_05981.DensityExamples
public import Papers.arxiv_2611_05981.ConnectivityUniform
public import Papers.arxiv_2611_05981.CoreTransition
public import Papers.arxiv_2611_05981.ShatterTheorem
public import Papers.arxiv_2611_05981.ReconstructionOnset

/-!
# Simultaneous nondegenerate instances of the headline conclusions
-/

namespace Papers.arxiv_2611_05981.Instances

public section

noncomputable section

open Real Filter Finset ForcingDrift Reconstruction
open scoped Topology

variable {n k m : ℕ}

open scoped Classical in
theorem joint_draw (h : k ≤ n) (hn : 2 < n) (P Q : FormulaDraw n k m → Prop)
    (hp : 1 - 1 / (n : ℝ) ≤ ∑ d with P d, drawMass h d)
    (hq : 1 - 1 / (n : ℝ) ≤ ∑ d with Q d, drawMass h d) :
    ∃ d, P d ∧ Q d := by
  classical
  by_contra! hf
  have hd : Disjoint (univ.filter P) (univ.filter Q) :=
    disjoint_left.mpr fun d hp' hq' ↦ hf d (mem_filter.mp hp').2 (mem_filter.mp hq').2
  have hu := sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.filter P ∪ univ.filter Q))
    (f := drawMass h) (fun d _ _ ↦ (drawMass_pos h d).le)
  rw [sum_union hd, sum_drawMass] at hu
  have hn' : 2 < (n : ℝ) := by exact_mod_cast hn
  have hi : 1 / (n : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hn'
  linarith

theorem large_count (hk : Large k) (hn : 0 < n) (hu : line k 16 ≤ countDensity k) :
    n < ⌊line k 16 * n⌋₊ := by
  have ht : 1 < CoreLaw.threshold k 8 := by
    unfold CoreLaw.threshold base
    linarith only [hk.hl, hk.hb, (errors hk).1.1, hk.eps_pos]
  have he : 1 < CoreLaw.rigidityDensity k :=
    lt_of_lt_of_le ht (le_mul_of_one_le_left (by linarith) (scale_one hk))
  have hm := he.trans_le (rounded hk hn hu).1
  rw [lt_div_iff₀ (by positivity), one_mul] at hm
  exact_mod_cast hm

theorem active_energy (hk : Large k) (hn : k ^ 60 ≤ n) :
    1 ≤ Witness.energyCap k n := by
  have := hk.kpos
  refine Nat.le_floor ?_
  rw [Nat.cast_one, one_le_div (by positivity)]
  exact_mod_cast hn
/-- For every large width, the lower and upper experiments have opposite
reconstruction outcomes. At every large size there is a single draw at density
one witnessing both local and global connectivity, and another at the rounded
higher density witnessing both rigidity and shattering with positive cutoffs. -/
theorem main_instances :
    ∀ᶠ k : ℕ in atTop, R k 1 = 0 ∧ 0 < R k (line k 16) ∧
      ∃ ζ : ℝ, 0 < ζ ∧ ∃ p : Time.Program, ∀ᶠ n : ℕ in atTop,
        ∃ (hn : 0 < n) (hk : k ≤ n), n < ⌊line k 16 * n⌋₊ ∧
          1 ≤ ⌊Shatter.step k * n⌋₊ ∧ 1 ≤ Witness.energyCap k n ∧
          (∃ (L : ℕ) (d : FormulaDraw n k n),
            Typical (drawFormula d) (Time.shortRate hn hk L d) L ∧ RepairRAM.Both p d) ∧
          ∃ d : FormulaDraw n k ⌊line k 16 * n⌋₊, CoreLaw.Rigid d ∧
            Shattered (drawFormula d) ⌊Shatter.step k * n⌋₊ (Witness.energyCap k n)
              (exp (-ζ * n)) := by
  classical
  obtain ⟨_, _, _, _, hu⟩ := Connectivity.uniform_connectivity
  filter_upwards [eventually_large, lower, line_range 16, hu, CoreLaw.transition,
    Shatter.shattering, non_reconstruction, reconstruction (show (0 : ℝ) < 16 by norm_num)]
    with k hk hl ht hu hc hs hn hr
  obtain ⟨_, _, _, p, _, _, hc⟩ := hc
  obtain ⟨_, ζ, hz, hs⟩ := hs
  obtain ⟨_, hu⟩ := hu
  refine ⟨(hn 1 zero_le_one hl.1).2, (hr _ le_rfl ht.2).2.1, ζ, hz, p, ?_⟩
  filter_upwards [hu, hc, hs, eventually_gt_atTop 2, Shatter.step_active hk,
    eventually_ge_atTop (k ^ 60)] with n hu hc hs hn ha hb
  obtain ⟨hn', h, hu⟩ := hu
  obtain ⟨_, _, _, hc⟩ := hc
  obtain ⟨_, hs⟩ := hs
  have he : (n : ℝ) / n = 1 := div_self (by positivity)
  obtain ⟨L, _, hL⟩ := hu n (he.le.trans hl.1)
  rw [Shatter.step_eq hk] at ha
  refine ⟨hn', h, large_count hk hn' ht.2, ha, active_energy hk hb,
    ⟨L, joint_draw h hn _ _ hL ((hc n).1 (he.le.trans hl.2)).2⟩, ?_⟩
  obtain ⟨h₁, h₂⟩ := rounded hk hn' ht.2
  exact joint_draw h hn _ _ ((hc _).2 h₁ h₂) (hs _ _ (upper hk).2 ht.2 rfl)

end

end

end Papers.arxiv_2611_05981.Instances
