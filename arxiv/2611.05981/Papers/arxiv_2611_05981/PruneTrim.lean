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

public import Papers.arxiv_2611_05981.PruneSubtree

/-!
# Comparing the full ball with a reindexed active subformula
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- The retained occurrence set may be indexed in a different order.
All its clauses are active. Every active clause incident to a retained
interior vertex must be present. The tree tests refer to the same root. -/
structure Trim (F : Formula n m) (I : Finset (Fin m)) (G : Formula n l)
    (J : Finset (Fin l)) (o : Fin n) (H : ℕ) (x : Assignment n) : Prop where
  full : ForestAt F I o H
  small : ForestAt G J o H
  valid : Satisfies F I x
  source : ∀ e ∈ J, ∃ j ∈ I, F j = G e
  sparse : ∀ e ∈ J, (sat (G e) x).card ≤ 2
  keep : ∀ j ∈ I, ∀ v ∈ (F j).vars, ∀ r < H, v ∈ near G J o r →
    (sat (F j) x).card ≤ 2 → ∃ e ∈ J, F j = G e

namespace Trim

variable (h : Trim F I G J o H x)
include h

theorem sat_small : Satisfies G J x := by
  intro e he
  obtain ⟨j, hj, he'⟩ := h.source e he
  rw [← he']
  exact h.valid j hj

theorem near_sub (r : ℕ) : near G J o r ⊆ near F I o r := by
  induction r with
  | zero => simp [near, variableBall]
  | succ r ih =>
    intro u hu
    by_cases he : u = o
    · exact he ▸ root_mem_ball _ _ _
    obtain ⟨v, hv, e, he', hve, hue⟩ := near_last hu he
    obtain ⟨j, hj, hfg⟩ := h.source e he'
    rw [← hfg] at hve hue
    exact near_step (ih hv) hj hve hue

/-- A retained child clause cannot be the incoming clause of its parent
in the original tree. That incoming clause is already represented in
the retained path from the root. -/
theorem branch_full (hr : r < H) (hv : v ∈ layer G J o r) (hv' : v ∈ layer F I o r)
    (he : e ∈ branches G J o r v) (hj : j ∈ I) (hfg : F j = G e) :
    j ∈ branches F I o r v := by
  have hvj : v ∈ (F j).vars := by rw [hfg]; exact (branch_mem he).2
  refine first_branch h.full hr (layer_near hv') hj hvj ?_
  intro s hs w hw hwj
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨u, hu, e', he', hvu⟩ := incoming h.small (by omega) hv
    obtain ⟨hei, hue⟩ := branch_mem he'
    obtain ⟨a, ha, hag⟩ := h.source e' hei
    obtain ⟨hne, hve⟩ := mem_erase.mp hvu
    rw [← hag] at hue hve
    have hu' := h.near_sub r (layer_near hu)
    have heq := parent_unique h.full (by omega) hv' hj hvj
      (near_mono (Nat.le_of_lt_succ hs) hw) hwj ha hve hu' hue
    rw [← heq, hfg] at hue
    exact hne (branch_other he hue (near_mono (Nat.le_succ _) (layer_near hu))).symm

/-- Distances of retained vertices do not change. -/
theorem layer_full (hr : r ≤ H) (hv : v ∈ layer G J o r) : v ∈ layer F I o r := by
  induction r generalizing v with
  | zero => simpa only [layer] using hv
  | succ r ih =>
    obtain ⟨u, hu, e, he, hv'⟩ := incoming h.small hr hv
    obtain ⟨j, hj, heq⟩ := h.source e (branch_mem he).1
    have hu' := ih (by omega) hu
    exact child_layer hu' (h.branch_full hr hu hu' he hj heq) (by rw [heq]; exact hv')

theorem layer_small (hv : v ∈ layer F I o r) (hl : v ∈ near G J o H) :
    v ∈ layer G J o r := by
  obtain ⟨s, hs, hv'⟩ := near_layer hl
  exact layer_unique hv (h.layer_full hs hv') ▸ hv'

theorem branch_small (hr : r < H) (hv : v ∈ layer G J o r)
    (hj : j ∈ branches F I o r v) (hc : (sat (F j) x).card ≤ 2) :
    ∃ e ∈ branches G J o r v, F j = G e := by
  obtain ⟨hi, hjv⟩ := branch_mem hj
  obtain ⟨e, he, heq⟩ := h.keep j hi v hjv r hr (layer_near hv) hc
  refine ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, heq ▸ hjv⟩, ?_⟩, heq⟩
  rw [← heq]
  exact disjoint_of_subset_right (h.near_sub r) (mem_filter.mp hj).2

end Trim

end

end

end Papers.arxiv_2611_05981.Reveal
