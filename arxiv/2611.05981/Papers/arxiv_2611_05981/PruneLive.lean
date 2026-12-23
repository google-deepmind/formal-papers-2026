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

public import Papers.arxiv_2611_05981.PruneTrim

/-!
# Retained descendants and clauses leaving the retained ball
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

namespace Trim

variable (h : Trim F I G J o H x)
include h

theorem below_sub (ht : r + t ≤ H) (hv : v ∈ layer G J o r) :
    below G J o t r v ⊆ below F I o t r v := by
  induction t generalizing r v with
  | zero => simp only [below, Subset.rfl]
  | succ t ih =>
    intro w hw
    rcases mem_below_step.mp hw with he | ⟨e, he, u, hu, hw'⟩
    · exact mem_below_step.mpr (.inl he)
    obtain ⟨j, hj, heq⟩ := h.source e (branch_mem he).1
    have hv' := h.layer_full (by omega) hv
    exact mem_below_step.mpr (.inr ⟨j, h.branch_full (by omega) hv hv' he hj heq, u,
      by rw [heq]; exact hu, ih (by omega) (child_layer hv he hu) hw'⟩)

/-- If a descendant survived pruning, its entire ancestral path survived.
The two copies of the ancestor agree by uniqueness in the full ball. -/
theorem below_live (ht : r + t ≤ H) (hv : v ∈ layer F I o r) (hw : w ∈ below F I o t r v)
    (hl : w ∈ near G J o H) :
    v ∈ layer G J o r ∧ w ∈ below G J o t r v := by
  obtain ⟨s, hs, hs', hw'⟩ := below_level hv hw
  obtain ⟨u, hu, hwu⟩ := below_cover h.small (h.layer_small hw' hl) (hs'.trans ht) hs hs'
  obtain rfl := below_unique h.full ht hv (h.layer_full (by omega) hu) hw (h.below_sub ht hu hwu)
  exact ⟨hu, hwu⟩

theorem interior_live (hv : v ∈ near F I o s) (hl : v ∈ near G J o H) :
    v ∈ near G J o s := by
  obtain ⟨_, hr, hv'⟩ := near_layer hv
  exact near_mono hr (layer_near (h.layer_small hv' hl))

private theorem cut_live (hc : 3 ≤ (sat (F j) x).card) (hr : r ≤ H)
    (hw : w ∈ near G J o r) (v : Fin n) :
    (cutGraph F I o H v j).Reachable (.inl w) (.inl o) := by
  induction r generalizing w with
  | zero =>
    rw [near, variableBall, mem_singleton] at hw
    exact hw ▸ SimpleGraph.Reachable.refl _
  | succ r ih =>
    by_cases ho : w = o
    · exact ho ▸ SimpleGraph.Reachable.refl _
    obtain ⟨u, hu, e, he, hue, hwe⟩ := near_last hw ho
    obtain ⟨a, ha, heq⟩ := h.source e he
    have hne : a ≠ j := by
      intro h'
      subst a
      rw [heq] at hc
      have := h.sparse e he
      omega
    rw [← heq] at hue hwe
    have ha' := edge_in_ball hr (h.near_sub r hu) ha hue
    exact ((keep_edge (ha' hwe) (.inr hne)).reachable.trans
      (keep_edge (ha' hue) (.inr hne)).symm.reachable).trans (ih (by omega) hu)

/-- A deleted clause with three true literals cannot contain two vertices
of the retained ball. Otherwise the two retained paths would bypass a bridge. -/
theorem rich_unique (hr : r < H) (hv : v ∈ near G J o r) (hj : j ∈ I)
    (hvj : v ∈ (F j).vars) (hc : 3 ≤ (sat (F j) x).card)
    (hwj : w ∈ (F j).vars) (hl : w ∈ near G J o H) : v = w := by
  have he := edge_in_ball hr (h.near_sub r hv) hj hvj
  exact cut_unique h.full (he hvj) (he hwj) (h.cut_live hc hr.le hv v)
    (h.cut_live hc le_rfl hl v)

theorem rich_dead (ht : r + 1 + t ≤ H) (hv : v ∈ layer G J o r)
    (hj : j ∈ branches F I o r v) (hc : 3 ≤ (sat (F j) x).card)
    (hw : w ∈ children F I o t r v j) : w ∉ near G J o H := by
  intro hl
  obtain ⟨u, hu, hw'⟩ := mem_biUnion.mp hw
  have hv' := h.layer_full (by omega) hv
  have hu' := (h.below_live ht (child_layer hv' hj hu) hw' hl).1
  obtain ⟨hi, hjv⟩ := branch_mem hj
  obtain ⟨hne, huj⟩ := mem_erase.mp hu
  exact hne (h.rich_unique (by omega : r < H) (layer_near hv) hi hjv hc huj
    (near_mono (by omega) (layer_near hu'))).symm

end Trim

end

end

end Papers.arxiv_2611_05981.Reveal
