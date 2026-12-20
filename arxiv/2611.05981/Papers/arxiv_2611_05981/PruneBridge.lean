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

public import Papers.arxiv_2611_05981.PruneLayer

/-!
# Uniqueness of parents in an acyclic factor ball
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

open SimpleGraph

/-- Incidence graph of the indexed factor ball, including isolated vertices. -/
abbrev ballGraph (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (H : ℕ) :=
  (restrictedFactorGraph F (factorBall F I H o).2 (near F I o H)).leviGraph

/-- Connectivity after cutting one incidence, with all other edges intact. -/
abbrev cutGraph (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (H : ℕ) (v : Fin n) (j : Fin m) :=
  (ballGraph F I o H).deleteEdges {s(.inl v, .inr j)}

theorem edge_in_ball (hr : r < H) (hv : v ∈ near F I o r) (hi : j ∈ I)
    (hvj : v ∈ (F j).vars) ⦃q : Fin n⦄ (hu : q ∈ (F j).vars) :
    (ballGraph F I o H).Adj (.inl q) (.inr j) := by
  cases H with
  | zero => omega
  | succ H =>
    exact restrictedFactorGraph_adj.mpr ⟨mem_biUnion.mpr
      ⟨v, near_mono (Nat.le_of_lt_succ hr) hv, mem_filter.mpr ⟨hi, hvj⟩⟩, hu,
      near_mono hr (near_step hv hi hvj hu)⟩

theorem keep_edge (h : (ballGraph F I o H).Adj (.inl u) (.inr a))
    (hne : u ≠ v ∨ a ≠ j) : (cutGraph F I o H v j).Adj (.inl u) (.inr a) := by
  refine deleteEdges_adj.mpr ⟨h, ?_⟩
  rcases hne with hne | hne <;> simp [hne]

/-- All paths built in the first r rounds can avoid an incidence of a
clause that touches none of the first r layers. -/
theorem near_cut (hr : r ≤ H) (hu : u ∈ near F I o r)
    (hn : ∀ s < r, ∀ w ∈ near F I o s, w ∉ (F j).vars) (v : Fin n) :
    (cutGraph F I o H v j).Reachable (.inl u) (.inl o) := by
  induction r generalizing u with
  | zero =>
    rw [near, variableBall, mem_singleton] at hu
    exact hu ▸ Reachable.refl _
  | succ r ih =>
    by_cases h : u = o
    · exact h ▸ Reachable.refl _
    obtain ⟨w, hw, a, ha, hw', hu'⟩ := near_last hu h
    have ne : a ≠ j := fun he ↦ hn r (by omega) w hw (he ▸ hw')
    have hh := edge_in_ball (H := H) (by omega) hw ha hw'
    exact ((keep_edge (hh hu') (.inr ne)).reachable.trans
      (keep_edge (hh hw') (.inr ne)).symm.reachable).trans
      (ih (by omega) hw fun s hs ↦ hn s (by omega))

theorem cut_unique (ha : ForestAt F I o H)
    (hv : (ballGraph F I o H).Adj (.inl v) (.inr j))
    (hw : (ballGraph F I o H).Adj (.inl w) (.inr j))
    (hp : (cutGraph F I o H v j).Reachable (.inl v) (.inl o))
    (hq : (cutGraph F I o H v j).Reachable (.inl w) (.inl o)) : v = w := by
  by_contra hne
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha hv)
  exact (hp.trans hq.symm).trans (keep_edge hw (.inl (Ne.symm hne))).reachable

/-- A clause first reached from layer r has one parent in that layer. -/
theorem first_branch (ha : ForestAt F I o H) (hr : r < H)
    (hv : v ∈ near F I o r) (hi : j ∈ I) (hj : v ∈ (F j).vars)
    (hn : ∀ s < r, ∀ w ∈ near F I o s, w ∉ (F j).vars) :
    j ∈ branches F I o r v := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hj⟩, disjoint_left.mpr ?_⟩
  intro w hw hw'
  obtain ⟨hne, hw⟩ := mem_erase.mp hw
  exact hne (cut_unique ha (edge_in_ball hr hv hi hj hw) (edge_in_ball hr hv hi hj hj)
    (near_cut hr.le hw' hn w) (near_cut hr.le hv hn w))

/-- A variable just reached at depth r+1 can have only one incoming
clause from the ball at depth r. -/
theorem parent_unique (ha : ForestAt F I o H) (hr : r < H)
    (hu : u ∈ layer F I o (r + 1)) (hi : j ∈ I) (hj : u ∈ (F j).vars)
    (hv : v ∈ near F I o r) (hvj : v ∈ (F j).vars)
    (hi' : a ∈ I) (ha' : u ∈ (F a).vars)
    (hw : w ∈ near F I o r) (hwa : w ∈ (F a).vars) : j = a := by
  by_contra hne
  have hn (s) (hs : s < r) (z) (hz : z ∈ near F I o s) (h : z ∈ (F j).vars) : False :=
    layer_not_before hu (by omega : s + 1 < r + 1) (near_step hz hi h hj)
  have hp := near_cut hr.le hv hn u
  have hq := near_cut hr.le hw hn u
  have h1 := edge_in_ball hr hv hi hvj
  have h2 := edge_in_ball hr hw hi' hwa
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha (h1 hj))
  have hne' : v ≠ u := fun h ↦ (mem_sdiff.mp hu).2 (h ▸ hv)
  exact (((keep_edge (h2 ha') (.inr (Ne.symm hne))).reachable.trans
    (keep_edge (h2 hwa) (.inr (Ne.symm hne))).symm.reachable).trans (hq.trans hp.symm)).trans
      (keep_edge (h1 hvj) (.inl hne')).reachable

theorem incoming (ha : ForestAt F I o H) (hr : r < H)
    (hu : u ∈ layer F I o (r + 1)) :
    ∃ v ∈ layer F I o r, ∃ j ∈ branches F I o r v, u ∈ (F j).vars.erase v := by
  have hs := (mem_sdiff.mp hu).2
  have ho : u ≠ o := fun he ↦ hs (he ▸ root_mem_ball _ _ _)
  obtain ⟨v, hv, j, hi, hjv, hju⟩ := near_last (layer_near hu) ho
  have hn (s) (h : s < r) (a) (ha : a ∈ near F I o s) (h' : a ∈ (F j).vars) : False :=
    hs (near_mono h (near_step ha hi h' hju))
  have hv' : v ∈ layer F I o r := by
    obtain ⟨s, hs', hv'⟩ := near_layer hv
    have he : s = r := hs'.eq_of_not_lt (fun h ↦ hn s h v (layer_near hv') hjv)
    exact he ▸ hv'
  exact ⟨v, hv', j, first_branch ha hr hv hi hjv hn, mem_erase.mpr
    ⟨fun he ↦ hs (he ▸ hv), hju⟩⟩

theorem incoming_eq (ha : ForestAt F I o H) (hr : r < H)
    (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v) (hu : u ∈ (F j).vars.erase v)
    (hw : w ∈ layer F I o r) (ha' : a ∈ branches F I o r w) (hu' : u ∈ (F a).vars.erase w) :
    j = a ∧ v = w := by
  obtain ⟨hi, hvj⟩ := branch_mem hj
  obtain ⟨hi', hwa⟩ := branch_mem ha'
  have he := parent_unique ha hr (child_layer hv hj hu) hi (mem_erase.mp hu).2
    (layer_near hv) hvj hi' (mem_erase.mp hu').2 (layer_near hw) hwa
  subst a
  exact ⟨rfl, branch_other ha' hvj (layer_near hv)⟩

end

end

end Papers.arxiv_2611_05981.Reveal
