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

public import Papers.arxiv_2611_05981.PruneBridge

/-!
# Disjoint branches and coverage by descendant subtrees
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- All the child subtrees of a single clause. The extra depth available
to each of its children is t. -/
@[expose] def children (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (t r : ℕ) (v : Fin n) (j : Fin m) : Finset (Fin n) :=
  ((F j).vars.erase v).biUnion (below F I o t (r + 1))

theorem mem_below_step :
    w ∈ below F I o (t + 1) r v ↔ w = v ∨ ∃ j ∈ branches F I o r v,
      ∃ u ∈ (F j).vars.erase v, w ∈ below F I o t (r + 1) u := by
  simp only [below, mem_insert, mem_biUnion]

theorem self_below (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (t r : ℕ) (v : Fin n) :
    v ∈ below F I o t r v := by
  cases t <;> simp [below]

theorem below_level (hv : v ∈ layer F I o r) (hw : w ∈ below F I o t r v) :
    ∃ s, r ≤ s ∧ s ≤ r + t ∧ w ∈ layer F I o s := by
  induction t generalizing r v with
  | zero =>
    rw [below, mem_singleton] at hw
    exact ⟨r, le_rfl, le_rfl, hw ▸ hv⟩
  | succ t ih =>
    rcases mem_below_step.mp hw with rfl | ⟨j, hj, u, hu, hw⟩
    · exact ⟨r, le_rfl, by omega, hv⟩
    obtain ⟨s, hs, hs', hw'⟩ := ih (child_layer hv hj hu) hw
    exact ⟨s, by omega, by omega, hw'⟩

theorem below_near (hv : v ∈ layer F I o r) (ht : r + t ≤ H) :
    below F I o t r v ⊆ near F I o H := by
  intro w hw
  obtain ⟨_, _, hs, hh⟩ := below_level hv hw
  exact near_mono (hs.trans ht) (layer_near hh)

theorem children_deeper (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v)
    (hw : w ∈ children F I o t r v j) : w ∉ near F I o r := by
  obtain ⟨u, hu, hw⟩ := mem_biUnion.mp hw
  obtain ⟨s, hs, _, hh⟩ := below_level (child_layer hv hj hu) hw
  exact layer_not_before hh hs

theorem below_unique (ha : ForestAt F I o H) (ht : r + t ≤ H)
    (hv : v ∈ layer F I o r) (hu : u ∈ layer F I o r)
    (hw : w ∈ below F I o t r v) (hw' : w ∈ below F I o t r u) : v = u := by
  induction t generalizing r v u with
  | zero =>
    simp only [below, mem_singleton] at hw hw'
    exact hw.symm.trans hw'
  | succ t ih =>
    rcases mem_below_step.mp hw with he | ⟨j, hj, a, hja, ha'⟩
    · subst w
      rcases mem_below_step.mp hw' with h | ⟨j, hj, b, hjb, h'⟩
      · exact h
      exact (children_deeper (t := t) hu hj (mem_biUnion.mpr ⟨b, hjb, h'⟩) (layer_near hv)).elim
    rcases mem_below_step.mp hw' with he | ⟨i, hi, b, hib, hb'⟩
    · subst w
      exact (children_deeper (t := t) hv hj (mem_biUnion.mpr ⟨a, hja, ha'⟩) (layer_near hu)).elim
    have he := ih (by omega) (child_layer hv hj hja) (child_layer hu hi hib) ha' hb'
    subst b
    exact (incoming_eq ha (by omega) hv hj hja hu hi hib).2

theorem children_unique (ha : ForestAt F I o H) (ht : r + 1 + t ≤ H)
    (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v) (hi : a ∈ branches F I o r v)
    (hw : w ∈ children F I o t r v j) (hw' : w ∈ children F I o t r v a) : j = a := by
  obtain ⟨u, hu, hh⟩ := mem_biUnion.mp hw
  obtain ⟨b, hb, hh'⟩ := mem_biUnion.mp hw'
  have he := below_unique ha ht (child_layer hv hj hu) (child_layer hv hi hb) hh hh'
  subst b
  exact (incoming_eq ha (by omega) hv hj hu hv hi hb).1

private theorem below_extend (hv : v ∈ layer F I o r) (hw : w ∈ layer F I o s)
    (h : w ∈ below F I o t r v) (hj : j ∈ branches F I o s w) (hu : u ∈ (F j).vars.erase w) :
    u ∈ below F I o (t + 1) r v := by
  induction t generalizing r v with
  | zero =>
    rw [below, mem_singleton] at h
    subst v
    obtain rfl := layer_unique hv hw
    exact mem_below_step.mpr (.inr ⟨j, hj, u, hu, self_below _ _ _ _ _ _⟩)
  | succ t ih =>
    rcases mem_below_step.mp h with rfl | ⟨a, ha, z, hz, hw'⟩
    · obtain rfl := layer_unique hv hw
      exact mem_below_step.mpr (.inr ⟨j, hj, u, hu, self_below _ _ _ _ _ _⟩)
    exact mem_below_step.mpr (.inr ⟨a, ha, z, hz, ih (child_layer hv ha hz) hw'⟩)

/-- Every vertex in layers r through r+t belongs to a subtree based at
layer r, including vertices of branches that terminate early. -/
theorem below_cover (ha : ForestAt F I o H) (hw : w ∈ layer F I o s)
    (hH : s ≤ H) (hr : r ≤ s) (ht : s ≤ r + t) :
    ∃ v ∈ layer F I o r, w ∈ below F I o t r v := by
  induction s generalizing w t with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hr
    exact ⟨w, hw, self_below _ _ _ _ _ _⟩
  | succ s ih =>
    rcases hr.eq_or_lt with he | hs
    · subst r
      exact ⟨w, hw, self_below _ _ _ _ _ _⟩
    obtain ⟨u, hu, j, hj, hw'⟩ := incoming ha hH hw
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨v, hv, h⟩ := ih hu (by omega) (by omega) (t := t) (by omega)
      exact ⟨v, hv, below_extend hv hu h hj hw'⟩

theorem below_root (ha : ForestAt F I o H) : below F I o H 0 o = near F I o H := by
  refine Subset.antisymm (below_near (by simp [layer]) (by omega)) ?_
  intro w hw
  obtain ⟨s, hs, hw'⟩ := near_layer hw
  obtain ⟨v, hv, h⟩ := below_cover ha hw' hs (Nat.zero_le s) (t := H) (by omega)
  rw [layer, mem_singleton] at hv
  exact hv ▸ h

end

end

end Papers.arxiv_2611_05981.Reveal
