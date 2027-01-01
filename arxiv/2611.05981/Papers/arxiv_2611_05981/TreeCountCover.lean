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

public import Papers.arxiv_2611_05981.PruneHistory

/-!
# Separating the clauses used to compute a conditional count
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}

/-- Every free coordinate is strictly inside the ball. -/
@[expose] def Inside (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (H : ℕ) (R : Finset (Fin n)) : Prop :=
  ∀ w, w ∉ R → ∃ s < H, w ∈ near F I o s

theorem Inside.more (h : Inside F I o H R) (hp : R ⊆ P) : Inside F I o H P :=
  fun w hw ↦ h w (mt (@hp w) hw)

theorem inside_initial (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (L : ℕ) (b : Assignment n) : Inside F I o (L + 1) (initial F I o L b) := by
  intro w hw
  refine ⟨L, Nat.lt_succ_self _, ?_⟩
  by_contra hh
  exact hw (initial_pins _ _ _ _ _ (mem_compl.mpr hh))

theorem branch_inside (hj : j ∈ branches F I o r v) :
    (F j).vars ⊆ below F I o (t + 1) r v := by
  intro u hu
  by_cases he : u = v
  · exact he.symm ▸ self_below _ _ _ _ _ _
  exact mem_below_step.mpr (.inr ⟨j, hj, u, mem_erase.mpr ⟨he, hu⟩, self_below _ _ _ _ _ _⟩)

theorem child_inside (hj : j ∈ branches F I o r v) (hu : u ∈ (F j).vars.erase v) :
    below F I o t (r + 1) u ⊆ below F I o (t + 1) r v :=
  fun _ hw ↦ mem_below_step.mpr (.inr ⟨j, hj, u, hu, hw⟩)

theorem below_branch (hv : v ∈ layer F I o r) (hw : w ∈ layer F I o s)
    (h : w ∈ below F I o t r v) (hj : j ∈ branches F I o s w) (ht : s < r + t) :
    (F j).vars ⊆ below F I o t r v := by
  induction t generalizing r v with
  | zero =>
    rw [below, mem_singleton] at h
    subst v
    have := layer_unique hv hw
    omega
  | succ t ih =>
    rcases mem_below_step.mp h with rfl | ⟨a, ha, u, hu, h⟩
    · obtain rfl := layer_unique hv hw
      exact branch_inside hj
    · exact (ih (child_layer hv ha hu) h (by omega)).trans (child_inside ha hu)

theorem first_inside (ha : ForestAt F I o H) (hR : Inside F I o H R)
    (hi : j ∈ I) (hf : ¬(F j).vars ⊆ R) :
    ∃ s < H, ∃ w ∈ layer F I o s, j ∈ branches F I o s w := by
  classical
  obtain ⟨u, hu, hn⟩ := not_subset.mp hf
  obtain ⟨t, ht, he⟩ := hR _ hn
  have h : ∃ s, ∃ w ∈ (F j).vars, w ∈ near F I o s := ⟨t, u, hu, he⟩
  have hs : Nat.find h < H := lt_of_le_of_lt (Nat.find_min' h ⟨u, hu, he⟩) ht
  obtain ⟨w, hw, hw'⟩ := Nat.find_spec h
  obtain ⟨s, hs', hl⟩ := near_layer hw'
  have heq : Nat.find h = s :=
    le_antisymm (Nat.find_min' h ⟨w, hw, layer_near hl⟩) hs'
  refine ⟨_, hs, w, heq.symm ▸ hl, first_branch ha hs hw' hi hw ?_⟩
  exact fun r hr z hz hz' ↦ Nat.find_min h hr ⟨z, hz', hz⟩

/-- An internal clause is pinned, is a branch at v, or belongs entirely
to one child subtree. This includes clauses at the outer boundary. -/
theorem cover_clause (ha : ForestAt F I o H) (ht : r + 1 + t = H)
    (hv : v ∈ layer F I o r) (hR : Inside F I o H R)
    (hi : j ∈ I) (hh : (F j).vars ⊆ below F I o (t + 1) r v) :
    (F j).vars ⊆ R ∨ j ∈ branches F I o r v ∨ ∃ a ∈ branches F I o r v,
      ∃ u ∈ (F a).vars.erase v, (F j).vars ⊆ below F I o t (r + 1) u := by
  by_cases hp : (F j).vars ⊆ R
  · exact .inl hp
  obtain ⟨s, hs, w, hw, hj⟩ := first_inside ha hR hi hp
  rcases mem_below_step.mp (hh (branch_mem hj).2) with rfl | ⟨a, ha', u, hu, hh'⟩
  · obtain rfl := layer_unique hv hw
    exact .inr (.inl hj)
  exact .inr (.inr ⟨a, ha', u, hu, below_branch (child_layer hv ha' hu) hw hh' hj
    (by omega)⟩)

end

end

end Papers.arxiv_2611_05981.Reveal
