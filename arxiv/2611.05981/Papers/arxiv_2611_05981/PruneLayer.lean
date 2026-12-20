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

public import Papers.arxiv_2611_05981.RevealRules
public import Papers.arxiv_2611_05981.ForestBall

/-!
# Layers and incoming clauses in a rooted factor ball
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- The variable set out to radius r in the rooted formula. -/
abbrev near (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (r : ℕ) :=
  variableBall (coVariables F I) r o

/-- The exact acyclicity hypothesis used by the local update. -/
abbrev ForestAt (F : Formula n m) (I : Finset (Fin m)) (o : Fin n) (H : ℕ) : Prop :=
  (restrictedFactorGraph F (factorBall F I H o).2 (near F I o H)).leviGraph.IsAcyclic

theorem near_mono (h : r ≤ s) : near F I o r ⊆ near F I o s :=
  variableBall_mono_depth _ h _

theorem near_symm (h : u ∈ near F I o r) : o ∈ near F I u r := by
  induction r generalizing o with
  | zero =>
    rw [near, variableBall, mem_singleton] at h
    exact h ▸ root_mem_ball _ _ _
  | succ r ih =>
    rw [near, variableBall, mem_insert] at h
    rcases h with rfl | h
    · exact root_mem_ball _ _ _
    obtain ⟨v, hv, hu⟩ := mem_biUnion.mp h
    exact ball_extend (ih hu) (coVariables_symm hv)

/-- The last variable step along the ball, retaining the occurrence index. -/
theorem near_last (hu : u ∈ near F I o (r + 1)) (ho : u ≠ o) :
    ∃ v ∈ near F I o r, ∃ j ∈ I, v ∈ (F j).vars ∧ u ∈ (F j).vars := by
  have h := near_symm hu
  rw [near, variableBall, mem_insert] at h
  obtain ⟨v, hv, h⟩ := mem_biUnion.mp (h.resolve_left (Ne.symm ho))
  obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp hv
  obtain ⟨hi, huj⟩ := mem_filter.mp hj
  exact ⟨v, near_symm h, j, hi, hvj, huj⟩

theorem near_step (hv : v ∈ near F I o r) (hj : j ∈ I) (hvj : v ∈ (F j).vars)
    (huj : u ∈ (F j).vars) : u ∈ near F I o (r + 1) :=
  ball_extend hv (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, hvj⟩, huj⟩)

theorem layer_near (hv : v ∈ layer F I o r) : v ∈ near F I o r := by
  cases r with
  | zero => simpa [layer, near, variableBall] using hv
  | succ r => exact (mem_sdiff.mp hv).1

theorem layer_not_before (hv : v ∈ layer F I o r) (hs : s < r) : v ∉ near F I o s := by
  cases r with
  | zero => omega
  | succ r => exact fun h ↦ (mem_sdiff.mp hv).2 (near_mono (by omega) h)

theorem near_layer (hv : v ∈ near F I o r) : ∃ s ≤ r, v ∈ layer F I o s := by
  induction r with
  | zero => exact ⟨0, le_rfl, by simpa [layer, near, variableBall] using hv⟩
  | succ r ih =>
    by_cases h : v ∈ near F I o r
    · obtain ⟨s, hs, hv'⟩ := ih h
      exact ⟨s, by omega, hv'⟩
    · exact ⟨r + 1, le_rfl, mem_sdiff.mpr ⟨hv, h⟩⟩

theorem layer_unique (hv : v ∈ layer F I o r) (hw : v ∈ layer F I o s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · exact (layer_not_before hw h (layer_near hv)).elim
  · exact h
  · exact (layer_not_before hv h (layer_near hw)).elim

theorem branch_mem (hj : j ∈ branches F I o r v) : j ∈ I ∧ v ∈ (F j).vars :=
  mem_filter.mp (mem_filter.mp hj).1

theorem branch_other (hj : j ∈ branches F I o r v) (hu : u ∈ (F j).vars)
    (hh : u ∈ near F I o r) : u = v := by
  by_contra he
  exact disjoint_left.mp (mem_filter.mp hj).2 (mem_erase.mpr ⟨he, hu⟩) hh

theorem child_layer (hv : v ∈ layer F I o r) (hj : j ∈ branches F I o r v)
    (hu : u ∈ (F j).vars.erase v) : u ∈ layer F I o (r + 1) := by
  obtain ⟨hi, hjv⟩ := branch_mem hj
  exact mem_sdiff.mpr ⟨near_step (layer_near hv) hi hjv (mem_erase.mp hu).2,
    fun h ↦ disjoint_left.mp (mem_filter.mp hj).2 hu h⟩

end

end

end Papers.arxiv_2611_05981.Reveal
