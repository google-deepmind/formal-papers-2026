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

public import Papers.arxiv_2611_05981.TreeCountRow

/-!
# Matching a finite marked tree to the complete reveal transcript
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset TreeFlow SoftField

variable {n m k H L r s t d : ℕ} {F : Formula n m} {I K : Finset (Fin m)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {U V R P : Finset (Fin n)}
variable {S : Finset (Shape d)}

/-- The finite ordered tree is realized at v in the rooted formula.
The boundary has no constraints on its outgoing rows. -/
@[expose] def Realizes (S : Finset (Shape d)) (F : Formula n m) (I : Finset (Fin m))
    (o : Fin n) (x : Assignment n) : (t r : ℕ) → Fin n → Tree S t → Prop
  | 0, _, _, _ => True
  | t + 1, r, v, w => RowMatch F I o r v x (Realizes S F I o x t (r + 1)) w

/-- At the actual root, the extra bit carried at each child position
comes from the retention tape b. -/
@[expose] def RootMatch (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (x b : Assignment n) (w : Root S L) :=
  RowMatch F I o 0 o x
    (fun u z ↦ b u = z.1 ∧ Realizes S F I o x L 1 u z.2) w

/-- No interior vertex of the indicated subtree is initially pinned. -/
@[expose] def Clear (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (H : ℕ) (R U : Finset (Fin n)) : Prop :=
  ∀ w ∈ U, ∀ s < H, w ∈ near F I o s → w ∉ R

theorem Realizes.records {w₀ : Tree S t} (h : Realizes S F I o x t r v w₀)
    (ha : ForestAt F I o H) (ht : r + t = H) (hv : v ∈ layer F I o r)
    (hx : Satisfies F I x) (hR : Inside F I o H R) (hc : Clear F I o H R (below F I o t r v))
    (k : ℕ) :
    Records F I x (below F I o t r v) (run x (through F I o k t r) R) v
      (message S (radius k) t w₀) := by
  induction t generalizing r v with
  | zero =>
    have hp : v ∈ R := by
      by_contra hn
      obtain ⟨s, hs, hh⟩ := hR v hn
      exact layer_not_before hv (by omega) hh
    rw [message, Records, below]
    exact singleton_subset_iff.mpr (subset_run _ _ _ hp)
  | succ t ih =>
    rw [Realizes] at h
    rw [message]
    have hp := hc v (self_below _ _ _ _ _ _) r (by omega) (layer_near hv)
    refine h.through_step ha (by omega) hv hx hR hp _ ?_
    exact fun u hu hs _ hw ↦ ih hw (by omega) hu (fun i hi ↦ hc i (hs hi))

theorem clear_initial (ha : ForestAt F I o (L + 1))
    (hu : u ∈ layer F I o 1) (hb : b u = true) :
    Clear F I o (L + 1) (initial F I o L b) (below F I o L 1 u) := by
  intro w hw s hs hh h
  rcases mem_union.mp h with hp | hp
  · exact (mem_compl.mp hp) (near_mono (by omega) hh)
  obtain ⟨v, hv, hw'⟩ := mem_biUnion.mp hp
  obtain ⟨hv, he⟩ := mem_filter.mp hv
  have heq := below_unique ha (by omega) hu hv hw hw'
  simp [← heq, hb] at he

theorem root_unpinned (F : Formula n m) (I : Finset (Fin m))
    (o : Fin n) (L : ℕ) (b : Assignment n) : o ∉ initial F I o L b := by
  intro h
  rcases mem_union.mp h with hp | hp
  · exact (mem_compl.mp hp) (root_mem_ball _ _ _)
  obtain ⟨u, hu, hh⟩ := mem_biUnion.mp hp
  obtain ⟨s, hs, _, ho⟩ := below_level (mem_filter.mp hu).1 hh
  exact layer_not_before ho hs (root_mem_ball _ _ _)

theorem RootMatch.records {w₀ : Root S L} (h : RootMatch F I o x b w₀)
    (ha : ForestAt F I o (L + 1)) (hx : Satisfies F I x) (k : ℕ) :
    Records F I x (near F I o (L + 1)) (revealed F I o k L x b) o
      (rootMessage S (radius k) L w₀) := by
  rw [← below_root ha, revealed, rules_eq_through, rootMessage]
  refine RowMatch.through_step h ha (by omega) (by simp [layer]) hx (inside_initial _ _ _ _ _)
    (root_unpinned _ _ _ _ _) _ ?_
  rintro u hu _ ⟨coin, w⟩ ⟨hb, hw⟩
  cases coin with
  | false =>
    have hs : below F I o L 1 u ⊆ initial F I o L b :=
      fun _ hi ↦ mem_union_right _ (mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨hu, hb⟩, hi⟩)
    exact hs.trans (subset_run _ _ _)
  | true =>
    exact hw.records ha (by omega) hu hx (inside_initial _ _ _ _ _)
      (clear_initial ha hu hb) k

end

end

end Papers.arxiv_2611_05981.Reveal
