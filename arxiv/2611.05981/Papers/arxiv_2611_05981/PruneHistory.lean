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

public import Papers.arxiv_2611_05981.PruneWindow

/-!
# Full reveal transcripts at corresponding vertices
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- The prefix of the scan from the boundary down through depth r,
with t further layers of descendants below each vertex of depth r. -/
@[expose] def through (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (k t r : ℕ) : List (Rule n) :=
  (List.range (t + 1)).reverse.flatMap fun i ↦ levelRules F I o k (t - i) (r + i)

theorem rules_eq_through :
    rules F I o k L = through F I o k (L + 1) 0 := by
  simp only [rules, through, Nat.zero_add, levelRules]

theorem through_zero : through F I o k 0 r = levelRules F I o k 0 r := by
  simp [through]

theorem through_step :
    through F I o k (t + 1) r =
      through F I o k t (r + 1) ++ levelRules F I o k (t + 1) r := by
  rw [through, List.range_succ_eq_map, List.reverse_cons, List.flatMap_append,
    ← List.map_reverse, List.flatMap_map, through]
  rw [List.flatMap_singleton]
  refine congrArg (fun l ↦ l ++ levelRules F I o k (t + 1) r) ?_
  apply congrArg (fun f ↦ (List.range (t + 1)).reverse.flatMap f)
  funext i
  rw [show t + 1 - i.succ = t - i by omega, show r + i.succ = r + 1 + i by omega]

theorem through_outside (hs : s < r) (hw : w ∈ near F I o s) :
    w ∈ run x (through F I o k t r) R ↔ w ∈ R := by
  induction t generalizing r with
  | zero =>
    rw [through_zero]
    exact level_outside hs hw
  | succ t ih =>
    rw [through_step, run_append, level_outside hs hw]
    exact ih (by omega)

theorem initial_pins (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (L : ℕ) (b : Assignment n) : (near F I o L)ᶜ ⊆ initial F I o L b := subset_union_left

namespace Trim

variable (h : Trim F I G J o (L + 1) x)
include h

/-- Shared bits on the surviving depth-one vertices suffice. Failed coins
on a removed branch only pin variables outside the retained ball. -/
theorem initial_agree {c : Assignment n} (hb : ∀ i ∈ layer G J o 1, b i = c i)
    (hr : r ≤ L) : Pins (layer G J o r) (initial F I o L b) (initial G J o L c) := by
  intro w hw
  have hw' := near_mono hr (layer_near hw)
  have hw'' := h.near_sub L hw'
  simp only [initial, mem_union, mem_compl, mem_biUnion, mem_filter]
  refine or_congr (iff_of_false (not_not.mpr hw'') (not_not.mpr hw')) ?_
  constructor
  · rintro ⟨u, ⟨hu, he⟩, hh⟩
    obtain ⟨hl, h'⟩ := h.below_live (by omega) hu hh (near_mono (Nat.le_succ _) hw')
    exact ⟨u, ⟨hl, (hb u hl).symm.trans he⟩, h'⟩
  · rintro ⟨u, ⟨hu, he⟩, hh⟩
    exact ⟨u, ⟨h.layer_full (by omega) hu, (hb u hu).trans he⟩, h.below_sub (by omega) hu hh⟩

theorem through_free (k : ℕ) (ht : r + t = L + 1)
    (hR : (near F I o L)ᶜ ⊆ R) (hP : (near G J o L)ᶜ ⊆ P)
    (hi : ∀ s ≤ L, Pins (layer G J o s) R P) :
    LayerFree F I G J o t r
      (run x (through F I o k t r) R) (run x (through G J o k t r) P) := by
  induction t generalizing r with
  | zero =>
    intro v hv
    have hv' := h.layer_full (by omega) hv
    have hn : v ∈ R := hR (mem_compl.mpr (layer_not_before hv' (by omega)))
    have hm : v ∈ P := hP (mem_compl.mpr (layer_not_before hv (by omega)))
    simp only [SameFree, below]
    exact (sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr
      (subset_run _ _ _ hn))).trans (sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr
        (subset_run _ _ _ hm))).symm
  | succ t ih =>
    rw [through_step, through_step, run_append, run_append]
    refine h.same_level k (by omega) (hR.trans (subset_run _ _ _)) (ih (by omega)) ?_
    intro v hv
    rw [through_outside (Nat.lt_succ_self _) (layer_near (h.layer_full (by omega) hv)),
      through_outside (Nat.lt_succ_self _) (layer_near hv)]
    exact hi r (by omega) v hv

end Trim

end

end

end Papers.arxiv_2611_05981.Reveal
