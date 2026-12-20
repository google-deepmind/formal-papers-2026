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

public import Papers.arxiv_2611_05981.LooseIncidence

/-!
# Charging rejected candidates to excess without choosing a spanning tree
-/

namespace Papers.arxiv_2611_05981.Looseness

public section

noncomputable section

open Finset Real Obstruction Excess

variable {n k m t : ℕ} {F : Formula n m} {x : Assignment n} {I J : Finset (Fin m)}
  {U W S A B : Finset (Fin n)} {v u p : Fin n} {i c : Fin m} {T : ForcingTree F univ x}

/-- A candidate passes the disjointness and full-incidence tests. -/
@[expose] def fits (F : Formula n m) (U W : Finset (Fin n)) : Prop :=
  Disjoint W U ∧ total F (U ∪ W) < (U ∪ W).card

theorem live_shared (hf : Forces (F c) x p) (hp : p ∈ S) (h : T.root ∉ S)
    (hu : T.root ∈ (F c).vars) (hc : c ∈ live T S) :
    ¬Disjoint T.vars S ∧ 2 ≤ ((F c).vars ∩ (T.vars \ S)).card := by
  obtain ⟨hc, he⟩ := mem_filter.mp hc
  have heq : T.parent c = p := singleton_injective ((T.forces c hc).symm.trans hf)
  have ht : T.parent c ∈ S := heq.symm ▸ hp
  have hch := he.resolve_right (not_not.mpr ht)
  exact ⟨fun hd ↦ disjoint_left.mp hd (T.parent_mem c hc) ht, one_lt_card.mpr
    ⟨T.child c, mem_inter.mpr ⟨T.incident c hc, mem_sdiff.mpr ⟨T.child_mem c hc, hch⟩⟩,
      T.root, mem_inter.mpr ⟨hu, mem_sdiff.mpr ⟨T.root_mem, h⟩⟩, no_root hc⟩⟩

theorem live_gain (hf : Forces (F c) x p) (hp : p ∈ S) (h : T.root ∉ S)
    (hu : T.root ∈ (F c).vars) :
    (T.vars \ S).card ≤ ((live T S).erase c).card + 1 := by
  by_cases hc : c ∈ live T S
  · rw [card_erase_add_one hc]
    exact live_overlap h (live_shared hf hp h hu hc).1
  · rw [erase_eq_of_notMem hc]
    exact live_lower h

theorem forced_gain (hf : Forces (F c) x p) (hp : p ∈ S) (h : T.root ∉ S)
    (hu : T.root ∈ (F c).vars) :
    forced F x S + (T.vars \ S).card ≤ forced F x (S ∪ T.vars) := by
  have hr := tally_rise T hf hp (forcing_mono (F := F) (x := x)
    (subset_union_left (s₁ := S) (s₂ := T.vars)))
    (mem_forcing.mpr ⟨p, mem_union_left _ hp, hf⟩) (fun i hi ↦ by
      have he := (mem_filter.mp hi).1
      exact mem_forcing.mpr ⟨T.parent i, mem_union_right _ (T.parent_mem i he), T.forces i he⟩)
  have he : 0 < ((F c).vars ∩ (T.vars \ S)).card :=
    card_pos.mpr ⟨_, mem_inter.mpr ⟨hu, mem_sdiff.mpr ⟨T.root_mem, h⟩⟩⟩
  have hd := live_gain hf hp h hu
  unfold forced
  omega

/-- A rejected tree increases twice the excess by at least the number of newly
covered variables of the attachment clause. -/
theorem rejected_gain (hf : Forces (F c) x p) (hp : p ∈ U) (hs : U ⊆ S)
    (h : T.root ∉ S) (hu : T.root ∈ (F c).vars)
    (ha : total F U < U.card) (hr : ¬fits F U T.vars) :
    2 * (total F S + (T.vars \ S).card) + ((F c).vars ∩ (T.vars \ S)).card ≤
      2 * total F (S ∪ T.vars) := by
  have ht := tally_rise T hf (hs hp) (Subset.refl univ) (mem_univ _) (subset_univ _)
  have hd := live_gain hf (hs hp) h hu
  unfold total at *
  by_cases hj : 2 ≤ ((F c).vars ∩ (T.vars \ S)).card
  · omega
  by_cases hx : Disjoint T.vars S
  · have hx' := hx.mono_right hs
    have he : (U ∪ T.vars).card ≤ total F (U ∪ T.vars) :=
      le_of_not_gt fun hg ↦ hr ⟨hx', hg⟩
    have hi := total_add hs hx F
    rw [card_union_of_disjoint hx'.symm] at he
    rw [sdiff_eq_self_of_disjoint hx] at hj ⊢
    unfold total at he hi
    omega
  · have hc : c ∉ live T S := fun he ↦ hj (live_shared hf (hs hp) h hu he).2
    rw [erase_eq_of_notMem hc] at ht
    have he := live_overlap h hx
    omega

end

end

end Papers.arxiv_2611_05981.Looseness
