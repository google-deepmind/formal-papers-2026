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

public import Papers.arxiv_2611_05981.PruneSwap
public import Papers.arxiv_2611_05981.PruneLive

/-!
# Comparison of the conditional laws in corresponding subtrees
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- The two conditional samples have exactly the same coordinates left
to resample in the subtree at v. -/
@[expose] def SameFree (F : Formula n m) (I : Finset (Fin m)) (G : Formula n l)
    (J : Finset (Fin l)) (o : Fin n) (t r : ℕ) (v : Fin n) (R P : Finset (Fin n)) :=
  below F I o t r v \ R = below G J o t r v \ P

namespace Trim

variable (h : Trim F I G J o (L + 1) x)
include h

/-- An internal clause is either present on the retained side or already
satisfied by a revealed bit. An inactive clause touching a free variable
has at least two other true literals outside the retained ball. -/
theorem clause_or_pin (hR : (near F I o L)ᶜ ⊆ R)
    (hfree : U \ R ⊆ near G J o (L + 1))
    (hlive : ∀ w ∈ U, w ∈ near G J o (L + 1) → w ∈ V)
    (hj : j ∈ I) (hU : (F j).vars ⊆ U) :
    (∃ e ∈ J, F j = G e ∧ (G e).vars ⊆ V) ∨ ∃ i ∈ R, i ∈ sat (F j) x := by
  by_cases hp : ∃ i ∈ R, i ∈ sat (F j) x
  · exact .inr hp
  left
  have hs (i) (hi : i ∈ sat (F j) x) : i ∈ near G J o L := by
    have hr : i ∉ R := fun hr ↦ hp ⟨i, hr, hi⟩
    have hv : i ∈ near F I o L := by
      by_contra hn
      exact hr (hR (mem_compl.mpr hn))
    exact h.interior_live hv (hfree (mem_sdiff.mpr ⟨hU (mem_sat.mp hi).1, hr⟩))
  obtain ⟨v, hv⟩ := h.valid j hj
  have hvj := (mem_sat.mp hv).1
  have hc : (sat (F j) x).card ≤ 2 := by
    by_contra! hrich
    have hsub : sat (F j) x ⊆ {v} := by
      intro w hw
      exact mem_singleton.mpr (h.rich_unique (Nat.lt_succ_self _) (hs v hv) hj hvj hrich
        (mem_sat.mp hw).1 (near_mono (Nat.le_succ _) (hs w hw))).symm
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  obtain ⟨e, he, heq⟩ := h.keep j hj v hvj L (Nat.lt_succ_self _) (hs v hv) hc
  refine ⟨e, he, heq, fun w hw ↦ hlive w (hU (heq ▸ hw)) ?_⟩
  exact near_step (hs v hv) he (heq ▸ hvj) hw

theorem support_eq (ht : r + t ≤ L + 1) (hv : v ∈ layer G J o r)
    (hR : (near F I o L)ᶜ ⊆ R) (hf : SameFree F I G J o t r v R P)
    (z : Assignment n) :
    z ∈ supportAt F I x (below F I o t r v) R ↔
      z ∈ supportAt G J x (below G J o t r v) P ∧
      ∀ i ∈ below F I o t r v, i ∉ below G J o t r v → z i = x i := by
  let U := below F I o t r v
  let V := below G J o t r v
  have hv' := h.layer_full (by omega) hv
  have hlive (w) (hw : w ∈ U) (hl : w ∈ near G J o (L + 1)) : w ∈ V :=
    (h.below_live ht hv' hw hl).2
  have hfree : U \ R ⊆ near G J o (L + 1) :=
    (show U \ R = V \ P from hf).subset.trans (sdiff_subset.trans (below_near hv ht))
  have hsub : V ⊆ U := h.below_sub ht hv
  have hpin (i) (hi : i ∈ V) : i ∈ R ↔ i ∈ P := by
    have he := show U \ R = V \ P from hf
    simpa only [mem_sdiff, hsub hi, hi, true_and, not_iff_not] using
      (show i ∈ U \ R ↔ i ∈ V \ P by rw [he])
  simp only [mem_supportAt]
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨⟨?_, fun i hi hh ↦ hp i (hsub hi) ((hpin i hi).mpr hh)⟩, ?_⟩
    · intro e he hV
      obtain ⟨j, hj, hfg⟩ := h.source e he
      rw [← hfg] at hV ⊢
      exact hs j hj (hV.trans hsub)
    · intro i hi h'
      apply hp i hi
      by_contra hn
      exact h' (hlive i hi (hfree (mem_sdiff.mpr ⟨hi, hn⟩)))
  · rintro ⟨⟨hs, hp⟩, hdead⟩
    have hm (i) (hi : i ∈ U) (hr : i ∈ R) : z i = x i := by
      by_cases hh : i ∈ V
      · exact hp i hh ((hpin i hh).mp hr)
      · exact hdead i hi hh
    refine ⟨?_, hm⟩
    intro j hj hjU
    rcases h.clause_or_pin hR hfree hlive hj hjU with ⟨e, he, heq, hV⟩ | ⟨i, hi, hh⟩
    · rw [heq]
      exact hs e he hV
    · obtain ⟨hu, hx⟩ := mem_sat.mp hh
      exact ⟨i, mem_sat.mpr ⟨hu, (hm i (hjU hu) hi).trans hx⟩⟩

theorem prob_eq (ht : r + t ≤ L + 1) (hv : v ∈ layer G J o r)
    (hR : (near F I o L)ᶜ ⊆ R) (hf : SameFree F I G J o t r v R P) (b : Bool) :
    probAt F I x (below F I o t r v) R v b =
      probAt G J x (below G J o t r v) P v b :=
  probAt_of_support h.valid h.sat_small (h.support_eq ht hv hR hf) (self_below _ _ _ _ _ _) b

end Trim

end

end

end Papers.arxiv_2611_05981.Reveal
