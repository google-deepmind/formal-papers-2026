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

public import Papers.arxiv_2611_05981.CoreFixedCells
public import Papers.arxiv_2611_05981.CoreGap

/-!
# Lemmas 5.6 and 5.7 for fixed surviving clause labels
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

open Filter ForcingDrift Relation

variable {n d k : ℕ} {U V T H : Finset (Fin n)} {v : Fin n}
  {r : Fin n → Row n}
  {A B L S : Finset (Fin n)}
  {p : Fin n → Dist (Row n)} {J : Finset (Fin n)}

theorem Dist.compl {A : Type} [Fintype A] (p : Dist A) (P : A → Prop) :
    p.pr (fun a ↦ ¬P a) = 1 - p.pr P := by
  have h := p.split (fun _ ↦ True) P
  simp only [Dist.all, true_and] at h
  exact eq_sub_of_add_eq' h.symm

/-- An arc to a partner in the unique retained clause of a single row. -/
@[expose] def arc (U H : Finset (Fin n)) (r : Fin n → Row n) (i j : Fin n) :=
  i ∈ H ∧ j ∈ U ∧ i ≠ j ∧ Meets U {j} i (r i)

open scoped Classical in
/-- The set R(A), including paths of length zero. -/
@[expose] def reached (U H A : Finset (Fin n)) (r : Fin n → Row n) :=
  univ.filter fun v ↦ ∃ w ∈ A, ReflTransGen (arc U H r) v w

theorem reached_sub (U H A : Finset (Fin n)) (r : Fin n → Row n) :
    reached U H A r ⊆ basin U H A r := by
  classical
  intro v hv
  obtain ⟨w, hw, he⟩ := (mem_filter.mp hv).2
  exact he.head_induction_on (motive := fun i _ ↦ i ∈ basin U H A r)
    (start_sub _ _ _ _ hw) fun h _ hi ↦ basin_fixed.mpr
      (.inr ⟨h.1, h.2.2.2.mono (singleton_subset_iff.mpr hi)⟩)

/-- A uniform reach bound. The upper cutoff on the size of A is unnecessary. -/
@[expose] def Short (k : ℕ) (U H : Finset (Fin n)) (r : Fin n → Row n) :=
  ∀ A ⊆ U, floorSize n k ≤ A.card →
    ((reached U H A r).card : ℝ) < 2 * (k : ℝ) ^ 4 * A.card

theorem short_of_not_enlarged (he : ¬Enlarged k U H r) : Short k U H r := by
  intro A ha hs
  refine (Nat.cast_le.mpr (card_le_card (reached_sub U H A r))).trans_lt ?_
  refine reach he ha hs ?_
  exact fun _ h ↦ basin_fixed.mp h

variable {j : Fin n → ℕ}

/-- Conditional on any admissible set of surviving labels. Both results
hold uniformly over all possible core sizes and assignments of the labels. -/
theorem fixed_labels :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ U H : Finset (Fin n), Bounds k U H → ∀ j, Counts U H j →
        ∀ hd : k - 1 ≤ U.card - 1,
          1 - slack n k ≤ (draw (fixed hd j)).pr (Short k U H) ∧
          1 - 2 * slack n k ≤ (draw (fixed hd j)).pr (fun r ↦ ¬Intermediate k U r) := by
  filter_upwards [eventually_large] with k hk
  filter_upwards [eventually_ge_atTop (2 * k), grid_absorb hk] with n hn hc
  intro U H hg j hj hd
  have hm := fixed_meetings hd j
  have ht := hj.certain hd
  have hr := enlarged_le hk hn hg hm hj.sub hc
  have hf := gap_cell hk hn hg hm hj.sub hc
  rw [← Dist.restrict ht, ht, one_mul] at hr hf
  constructor
  · refine le_trans ?_ ((draw (fixed hd j)).mono fun r he ↦ short_of_not_enlarged he)
    rw [Dist.compl]
    exact sub_le_sub_left hr _
  · rw [Dist.compl]
    exact sub_le_sub_left hf _

end

end

end Papers.arxiv_2611_05981.CoreLaw
