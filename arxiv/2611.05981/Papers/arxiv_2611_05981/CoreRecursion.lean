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

public import Papers.arxiv_2611_05981.CorePinned

/-!
# Matching core laws using only one-set probabilities
-/

namespace Papers.arxiv_2611_05981.CoreLaw

public section

noncomputable section

open Finset Real

variable {n : ℕ} {A : Type} {U V B : Finset (Fin n)} {v : Fin n}
  {D E : Rule n A} {r t : Fin n → A}

section

variable [Fintype A] {p q : Fin n → Dist A}

/-- Marginal agreement is required separately for each fixed candidate.
No agreement of the joint distributions across candidates is assumed. -/
@[expose] def Same (p : Fin n → Dist A) (D : Rule n A) (q : Fin n → Dist A)
    (E : Rule n A) :=
  ∀ U, ∀ i ∈ U, ∀ f : Fin 3 → Prop, (p i).pr (fun a ↦ f (D.count U i a)) =
    (q i).pr (fun a ↦ f (E.count U i a))

theorem barrier_partition (p : Fin n → Dist A) (D : Rule n A) (B : Finset (Fin n)) :
    barrier p D B + ∑ U : Finset (Fin n) with B ⊂ U,
      (draw p).pr (fun r ↦ pinned D r B = U) = 1 := by
  classical
  have ht := (draw p).partition (fun _ ↦ True) (fun r ↦ pinned D r B)
  simp only [Dist.all, true_and] at ht
  rw [ht, ← add_sum_erase _ _ (mem_univ B)]
  congr 1
  · rw [prob_pinned p D (Subset.refl B), sdiff_self, Finset.bot_eq_empty, prod_empty, mul_one]
  refine sum_subset (fun U h ↦ mem_erase.mpr
    ⟨fun e ↦ (mem_filter.mp h).2.2 e.subset, mem_univ _⟩) ?_
  intro U hu h
  refine Dist.zero (fun r he ↦ h (mem_filter.mpr ⟨mem_univ _, ?_⟩)) _
  have hs : B ⊆ U := he ▸ pin_sub D r B
  exact ⟨hs, fun h' ↦ (mem_erase.mp hu).1 (Subset.antisymm h' hs)⟩

theorem Same.barrier_eq (h : Same p D q E) (B : Finset (Fin n)) :
    barrier p D B = barrier q E B := by
  have hl := barrier_partition p D B
  have hr := barrier_partition q E B
  refine add_right_cancel (b := ∑ U : Finset (Fin n) with B ⊂ U,
    (draw p).pr (fun r ↦ pinned D r B = U)) ?_
  rw [hl, ← hr]
  congr 1
  refine sum_congr rfl fun U hu ↦ ?_
  have hb := (mem_filter.mp hu).2
  rw [prob_pinned p D hb.1, prob_pinned q E hb.1, h.barrier_eq U]
  exact congrArg _ (prod_congr rfl fun i hi ↦
    (h U i (mem_sdiff.mp hi).1 (fun j ↦ 0 < j)).symm)
termination_by n - B.card
decreasing_by
  have ht := card_lt_card hb
  have hn := (card_le_univ U).trans_eq (Fintype.card_fin _)
  omega

end

/-- The unpinned core. -/
@[expose] def core (D : Rule n A) (r : Fin n → A) := pinned D r ∅

theorem core_eq :
    core D r = U ↔ MaximalAt D U r ∧ ∀ i ∈ U, 0 < D.count U i (r i) := by
  simp only [core, pinned_eq (empty_subset U), Alive, sdiff_empty]

/-- The singly supported rows of the core. -/
@[expose] def single (D : Rule n A) (r : Fin n → A) :=
  (core D r).filter fun i ↦ D.count (core D r) i (r i) = 1

/-- Positive counts and exactly the designated single rows. -/
@[expose] def category (H : Finset (Fin n)) (i : Fin n) (a : Fin 3) :=
  0 < a ∧ (a = 1 ↔ i ∈ H)

theorem cell {H : Finset (Fin n)} (hh : H ⊆ U) :
    (core D r = U ∧ single D r = H) ↔ MaximalAt D U r ∧
      ∀ i ∈ U, category H i (D.count U i (r i)) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    have h := core_eq.mp (rfl : core D r = _)
    exact ⟨h.1, fun i hi ↦ ⟨h.2 i hi, by simp [single, hi]⟩⟩
  · rintro ⟨h, hc⟩
    have he : core D r = U := core_eq.mpr ⟨h, fun i hi ↦ (hc i hi).1⟩
    refine ⟨he, ?_⟩
    rw [single, he]
    ext i
    rw [mem_filter]
    exact ⟨fun hi ↦ (hc i hi.1).2.mp hi.2, fun hi ↦ ⟨hh hi, (hc i (hh hi)).2.mpr hi⟩⟩

end

end

end Papers.arxiv_2611_05981.CoreLaw
