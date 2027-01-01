/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

/- Additional source paper attribution (adapted work):
   Vesa Halava and Ville Salo, The Post Correspondence Problem with Four Pairs.
   https://arxiv.org/abs/2612.09469v2 (10 December 2026).
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   New Lean proofs from the mathematical argument. See README.md for adaptations.
-/

public import Papers.HeineShephard.Decidability.Guarded.Suffix

/-!
# Guarded tag halting is equivalent to a match in (6.7)

The first group must produce the long rotated appendant. Its unmatched
suffix already represents the designated initial queue. The equivalence
therefore includes the case where the initial queue has just one symbol.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Arithmetic.Radix

variable {k : ℕ} {U : List TagLetter}

theorem pairs_distinct (k : ℕ) (U : List TagLetter) :
    Function.Injective fun i => ((pairs k U).1 i, (pairs k U).2 i) := by
  intro i j h
  have he := congrArg (fun p : List Bool × List Bool => (p.1.length, p.2.take 2)) h
  fin_cases i <;> fin_cases j <;>
    first | rfl | simp [pairs, HalavaSalo.top, HalavaSalo.bottom] at he

theorem pairs_nonempty (k : ℕ) (U : List TagLetter) (i : Digit) :
    (pairs k U).1 i ≠ [] ∧ (pairs k U).2 i ≠ [] := by
  fin_cases i <;> simp [pairs, HalavaSalo.top, HalavaSalo.bottom]

theorem initial_pending (h : Valid k U) : Pending k (U.drop k) := by
  rw [Pending, List.length_drop]
  exact ⟨by have := h.size_le; omega, Nat.dvd_sub h.size_dvd (dvd_refl _)⟩

theorem initial_queue (h : Valid k U) :
    queue k (U.drop k) = (U ++ [TagLetter.b]).drop (2 * k) := by
  have hl : k ≤ U.length := by have := h.size_le; omega
  rw [queue, ← List.drop_append_of_le_length hl, List.drop_drop, two_mul]

/-- The opening group leaves exactly the suffix U[k:]. -/
theorem first_group (h : Valid k U) :
    ∃ g : TileGroup k, g.x = .c ∧ groupOutput U .c = g.row ++ U.drop k := by
  have hk := h.two
  have hl : k < (groupOutput U .c).length := by
    have := h.size_le
    simp only [groupOutput, nearyBody, List.length_cons]
    omega
  obtain ⟨g, t, e⟩ := take_block hl
  have he : (groupOutput U .c)[k]? = some .c := by
    change (TagLetter.b :: U)[k]? = _
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ k by omega)]
    exact h.first
  rw [e, List.getElem?_append_left (by simp), g.last] at he
  refine ⟨g, Option.some.inj he, ?_⟩
  have ht : U.drop k = t := by
    change (groupOutput U .c).drop (k + 1) = t
    rw [e, ← g.row_length, List.drop_left]
  rw [ht, e]

private theorem groups_iff (h : Valid k U) :
    (∃ G : List (TileGroup k), G ≠ [] ∧ upper G = lower U G) ↔
      TagHaltsFrom (k + 1) (tagOutput U) ((U ++ [TagLetter.b]).drop (2 * k)) := by
  rw [← initial_queue h, ← pending_iff h (initial_pending h)]
  constructor
  · rintro ⟨_ | ⟨g, G⟩, hn, he⟩
    · contradiction
    have hl := balance h (G := [g]) (H := G) he
    have hx : g.x = .c := by
      cases hx : g.x with
      | c => rfl
      | b =>
        simp [upper, lower, hx, groupOutput, nearyBody] at hl
        have := h.two
        omega
    rw [upper_cons, lower_cons, hx] at he
    obtain ⟨g', _, hg'⟩ := first_group h
    rw [hg', List.append_assoc] at he
    exact ⟨G, List.append_inj_right he (g.row_length.trans g'.row_length.symm)⟩
  · rintro ⟨G, he⟩
    obtain ⟨g, hx, e⟩ := first_group h
    refine ⟨g :: G, List.cons_ne_nil _ _, ?_⟩
    rw [upper_cons, lower_cons, hx, e, List.append_assoc, he]

/-- Proposition 7 of Halava–Salo, for the four binary pairs. -/
theorem pcp_iff (h : Valid k U) :
    (∃ w, IsPCPSolution (pairs k U).1 (pairs k U).2 w) ↔
      TagHaltsFrom (k + 1) (tagOutput U) ((U ++ [TagLetter.b]).drop (2 * k)) :=
  (pcp_iff_groups (by have := h.two; omega) U).trans (groups_iff h)

/-- The correspondence used in §6.3, with the exact prefix restriction. -/
theorem match_iff (h : Valid k U) :
    Match (pairs k U).1 (pairs k U).2 ↔
      TagHaltsFrom (k + 1) (tagOutput U) ((U ++ [TagLetter.b]).drop (2 * k)) :=
  (HalavaSalo.match_iff h.two (encode k U)).trans (pcp_iff h)

end Papers.HeineShephard.Machines.Guarded
