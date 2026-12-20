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

public import Papers.arxiv_2611_05981.TimeBranch

/-!
# Choosing the shortest successful return
-/

namespace Papers.arxiv_2611_05981.Time

public section

section

open Finset

variable {n a : ℕ} {f : Fin a → Option (List (Fin n))}

/-- All successes, ordered first by number of flips and then by the flip list. -/
@[expose] def choices (f : Fin a → Option (List (Fin n))) : Finset (ℕ ×ₗ List (Fin n)) :=
  (univ.biUnion fun j ↦ (f j).toFinset).image fun w ↦ toLex (w.length, w)

/-- Empty means every attempt failed. -/
@[expose] def best (f : Fin a → Option (List (Fin n))) : Option (List (Fin n)) :=
  if h : (choices f).Nonempty then some (ofLex ((choices f).min' h)).2 else none

theorem mem_choices {z : ℕ ×ₗ List (Fin n)} :
    z ∈ choices f ↔ ∃ j w, f j = some w ∧ toLex (w.length, w) = z := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hw
    exact ⟨j, w, Option.mem_toFinset.mp hj, rfl⟩
  · rintro ⟨j, w, h, rfl⟩
    exact mem_image.mpr ⟨w, mem_biUnion.mpr
      ⟨j, mem_univ _, Option.mem_toFinset.mpr h⟩, rfl⟩

theorem best_mem {w : List (Fin n)} (h : best f = some w) : ∃ j, f j = some w := by
  unfold best at h
  split at h
  next hc =>
    obtain ⟨j, u, hu, he⟩ := mem_choices.mp (min'_mem (choices f) hc)
    rw [← he] at h
    exact ⟨j, hu.trans h⟩
  next => contradiction

theorem best_short {w : List (Fin n)} {j : Fin a} (h : f j = some w) :
    ∃ v, best f = some v ∧ v.length ≤ w.length := by
  have hw : toLex (w.length, w) ∈ choices f := mem_choices.mpr ⟨j, w, h, rfl⟩
  have hc : (choices f).Nonempty := ⟨_, hw⟩
  obtain ⟨i, v, _, he⟩ := mem_choices.mp (min'_mem (choices f) hc)
  refine ⟨v, by rw [best, dite_eq_left hc, ← he]; rfl, ?_⟩
  have hl := min'_le (choices f) _ hw
  rw [← he, Prod.Lex.le_iff] at hl
  exact hl.elim le_of_lt (fun h ↦ h.1.le)

theorem Fast.best {Γ : World} {n a : Γ → ℕ}
    {f : ∀ i, Fin (a i) → Option (List (Fin (n i)))} (hf : Fast Γ f) :
    Fast Γ (fun i ↦ Time.best (f i)) := by
  have hc : Fast Γ (fun i ↦ choices (f i)) := by
    have hs := hf.dim.univFin.biUnion (fun i j ↦ (f i j).toFinset)
      fun ρ _ hj _ ↦ ((hf.along ρ).lookup hj).optionSet
    exact hs.image _ fun _ _ hw _ ↦ (hw.length.pair hw).lex
  unfold Time.best
  exact hc.nonempty.dite _ _ (fun ρ h ↦ ((hc.along ρ).min' h).unlex.snd.some)
    (fun _ _ ↦ Fast.none _ _)

end

end

end Papers.arxiv_2611_05981.Time
