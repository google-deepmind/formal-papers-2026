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
public import Papers.arxiv_2611_05981.RevealUpdate

/-!
# Equality of final resampling classes under clause pruning
-/

namespace Papers.arxiv_2611_05981.Reveal

public section

noncomputable section

open Finset

variable {n m l k H L r s t : ℕ}
  {F : Formula n m} {I : Finset (Fin m)} {G : Formula n l} {J : Finset (Fin l)}
  {x y b : Assignment n} {o u v w : Fin n} {j a : Fin m} {e : Fin l}
  {U V R P : Finset (Fin n)} {θ : ℝ}

/-- Coordinates pinned by a fixed draw of the thinning coins. -/
@[expose] def revealed (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (k L : ℕ) (x b : Assignment n) : Finset (Fin n) :=
  run x (rules F I o k L) (initial F I o L b)

theorem exterior_revealed (F : Formula n m) (I : Finset (Fin m)) (o : Fin n)
    (k L : ℕ) (x b : Assignment n) : (near F I o L)ᶜ ⊆ revealed F I o k L x b :=
  (initial_pins F I o L b).trans (subset_run _ _ _)

theorem free_interior (hi : v ∉ revealed F I o k L x b) : v ∈ near F I o L := by
  by_contra hv
  exact hi (exterior_revealed _ _ _ _ _ _ _ (mem_compl.mpr hv))

theorem root_free :
    near F I o (L + 1) \ revealed F I o k L x b = (revealed F I o k L x b)ᶜ := by
  ext i
  rw [mem_sdiff, mem_compl]
  exact and_iff_right_of_imp fun hi ↦ near_mono (Nat.le_succ _) (free_interior hi)

namespace Trim

variable (h : Trim F I G J o (L + 1) x) {c : Assignment n}
include h

theorem final_eq (k : ℕ) (hb : ∀ i ∈ layer G J o 1, b i = c i) :
    revealed F I o k L x b = revealed G J o k L x c := by
  have hf := h.through_free k (r := 0) (t := L + 1) (by omega)
    (initial_pins F I o L b) (initial_pins G J o L c)
    (fun _ hr ↦ h.initial_agree hb hr) o (by simp [layer])
  rw [SameFree, ← rules_eq_through, ← rules_eq_through, below_root h.full,
    below_root h.small] at hf
  change near F I o (L + 1) \ revealed F I o k L x b =
    near G J o (L + 1) \ revealed G J o k L x c at hf
  rw [root_free, root_free] at hf
  exact compl_injective hf

/-- Removed constraints hold on every completion of the revealed coordinates. -/
theorem cell_eq (k : ℕ) (hb : ∀ i ∈ layer G J o 1, b i = c i) :
    cell F I (initial F I o L b) (rules F I o k L) x =
      cell G J (initial G J o L c) (rules G J o k L) x := by
  ext z
  rw [mem_cell, mem_cell]
  change (Satisfies F I z ∧ ∀ i ∈ revealed F I o k L x b, x i = z i) ↔
    (Satisfies G J z ∧ ∀ i ∈ revealed G J o k L x c, x i = z i)
  rw [← h.final_eq k hb]
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨?_, hp⟩
    intro e he
    obtain ⟨j, hj, hfg⟩ := h.source e he
    rw [← hfg]
    exact hs j hj
  · rintro ⟨hs, hp⟩
    refine ⟨?_, hp⟩
    intro j hj
    have hfree : univ \ revealed F I o k L x b ⊆ near G J o (L + 1) := by
      rw [h.final_eq k hb]
      exact fun _ hi ↦ near_mono (Nat.le_succ _) (free_interior (mem_sdiff.mp hi).2)
    rcases h.clause_or_pin (exterior_revealed _ _ _ _ _ _ _) hfree
        (fun w _ _ ↦ mem_univ w) hj (subset_univ _) with ⟨e, he, hfg, _⟩ | ⟨i, hi, hh⟩
    · rw [hfg]
      exact hs e he
    · obtain ⟨hu, hx⟩ := mem_sat.mp hh
      exact ⟨i, mem_sat.mpr ⟨hu, (hp i hi).symm.trans hx⟩⟩

theorem heat_eq (k : ℕ) (hb : ∀ i ∈ layer G J o 1, b i = c i) :
    heat F I (initial F I o L b) (rules F I o k L) x y =
      heat G J (initial G J o L c) (rules G J o k L) x y := by
  simp only [heat, h.valid, h.sat_small, h.cell_eq k hb]

end Trim

end

end

end Papers.arxiv_2611_05981.Reveal
