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

public import Papers.HeineShephard.Reduction.Radix.Recovery

/-!
# The opening tiles in (6.7)

Halava and Salo (arXiv:2612.09469v2, §§2–3) take k = d − 1 ≥ 47.
With their binary code, two initial copies of 00 in the long top word
already force the required restriction. The argument works with any
binary suffix in the last tile. It uses no tag-system simulation.
-/

@[expose] public section

namespace Papers.HeineShephard.Arithmetic.Radix.HalavaSalo

open Machines VolumePolynomials

/-- Upper words in the tile order B, D, C, A. The code for b is (00)ᵏ0110. -/
def top (k : ℕ) : Tiles :=
  let b := List.replicate (2 * k) false ++ [false, true, true, false]
  ![b, b, [false, true], [false, true]]

/-- Lower words, with u the encoded appendant after dropping its final b. -/
def bottom (u : List Bool) : Tiles :=
  ![[false, true, true, false], [false, false], [false, false],
    [false, true, true, false] ++ u]

variable {k : ℕ} {u : List Bool}

/-- D alone cannot match. -/
theorem first_ne (k : ℕ) (u : List Bool) : top k 1 ≠ bottom u 1 := by
  intro h
  have he := congrArg List.length h
  simp [top, bottom] at he

/-- Every solution starts with D and has a second tile other than B. -/
theorem opening (hk : 2 ≤ k) {w : Digits} (h : IsPCPSolution (top k) (bottom u) w) :
    ∃ a t, w = 1 :: a :: t ∧ a ≠ 0 := by
  obtain ⟨hw, he⟩ := h
  have hn : 2 * k = 4 + (2 * k - 4) := by omega
  have hp : List.replicate (2 * k) false =
      false :: false :: false :: false :: List.replicate (2 * k - 4) false :=
    (congrArg (fun m => List.replicate m false) hn).trans (List.replicate_add _ _ _)
  cases w with
  | nil => exact (hw rfl).elim
  | cons i w =>
    cases w with
    | nil =>
      fin_cases i <;> simp [spell, top, bottom, hp] at he
    | cons j w =>
      refine ⟨j, w, ?_⟩
      fin_cases i <;> fin_cases j <;>
        first | exact ⟨rfl, by decide⟩ | simp [spell, top, bottom, hp] at he

/-- The extra prefix restriction in (6.7) does not change satisfiability. -/
theorem match_iff (hk : 2 ≤ k) (u : List Bool) :
    Match (top k) (bottom u) ↔ ∃ w, IsPCPSolution (top k) (bottom u) w := by
  constructor
  · rintro ⟨w, _, he⟩
    exact ⟨1 :: w, List.cons_ne_nil _ _, he⟩
  · rintro ⟨w, hw⟩
    obtain ⟨a, t, rfl, ha⟩ := opening hk hw
    exact ⟨a :: t, by simpa using ha, hw.2⟩

/-- The cubic for these four pairs is realizable exactly in the absence
of an ordinary, unrestricted PCP solution. -/
theorem cubic_iff (hk : 2 ≤ k) (u : List Bool) :
    T (top k) (bottom u) ∈ VolumeLocus 17 3 ↔
      ¬ ∃ w, IsPCPSolution (top k) (bottom u) w := by
  rw [T_iff, match_iff hk]

end Papers.HeineShephard.Arithmetic.Radix.HalavaSalo
