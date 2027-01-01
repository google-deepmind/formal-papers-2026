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

public import Papers.HeineShephard.Decidability.Guarded.Blocks

/-!
# From a rectangular array to the positional guard

The entry at row i of column j occurs at j + di. Its successor has
residue i + j + 1 modulo d − 1. This translates a separate restriction
on each track into a single invariant of the serialized appendant.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Undecidability

variable {d s : ℕ} {T : Fin d → List TagLetter}

/-- Conditions on the prescribed columns of a single long appendant. -/
structure Layout (d s : ℕ) (T : Fin d → List TagLetter) : Prop where
  /-- The deletion width allows both variants of each block. -/
  wide : 48 ≤ d
  /-- The number of rows suffices for startup. -/
  tall : d + 2 ≤ s
  /-- The whole length must be one modulo d − 1. -/
  residue : ∃ a : ℕ, s = a * (d - 1) + 1
  /-- Every column has s entries. -/
  length : ∀ j, (T j).length = s
  /-- The startup letter in the top row. -/
  first : ∀ j : Fin d, j.val = d - 2 → (T j)[0]? = some .c
  /-- No other c lies on the forbidden diagonal. -/
  safe : ∀ (j : Fin d) (i : ℕ), (T j)[i]? = some .c →
    (i + j.val + 1) % (d - 1) = 0 → i = 0 ∧ j.val = d - 2
  /-- The last column ends in b. -/
  last : ∀ j : Fin d, j.val = d - 1 → (T j)[s - 1]? = some .b

/-- All but the final b of the long appendant. -/
def body (d s : ℕ) (T : Fin d → List TagLetter) : List TagLetter :=
  (weaveTracks d s T).dropLast

namespace Layout

theorem serial_length (d s : ℕ) (T : Fin d → List TagLetter) :
    (weaveTracks d s T).length = d * s := by simp [weaveTracks]

theorem read (h : Layout d s T) (j : Fin d) {i : ℕ} (hi : i < s) :
    (weaveTracks d s T)[j.val + d * i]? = (T j)[i]? := by
  have hd : 0 < d := by have := h.wide; omega
  have hb : j.val + d * i < (weaveTracks d s T).length := by
    rw [serial_length]
    exact (Nat.add_lt_add_right j.isLt _).trans_le
      (by rw [Nat.add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left d hi)
  have hi' : i < (T j).length := by rwa [h.length]
  rw [List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hi']
  simp only [weaveTracks, List.getElem_map, List.getElem_range,
    Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt j.isLt, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  rw [List.getI_eq_getElem _ (by simp), List.getElem_ofFn]
  exact congrArg some (List.getI_eq_getElem _ hi')

theorem restore (h : Layout d s T) :
    body d s T ++ [TagLetter.b] = weaveTracks d s T := by
  have hd := h.wide
  have hs := h.tall
  have hl : (weaveTracks d s T).getLast? = some .b := by
    rw [List.getLast?_eq_getElem?, serial_length]
    let j : Fin d := ⟨d - 1, by omega⟩
    have hex : d * s - 1 = j.val + d * (s - 1) := by
      change d * s - 1 = d - 1 + d * (s - 1)
      rw [Nat.mul_sub, Nat.mul_one]
      have := Nat.mul_le_mul_left d (show 1 ≤ s by omega)
      omega
    rw [hex, h.read j (by omega), h.last j rfl]
  obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.mp hl
  simp [body, hu]

theorem size (d s : ℕ) (T : Fin d → List TagLetter) : (body d s T).length = d * s - 1 := by
  rw [body, List.length_dropLast, serial_length]

theorem track (h : Layout d s T) (j : Fin d) : Track d s j.val (body d s T) (T j) :=
  ⟨h.length _, fun i hi => by rw [h.restore, h.read j hi]⟩

/-- The diagonal restriction survives the rotation of the last b. -/
theorem valid (h : Layout d s T) : Valid (d - 1) (body d s T) := by
  have hd := h.wide
  have hs := h.tall
  have hd' : 0 < d := by omega
  have hsize : d < d * s := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < s by omega) hd'
  refine ⟨by omega, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := h.residue
    refine ⟨s + a, by omega, ?_⟩
    rw [size, Nat.add_mul, Nat.mul_sub, Nat.mul_one, Nat.mul_comm s d]
    have := Nat.mul_le_mul_right s (show 1 ≤ d from hd')
    omega
  · let j : Fin d := ⟨d - 2, by omega⟩
    have hj : d - 1 - 1 = j.val + d * 0 := by simp [j, Nat.sub_sub]
    rw [body, List.getElem?_dropLast, serial_length,
      ite_eq_left (by omega), hj, h.read j (by omega)]
    exact h.first _ rfl
  · intro l hl hle
    rw [size] at hle
    let m := l * (d - 1) - 1
    have hl' : 2 * (d - 1) ≤ l * (d - 1) := Nat.mul_le_mul_right _ hl
    have hm : m + 1 = l * (d - 1) := by unfold m; omega
    let j : Fin d := ⟨m % d, Nat.mod_lt _ hd'⟩
    let i := m / d
    have hi : i < s := (Nat.div_lt_iff_lt_mul hd').mpr (by rw [Nat.mul_comm]; omega)
    have hj : j.val + d * i = m := Nat.mod_add_div _ _
    change (weaveTracks d s T).dropLast[m]? = _
    rw [List.getElem?_dropLast, serial_length, ite_eq_left (by omega), ← hj, h.read j hi]
    have hit : i < (T j).length := by rwa [h.length]
    rw [List.getElem?_eq_getElem hit]
    cases he : (T j)[i] with
    | b => rfl
    | c =>
      have he' : (T j)[i]? = some .c := List.getElem?_eq_some_iff.mpr ⟨hit, he⟩
      have hm' : (i + j.val + 1) % (d - 1) = 0 := by
        have hprod : d * i = i + (d - 1) * i := by
          rw [Nat.sub_mul, Nat.one_mul]
          have := Nat.mul_le_mul_right i hd'
          omega
        rw [← Nat.add_mul_mod_self_left _ _ i, show i + j.val + 1 + (d - 1) * i = m + 1 by
          omega, hm, Nat.mul_mod_left]
      obtain ⟨hi0, hj0⟩ := h.safe j i he' hm'
      rw [hi0, Nat.mul_zero] at hj
      omega

end Layout

end Papers.HeineShephard.Machines.Guarded
