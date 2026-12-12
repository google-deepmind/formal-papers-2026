/-
Copyright (c) 2026 Marc Duponcheel and Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marc Duponcheel, Luc Duponcheel
-/
module

public import Papers.incremental_nc_coins.Defs

import Mathlib.Data.Fintype.Card

/-!
# Small Cyclic Cases (`n ∈ {8, 9, 15, 21}`) and Non-Cyclic Witnesses (`n ∈ {4, 6}`)

Certifies the four small cyclic cases below the thresholds of Families $F_2$ and $F_3$
(`case8`, `case9`, `case15`, `case21`), and constructs explicit non-cyclic incremental
`PaperLib` `LatinSquare` witnesses `sqr4 : LatinSquare (Fin 4)` and `sqr6 : LatinSquare (Fin 6)`.
-/

namespace Papers.incremental_nc_coins

open Finset Nat

public section

variable {n : ℕ}

private local instance decidable_forall_cell {P : Fin n × Fin n → Prop} [DecidablePred P] :
    Decidable (∀ ij : Fin n × Fin n, P ij) :=
  decidable_of_iff (∀ i : Fin n, ∀ j : Fin n, P (i, j))
    ⟨fun h (i, j) => h i j, fun h i j => h (i, j)⟩

private lemma exists_cyclic_incremental_of_decide
    (cf : Fin n → ℕ)
    (fs fd : Fin n × Fin n → ℕ)
    (hall :
      (∀ j : Fin n, cf j < n) ∧
      (∀ j₁ j₂ : Fin n, j₁.val < j₂.val → cf j₁ ≠ cf j₂) ∧
      (∀ i j : Fin n, fs (i, j) ≤ splitMod cf (i, j)) ∧
      (∀ i j : Fin n, fd (i, j) ≤ splitMod cf (i, j)) ∧
      (∀ i₁ j₁ j₂ : Fin n,
        j₁.val < j₂.val → j₂.val ≤ sumOf (i₁, j₁) → ∀ h : sumOf (i₁, j₁) - j₂.val < n,
        fs (i₁, j₁) ≠ fs (⟨sumOf (i₁, j₁) - j₂.val, h⟩, j₂)) ∧
      (∀ i₁ j₁ j₂ : Fin n,
        j₁.val < j₂.val → ∀ h : i₁.val + j₂.val - j₁.val < n,
        fd (i₁, j₁) ≠ fd (⟨i₁.val + j₂.val - j₁.val, h⟩, j₂))) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) := by
  rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
  apply exists_cyclic_incremental_of_majorants cf fs fd h1
  · intro j₁ j₂ heq
    rcases lt_trichotomy j₁.val j₂.val with hlt | hval | hgt
    · exact absurd heq (h2 j₁ j₂ hlt)
    · exact Fin.ext hval
    · exact absurd heq.symm (h2 j₂ j₁ hgt)
  · exact h3
  · exact h4
  · intro (i₁, j₁) (i₂, j₂) hs hfeq
    apply cell_ext_of_sum hs; simp only [sumOf_mk] at hs
    rcases lt_trichotomy j₁.val j₂.val with hlt | hval | hgt
    · have hc2 : (⟨sumOf (i₁, j₁) - j₂.val, by simp only [sumOf_mk]; omega⟩, j₂) = (i₂, j₂) :=
        Prod.ext (Fin.ext (by simp only [sumOf_mk]; omega)) rfl
      rw [← hc2] at hfeq
      exact absurd hfeq (h5 i₁ j₁ j₂ hlt (by simp only [sumOf_mk]; omega) _)
    · exact hval
    · have hc1 : (⟨sumOf (i₂, j₂) - j₁.val, by simp only [sumOf_mk]; omega⟩, j₁) = (i₁, j₁) :=
        Prod.ext (Fin.ext (by simp only [sumOf_mk]; omega)) rfl
      rw [← hc1] at hfeq
      exact absurd hfeq.symm (h5 i₂ j₂ j₁ hgt (by simp only [sumOf_mk]; omega) _)
  · intro (i₁, j₁) (i₂, j₂) hd hfeq
    apply cell_ext_of_diff hd; simp only [diffOf_mk] at hd
    rcases lt_trichotomy j₁.val j₂.val with hlt | hval | hgt
    · have hc2 : (⟨i₁.val + j₂.val - j₁.val, by omega⟩, j₂) = (i₂, j₂) :=
        Prod.ext (Fin.ext (by dsimp only; omega)) rfl
      rw [← hc2] at hfeq
      exact absurd hfeq (h6 i₁ j₁ j₂ hlt _)
    · exact hval
    · have hc1 : (⟨i₂.val + j₁.val - j₂.val, by omega⟩, j₁) = (i₁, j₁) :=
        Prod.ext (Fin.ext (by dsimp only; omega)) rfl
      rw [← hc1] at hfeq
      exact absurd hfeq.symm (h6 i₂ j₂ j₁ hgt _)

/-! ### Small cyclic cases `n ∈ {8, 9, 15, 21}` -/

private def cf8 (j : Fin 8) : ℕ :=
  match j.val with
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 2 | 6 => 7 | _ => 5

private def cfs8 : Fin 8 × Fin 8 → ℕ
  | (i, j) =>
    match j.val with
    | 3 =>
      if i.val < 4 then i.val + 1
      else if i.val = 4 then 3
      else splitMod cf8 (i, j)
    | _ => splitMod cf8 (i, j)

private def cfd8 : Fin 8 × Fin 8 → ℕ
  | (i, j) =>
    match j.val with
    | 6 =>
      if i.val = 5 ∨ i.val = 6 then i.val - 5
      else if i.val = 7 then 5
      else splitMod cf8 (i, j)
    | _ => splitMod cf8 (i, j)

/-- Existence of an incremental cyclic `LatinSquare (Fin 8)`. -/
theorem case8 :
    ∃ σ : Equiv.Perm (Fin 8),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) :=
  exists_cyclic_incremental_of_decide cf8 cfs8 cfd8 (by decide)

private def cf9 (j : Fin 9) : ℕ :=
  match j.val with
  | 0 => 0 | 1 => 6 | 2 => 3 | 3 => 1 | 4 => 8 | 5 => 5 | 6 => 2 | 7 => 4 | _ => 7

private def cfs9 : Fin 9 × Fin 9 → ℕ
  | (i, j) =>
    match j.val with
    | 5 =>
      if i.val < 3 then i.val + 4
      else if i.val = 3 then 2
      else splitMod cf9 (i, j)
    | 6 =>
      if i.val < 2 then i.val
      else if i.val = 2 ∨ i.val = 3 then 2 * i.val - 3
      else splitMod cf9 (i, j)
    | _ => splitMod cf9 (i, j)

private def cfd9 : Fin 9 × Fin 9 → ℕ := splitMod cf9

/-- Existence of an incremental cyclic `LatinSquare (Fin 9)`. -/
theorem case9 :
    ∃ σ : Equiv.Perm (Fin 9),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) :=
  exists_cyclic_incremental_of_decide cf9 cfs9 cfd9 (by decide)

private def cf15 (j : Fin 15) : ℕ :=
  match j.val with
  | 0 => 0 | 1 => 3 | 2 => 6 | 3 => 9 | 4 => 12
  | 5 => 8 | 6 => 5 | 7 => 2 | 8 => 13 | 9 => 1
  | 10 => 4 | 11 => 7 | 12 => 10 | 13 => 14 | _ => 11

private def cfs15 : Fin 15 × Fin 15 → ℕ := splitMod cf15

private def cfd15 : Fin 15 × Fin 15 → ℕ
  | (i, j) =>
    let r := i.val
    match j.val with
    | 13 =>
      if r = 10 then 5
      else if 11 ≤ r ∧ r ≤ 14 then r - 8
      else splitMod cf15 (i, j)
    | 14 =>
      if r = 5 ∨ r = 6 then r - 5
      else if 7 ≤ r ∧ r ≤ 10 then r - 6
      else if r = 11 ∨ r = 12 ∨ r = 14 then 2
      else if r = 13 then 1
      else splitMod cf15 (i, j)
    | _ => splitMod cf15 (i, j)

/-- Existence of an incremental cyclic `LatinSquare (Fin 15)`. -/
theorem case15 :
    ∃ σ : Equiv.Perm (Fin 15),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) :=
  exists_cyclic_incremental_of_decide cf15 cfs15 cfd15 (by decide)

private def cf21 (j : Fin 21) : ℕ :=
  match j.val with
  | 0 => 0 | 1 => 18 | 2 => 15 | 3 => 12 | 4 => 9 | 5 => 6 | 6 => 3
  | 7 => 7 | 8 => 4 | 9 => 1 | 10 => 14 | 11 => 17 | 12 => 10 | 13 => 16
  | 14 => 2 | 15 => 5 | 16 => 11 | 17 => 8 | 18 => 20 | 19 => 13 | _ => 19

private def cfs21 : Fin 21 × Fin 21 → ℕ
  | (i, j) =>
    let r := i.val
    match j.val with
    | 7 => if r ≤ 12 then r + 6 else if r = 13 then 13 else splitMod cf21 (i, j)
    | 8 =>
      if r ≤ 7 then r + 3
      else if r ≤ 10 then r + 2
      else if r = 11 ∨ r = 13 then r + 1
      else if r = 12 then 9
      else splitMod cf21 (i, j)
    | 9 =>
      if r ≤ 7 then r
      else if r = 11 then 7
      else if r ≤ 13 then r - 2
      else splitMod cf21 (i, j)
    | 14 => if r = 6 then 6 else if r ≤ 9 then r + 1 else splitMod cf21 (i, j)
    | _ => splitMod cf21 (i, j)

private def cfd21 : Fin 21 × Fin 21 → ℕ
  | (i, j) =>
    let r := i.val
    match j.val with
    | 18 => if 16 ≤ r ∧ r ≤ 20 then r - 13 else splitMod cf21 (i, j)
    | 19 =>
      if 14 ≤ r ∧ r ≤ 16 then r - 14
      else if 17 ≤ r ∧ r ≤ 20 then r - 17
      else splitMod cf21 (i, j)
    | _ => splitMod cf21 (i, j)

/-- Existence of an incremental cyclic `LatinSquare (Fin 21)`. -/
theorem case21 :
    ∃ σ : Equiv.Perm (Fin 21),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) :=
  exists_cyclic_incremental_of_decide cf21 cfs21 cfd21 (by decide)

/-! ### Explicit non-cyclic incremental Latin squares for `n ∈ {4, 6}` -/

private lemma slice_ok_of_empty {q : ℕ} {L : Fin n → Fin n → Fin n}
    (P : Fin n × Fin n → Prop) [DecidablePred P] (hemp : ∀ i j, ¬ P (i, j)) :
    #(subLevelSlice q L P) ≤ q := by
  have hempty : subLevelSlice q L P = ∅ := by
    ext ⟨i, j⟩
    simp [subLevelSlice, hemp i j]
  rw [hempty, card_empty]
  exact Nat.zero_le q

private lemma isIncremental_of_decide {L : Fin n → Fin n → Fin n} (hlat : IsLatinSquare L)
    (hdiag :
      (∀ q : Fin n, ∀ s : Fin (2 * n - 1),
        #(subLevelSDiag (q.val + 1) L s.val) ≤ q.val + 1) ∧
      (∀ q : Fin n, ∀ d : Fin (2 * n - 1),
        #(subLevelDDiag (q.val + 1) L ((d.val : ℤ) - ((n : ℤ) - 1))) ≤ q.val + 1)) :
    IsIncremental L := by
  rcases hdiag with ⟨hsdiag, hddiag⟩
  rw [isIncremental_iff_diags_of_isLatinSquare hlat]
  intro q hq
  have hqeq : (⟨q - 1, by omega⟩ : Fin n).val + 1 = q := by dsimp; omega
  refine ⟨?_, ?_⟩
  · intro s
    by_cases hs : s < 2 * n - 1
    · simpa only [hqeq] using hsdiag ⟨q - 1, by omega⟩ ⟨s, hs⟩
    · exact slice_ok_of_empty _ (fun i j => by simp only [sumOf_mk]; omega)
  · intro d
    by_cases hd : -(n : ℤ) + 1 ≤ d ∧ d ≤ (n : ℤ) - 1
    · let dNat : ℕ := (d + ((n : ℤ) - 1)).toNat
      have hdlt : dNat < 2 * n - 1 := by omega
      have hdeq : ((dNat : ℤ) - ((n : ℤ) - 1)) = d := by omega
      rw [← hdeq]
      simpa only [hqeq] using hddiag ⟨q - 1, by omega⟩ ⟨dNat, hdlt⟩
    · exact slice_ok_of_empty _ (fun i j => by simp only [diffOf_mk]; omega)

/-- Entry lookup table for the order-`4` non-cyclic incremental Latin square. -/
@[expose] def sqr4Val : ℕ → ℕ → ℕ
  | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 1 | 0, _ => 3
  | 1, 0 => 1 | 1, 1 => 3 | 1, 2 => 2 | 1, _ => 0
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 3 | 2, _ => 1
  | _, 0 => 3 | _, 1 => 1 | _, 2 => 0 | _, _ => 2

/-- Underlying table of the non-cyclic incremental Latin square of order `4`. -/
@[expose] def sqr4Fun (i j : Fin 4) : Fin 4 :=
  ⟨sqr4Val i.val j.val % 4, mod_lt _ (by decide)⟩

/-- Bundled `PaperLib` `LatinSquare (Fin 4)` witness for `n = 4`. -/
@[expose] def sqr4 : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle (L := sqr4Fun) ⟨by decide, by decide⟩

/-- `sqr4` is an incremental Latin square. -/
theorem isIncremental_sqr4 : IsIncremental sqr4 :=
  isIncremental_of_decide sqr4.isLatinSquare (by decide)

/-- `sqr4` is not cyclic. -/
theorem not_isCyclic_sqr4 : ¬ IsCyclic sqr4 := by
  intro h
  have h00 := h 0 0
  revert h00
  decide

/-- Entry lookup table for the order-`6` non-cyclic incremental Latin square. -/
@[expose] def sqr6Val : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 5 | 0, _ => 4
  | 1, 0 => 3 | 1, 1 => 1 | 1, 2 => 4 | 1, 3 => 0 | 1, 4 => 2 | 1, _ => 5
  | 2, 0 => 4 | 2, 1 => 3 | 2, 2 => 5 | 2, 3 => 2 | 2, 4 => 1 | 2, _ => 0
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 5 | 3, 4 => 4 | 3, _ => 3
  | 4, 0 => 2 | 4, 1 => 5 | 4, 2 => 0 | 4, 3 => 4 | 4, 4 => 3 | 4, _ => 1
  | _, 0 => 5 | _, 1 => 4 | _, 2 => 3 | _, 3 => 1 | _, 4 => 0 | _, _ => 2

/-- Underlying table of the non-cyclic incremental Latin square of order `6`. -/
@[expose] def sqr6Fun (i j : Fin 6) : Fin 6 :=
  ⟨sqr6Val i.val j.val % 6, mod_lt _ (by decide)⟩

/-- Bundled `PaperLib` `LatinSquare (Fin 6)` witness for `n = 6`. -/
@[expose] def sqr6 : LatinSquare (Fin 6) :=
  LatinSquare.ofIsLatinRectangle (L := sqr6Fun) ⟨by decide, by decide⟩

/-- `sqr6` is an incremental Latin square. -/
theorem isIncremental_sqr6 : IsIncremental sqr6 :=
  isIncremental_of_decide sqr6.isLatinSquare (by decide)

/-- `sqr6` is not cyclic. -/
theorem not_isCyclic_sqr6 : ¬ IsCyclic sqr6 := by
  intro h
  have h00 := h 0 0
  revert h00
  decide

end

end Papers.incremental_nc_coins
