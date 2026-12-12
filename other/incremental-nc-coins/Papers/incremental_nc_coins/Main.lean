/-
Copyright (c) 2026 Marc Duponcheel and Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marc Duponcheel, Luc Duponcheel
-/
module

public import Papers.incremental_nc_coins.Defs

import Papers.incremental_nc_coins.Families
import Papers.incremental_nc_coins.SmallCases

/-!
# Main Existence Theorems for Incremental Cyclic Latin Squares and $(n,q)$-Queens

Combines Families $F_1$–$F_4$ (`Families.lean`), the small cyclic witnesses `n ∈ {8, 9, 15, 21}`
and non-cyclic witnesses `n ∈ {4, 6}` (`SmallCases.lean`), and the sublevel-set representation
theorem (`Defs.lean`) to establish full existence for all `n ≥ 4`.

## Main theorems

- `exists_cyclic_incremental_latinSquare` (**Theorem 2**): for every `n ≥ 4` with `n ≠ 4 ∧ n ≠ 6`,
  there exists a column permutation `σ : Equiv.Perm (Fin n)` such that `cyclicLatinSquare σ` is
  a cyclic incremental `LatinSquare (Fin n)`.
- `exists_incremental_latinSquare` (**Theorem 3**): for every `n ≥ 4`, there exists an incremental
  `LatinSquare (Fin n)`.
- `exists_incremental_latinSquare_representing_nqQueens` (**Theorem 4**): for every `n ≥ 4`, there
  exists an incremental `LatinSquare (Fin n)` whose strict sublevel sets `queensFromSquare q L`
  are valid $(n,q)$-queens solutions for all `1 ≤ q ≤ n`.
-/

namespace Papers.incremental_nc_coins

public section

variable {n : ℕ}

/-- **Theorem 2:** For every `n ≥ 4` with `n ≠ 4 ∧ n ≠ 6`, there exists a column permutation
`σ : Equiv.Perm (Fin n)` whose `PaperLib` `cyclicLatinSquare σ : LatinSquare (Fin n)` is cyclic
and incremental. -/
theorem exists_cyclic_incremental_latinSquare (hn : n ≥ 4) (hne : n ≠ 4 ∧ n ≠ 6) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) := by
  have hmod :
      (n % 6 = 1 ∨ n % 6 = 5) ∨
      ((n % 6 = 2 ∨ n % 6 = 4) ∧ (n = 8 ∨ n ≥ 10)) ∨
      (n % 6 = 3 ∧ (n = 9 ∨ n = 15 ∨ n = 21 ∨ n ≥ 27)) ∨
      (n % 6 = 0 ∧ n ≥ 12) := by omega
  rcases hmod with h1 | ⟨h2, h8 | h10⟩ | ⟨h3, h9 | h15 | h21 | h27⟩ | ⟨h4, h12⟩
  · exact case_fam1 h1
  · subst h8; exact case8
  · exact case_fam2 h2 h10
  · subst h9; exact case9
  · subst h15; exact case15
  · subst h21; exact case21
  · exact case_fam3 h3 h27
  · exact case_fam4 h4 h12

/-- **Theorem 3:** For every `n ≥ 4`, there exists an incremental `LatinSquare (Fin n)`. -/
theorem exists_incremental_latinSquare (hn : n ≥ 4) :
    ∃ L : LatinSquare (Fin n), IsIncremental L := by
  by_cases h4 : n = 4
  · subst h4
    exact ⟨sqr4, isIncremental_sqr4⟩
  · by_cases h6 : n = 6
    · subst h6
      exact ⟨sqr6, isIncremental_sqr6⟩
    · obtain ⟨σ, _, hinc⟩ := exists_cyclic_incremental_latinSquare hn ⟨h4, h6⟩
      exact ⟨cyclicLatinSquare σ, hinc⟩

/-- **Theorem 4:** For every `n ≥ 4`, there exists an incremental `LatinSquare (Fin n)` whose
strict sublevel sets `queensFromSquare q L` are $(n,q)$-queens solutions for all `1 ≤ q ≤ n`. -/
theorem exists_incremental_latinSquare_representing_nqQueens (hn : n ≥ 4) :
    ∃ L : LatinSquare (Fin n),
      IsIncremental L ∧
      ∀ q : ℕ, 1 ≤ q ∧ q ≤ n → IsNQQueensSol q (queensFromSquare q L) := by
  obtain ⟨L, hinc⟩ := exists_incremental_latinSquare hn
  exact ⟨L, hinc, fun _ hq => incremental_latinSquare_represents_nqQueens L hinc hq⟩

end

end Papers.incremental_nc_coins
