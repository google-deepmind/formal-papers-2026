/-
Copyright (c) 2026 Marc Duponcheel and Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marc Duponcheel, Luc Duponcheel
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import PaperLib.Combinatorics.LatinSquare.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Basic

/-!
# Incremental Cyclic Latin Squares and $(n,q)$-Queens Solutions

Core definitions and general reductions for incremental cyclic Latin squares built on top of
`PaperLib.Combinatorics.LatinSquare.Basic` (`IsLatinSquare`, `LatinSquare`, `LatinSquare.add`,
`LatinSquare.isotopicMap`).

## Main declarations

- `IsCyclic`: cyclic shift invariance along rows of a table `L : Fin n → Fin n → Fin n`.
- `IsIncremental`: every row, column, sum-diagonal, and diff-diagonal strict sublevel set
  `{(i, j) | (L i j).val < q}` has cardinality at most `q` for all `1 ≤ q ≤ n`.
- `cyclicLatinSquare`: bundled `LatinSquare (Fin n)` obtained by column-permuting the additive
  Cayley square `LatinSquare.add (Fin n)`.
- `cyclicLatinSquare_eq_isotopicMap_add`: identifies `cyclicLatinSquare σ` with
  `(LatinSquare.add (Fin n)).isotopicMap (Equiv.refl _) σ.symm (Equiv.refl _)`.
- `IsNQQueensSol` and `queensFromSquare`: $(n,q)$-queens solutions and sublevel-set extraction.
- `incremental_latinSquare_represents_nqQueens`: every incremental `LatinSquare (Fin n)` represents
  $(n,q)$-queens solutions for all `1 ≤ q ≤ n`.
- `diags_ok_of_le_and_inj` and `exists_cyclic_incremental_of_majorants`: the injective-majorization
  principle reducing diagonal bounds to pointwise lower-bound majorants.
-/

namespace Papers.incremental_nc_coins

open Finset Function Nat

public section

variable {n : ℕ}

/-! ### Indices, diagonals, and threshold slices -/

/-- Sum-diagonal index `i + j` of a board cell `(i, j)`. -/
@[expose] def sumOf : Fin n × Fin n → ℕ
  | (i, j) => i.val + j.val

@[simp] lemma sumOf_mk (i j : Fin n) : sumOf (i, j) = i.val + j.val := rfl

/-- Difference-diagonal index `i - j` of a board cell `(i, j)`. -/
@[expose] def diffOf : Fin n × Fin n → ℤ
  | (i, j) => (i.val : ℤ) - (j.val : ℤ)

@[simp] lemma diffOf_mk (i j : Fin n) : diffOf (i, j) = (i.val : ℤ) - (j.val : ℤ) := rfl

/-- Strict sublevel cells of a square `L` below threshold `q` within a decidable slice `P`. -/
@[expose] def subLevelSlice (q : ℕ) (L : Fin n → Fin n → Fin n)
    (P : Fin n × Fin n → Prop) [DecidablePred P] : Finset (Fin n × Fin n) :=
  univ.filter fun (i, j) => P (i, j) ∧ (L i j).val < q

/-- Strict sublevel cells in row `i`. -/
@[expose] def subLevelRow (q : ℕ) (L : Fin n → Fin n → Fin n) (i : Fin n) :
    Finset (Fin n × Fin n) :=
  subLevelSlice q L fun (r, _) => r = i

/-- Strict sublevel cells in column `j`. -/
@[expose] def subLevelCol (q : ℕ) (L : Fin n → Fin n → Fin n) (j : Fin n) :
    Finset (Fin n × Fin n) :=
  subLevelSlice q L fun (_, c) => c = j

/-- Strict sublevel cells on sum-diagonal `i + j = s`. -/
@[expose] def subLevelSDiag (q : ℕ) (L : Fin n → Fin n → Fin n) (s : ℕ) :
    Finset (Fin n × Fin n) :=
  subLevelSlice q L fun ij => sumOf ij = s

/-- Strict sublevel cells on difference-diagonal `i - j = d`. -/
@[expose] def subLevelDDiag (q : ℕ) (L : Fin n → Fin n → Fin n) (d : ℤ) :
    Finset (Fin n × Fin n) :=
  subLevelSlice q L fun ij => diffOf ij = d

/-! ### Cyclic, incremental, and $(n,q)$-queens predicates -/

/-- Increment a `Fin n` index by `m` modulo `n`. -/
@[expose] def incrIdx (i : Fin n) (m : ℕ) : Fin n :=
  ⟨(i.val + m) % n, mod_lt _ i.pos⟩

/-- A square `L : Fin n → Fin n → Fin n` is *cyclic* if incrementing the row index by `1` modulo
`n` increments every entry by `1` modulo `n`. -/
@[expose] def IsCyclic (L : Fin n → Fin n → Fin n) : Prop :=
  ∀ i j : Fin n, (L (incrIdx i 1) j).val = ((L i j).val + 1) % n

/-- Row capacity bound at threshold `q`. -/
@[expose] def RowsIncOk (q : ℕ) (L : Fin n → Fin n → Fin n) : Prop :=
  ∀ i : Fin n, #(subLevelRow q L i) ≤ q

/-- Column capacity bound at threshold `q`. -/
@[expose] def ColsIncOk (q : ℕ) (L : Fin n → Fin n → Fin n) : Prop :=
  ∀ j : Fin n, #(subLevelCol q L j) ≤ q

/-- Sum-diagonal capacity bound at threshold `q`. -/
@[expose] def SDiagsIncOk (q : ℕ) (L : Fin n → Fin n → Fin n) : Prop :=
  ∀ s : ℕ, #(subLevelSDiag q L s) ≤ q

/-- Difference-diagonal capacity bound at threshold `q`. -/
@[expose] def DDiagsIncOk (q : ℕ) (L : Fin n → Fin n → Fin n) : Prop :=
  ∀ d : ℤ, #(subLevelDDiag q L d) ≤ q

/-- A square `L : Fin n → Fin n → Fin n` is *incremental* if for every `1 ≤ q ≤ n`, every row,
column, sum-diagonal, and difference-diagonal contains at most `q` entries strictly below `q`. -/
structure IsIncremental (L : Fin n → Fin n → Fin n) : Prop where
  /-- Every row sublevel slice has cardinality at most `q`. -/
  rows_ok : ∀ q : ℕ, 1 ≤ q ∧ q ≤ n → RowsIncOk q L
  /-- Every column sublevel slice has cardinality at most `q`. -/
  cols_ok : ∀ q : ℕ, 1 ≤ q ∧ q ≤ n → ColsIncOk q L
  /-- Every sum-diagonal sublevel slice has cardinality at most `q`. -/
  sDiags_ok : ∀ q : ℕ, 1 ≤ q ∧ q ≤ n → SDiagsIncOk q L
  /-- Every difference-diagonal sublevel slice has cardinality at most `q`. -/
  dDiags_ok : ∀ q : ℕ, 1 ≤ q ∧ q ≤ n → DDiagsIncOk q L

/-- Shifted Cayley square induced by a column function `f : Fin n → Fin n`. -/
@[expose] def cyclicSquare (f : Fin n → Fin n) : Fin n → Fin n → Fin n :=
  fun i j => incrIdx i (f j).val

/-- A set of board cells `qns` is an *$(n,q)$-queens solution* if it has cardinality `n * q` and
every row, column, sum-diagonal, and difference-diagonal contains at most `q` cells of `qns`. -/
structure IsNQQueensSol (q : ℕ) (qns : Finset (Fin n × Fin n)) : Prop where
  /-- Total number of queens equals `n * q`. -/
  card_ok : #qns = n * q
  /-- Every row contains at most `q` queens. -/
  rows_ok : ∀ i : Fin n, #(qns.filter fun (r, _) => r = i) ≤ q
  /-- Every column contains at most `q` queens. -/
  cols_ok : ∀ j : Fin n, #(qns.filter fun (_, c) => c = j) ≤ q
  /-- Every sum-diagonal contains at most `q` queens. -/
  sDiags_ok : ∀ s : ℕ, #(qns.filter fun ij => sumOf ij = s) ≤ q
  /-- Every difference-diagonal contains at most `q` queens. -/
  dDiags_ok : ∀ d : ℤ, #(qns.filter fun ij => diffOf ij = d) ≤ q

/-- Strict sublevel set of cells `{(i, j) | (L i j).val < q}` extracted from a square `L`. -/
@[expose] def queensFromSquare (q : ℕ) (L : Fin n → Fin n → Fin n) :
    Finset (Fin n × Fin n) :=
  univ.filter fun (i, j) => (L i j).val < q

/-! ### Split-modulo helper for linear arithmetic -/

/-- Conditional subtraction equivalent to `(i + cf j) % n` when `cf j < n`, enabling linear
arithmetic reasoning via `omega`. -/
@[expose] def splitMod (cf : Fin n → ℕ) : Fin n × Fin n → ℕ
  | (i, j) =>
    if i.val + cf j < n then i.val + cf j
    else i.val + cf j - n

lemma mod_eq_splitMod (cf : Fin n → ℕ) (i j : Fin n) (hcf : cf j < n) :
    (i.val + cf j) % n = splitMod cf (i, j) := by
  dsimp only [splitMod]
  split_ifs with hlt
  · exact mod_eq_of_lt hlt
  · have h1 : n ≤ i.val + cf j := by omega
    have h2 : i.val + cf j - n < n := by omega
    rw [mod_eq_sub_mod h1, mod_eq_of_lt h2]

lemma splitMod_prop (cf : Fin n → ℕ) (i j : Fin n) :
    (i.val + cf j < n ∧ splitMod cf (i, j) = i.val + cf j) ∨
    (i.val + cf j ≥ n ∧ splitMod cf (i, j) = i.val + cf j - n) := by
  dsimp only [splitMod]
  split_ifs <;> omega

/-! ### Cyclic Latin squares via `PaperLib.Combinatorics.LatinSquare.Basic` -/

lemma isCyclic_cyclicSquare (f : Fin n → Fin n) :
    IsCyclic (cyclicSquare f) := by
  intro i j
  dsimp only [cyclicSquare, incrIdx]
  rw [mod_add_mod, mod_add_mod]
  congr 1
  omega

lemma isLatinSquare_cyclicSquare (f : Fin n → Fin n) (hf : Bijective f) :
    IsLatinSquare (cyclicSquare f) := by
  let cf : Fin n → ℕ := fun j => (f j).val
  have hval : ∀ i j : Fin n, (cyclicSquare f i j).val = splitMod cf (i, j) :=
    fun i j => mod_eq_splitMod cf i j (f j).isLt
  constructor
  · intro i
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq => ?_, rfl⟩
    have h12 : splitMod cf (i, j₁) = splitMod cf (i, j₂) := by
      simpa only [hval] using congrArg Fin.val heq
    have hc1 : cf j₁ < n := (f j₁).isLt
    have hc2 : cf j₂ < n := (f j₂).isLt
    have hv1 := splitMod_prop cf i j₁
    have hv2 := splitMod_prop cf i j₂
    have hcf : cf j₁ = cf j₂ := by omega
    exact hf.injective (Fin.ext (by simpa only [cf] using hcf))
  · intro j
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i₁ i₂ heq => ?_, rfl⟩
    have h12 : splitMod cf (i₁, j) = splitMod cf (i₂, j) := by
      simpa only [hval] using congrArg Fin.val heq
    have hc : cf j < n := (f j).isLt
    have hv1 := splitMod_prop cf i₁ j
    have hv2 := splitMod_prop cf i₂ j
    exact Fin.ext (by omega)

/-- Bundled `PaperLib` `LatinSquare (Fin n)` induced by a column permutation `σ`. -/
@[expose] def cyclicLatinSquare (σ : Equiv.Perm (Fin n)) : LatinSquare (Fin n) where
  toFun := cyclicSquare σ
  row_bijective := (isLatinSquare_cyclicSquare σ σ.bijective).1
  col_bijective := (isLatinSquare_cyclicSquare σ σ.bijective).2

@[simp]
lemma cyclicLatinSquare_apply (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    cyclicLatinSquare σ i j = cyclicSquare σ i j := rfl

lemma isCyclic_cyclicLatinSquare (σ : Equiv.Perm (Fin n)) :
    IsCyclic (cyclicLatinSquare σ) :=
  isCyclic_cyclicSquare σ

/-- Every cyclic Latin square `cyclicLatinSquare σ` is the column-permuted isotope of the
additive Cayley square `LatinSquare.add (Fin n)` from `PaperLib`. -/
theorem cyclicLatinSquare_eq_isotopicMap_add [NeZero n] (σ : Equiv.Perm (Fin n)) :
    cyclicLatinSquare σ =
      (LatinSquare.add (Fin n)).isotopicMap (Equiv.refl _) σ.symm (Equiv.refl _) := by
  ext i j
  simp [cyclicLatinSquare, cyclicSquare, incrIdx, LatinSquare.isotopicMap, LatinSquare.add,
    Fin.val_add]

/-- Every cyclic `LatinSquare (Fin n)` with `n > 0` is `cyclicLatinSquare σ` for a unique
column permutation `σ` (namely its `0`-th row). -/
theorem exists_perm_of_isCyclic (hn : 0 < n) (L : LatinSquare (Fin n)) (hcyc : IsCyclic L) :
    ∃ σ : Equiv.Perm (Fin n), L = cyclicLatinSquare σ := by
  let i0 : Fin n := ⟨0, hn⟩
  let σ : Equiv.Perm (Fin n) := L.rowEquiv i0
  refine ⟨σ, ?_⟩
  ext i j
  dsimp only [cyclicLatinSquare, cyclicSquare, incrIdx]
  have hrow : ∀ r : ℕ, (hr : r < n) →
      (L ⟨r, hr⟩ j).val = (r + (L i0 j).val) % n := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hi0 : (⟨0, hr⟩ : Fin n) = i0 := rfl
      rw [hi0, zero_add, mod_eq_of_lt (L i0 j).isLt]
    | succ r ih =>
      intro hr
      have hrlt : r < n := by omega
      have hstep := hcyc ⟨r, hrlt⟩ j
      have hmod : (r + 1) % n = r + 1 := mod_eq_of_lt hr
      have hidx : incrIdx ⟨r, hrlt⟩ 1 = ⟨r + 1, hr⟩ :=
        Fin.ext (by simpa only [incrIdx] using hmod)
      rw [hidx, ih hrlt, mod_add_mod] at hstep
      rw [hstep]
      congr 1
      omega
  simpa [σ, LatinSquare.rowEquiv_def] using hrow i.val i.isLt

/-! ### Incremental Latin squares represent $(n,q)$-queens solutions -/

section SublevelCard

variable {q : ℕ} {L : Fin n → Fin n → Fin n} (hq : 1 ≤ q ∧ q ≤ n)
include hq

lemma card_filter_lt_of_bijective (f : Fin n → Fin n) (hf : Bijective f) :
    #(univ.filter fun i : Fin n => (f i).val < q) = q := by
  have hcard : #(univ.filter fun i : Fin n => (f i).val < q) = #(range q) := by
    apply card_bij (fun i _ => (f i).val)
    · intro i hi
      rw [mem_filter] at hi
      exact mem_range.mpr hi.2
    · intro j₁ _ j₂ _ heq
      exact hf.injective (Fin.ext heq)
    · intro m hm
      rw [mem_range] at hm
      obtain ⟨i, hi⟩ := hf.surjective ⟨m, by omega⟩
      refine ⟨i, ?_, congrArg Fin.val hi⟩
      rw [mem_filter]
      exact ⟨mem_univ i, by rw [hi]; exact hm⟩
  rw [hcard, card_range]

lemma slice_card_eq
    (P : Fin n × Fin n → Prop) [DecidablePred P]
    (emb : Fin n → Fin n × Fin n)
    (proj : Fin n × Fin n → Fin n)
    (hleft : ∀ i, proj (emb i) = i)
    (hiff : ∀ ij, P ij ↔ emb (proj ij) = ij)
    (hbij : Bijective (fun i => let (r, c) := emb i; L r c)) :
    #(subLevelSlice q L P) = q := by
  have hcard :
      #(subLevelSlice q L P) =
        #(univ.filter fun i : Fin n => (let (r, c) := emb i; L r c).val < q) := by
    apply card_bij (fun ij _ => proj ij)
    · intro (r, c) hij
      rw [subLevelSlice, mem_filter] at hij
      obtain ⟨_, hp, hlt⟩ := hij
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have heq := (hiff (r, c)).mp hp
      simpa only [heq] using hlt
    · intro ij₁ h1 ij₂ h2 heq
      rw [subLevelSlice, mem_filter] at h1 h2
      obtain ⟨_, hp1, _⟩ := h1
      obtain ⟨_, hp2, _⟩ := h2
      rw [← (hiff ij₁).mp hp1, ← (hiff ij₂).mp hp2, heq]
    · intro i hi
      rw [mem_filter] at hi
      obtain ⟨_, hlt⟩ := hi
      refine ⟨emb i, ?_, hleft i⟩
      rw [subLevelSlice, mem_filter]
      exact ⟨mem_univ _, (hiff (emb i)).mpr (congrArg emb (hleft i)), hlt⟩
  rw [hcard, card_filter_lt_of_bijective hq _ hbij]

lemma latin_row_card_eq (hlat : IsLatinSquare L) (i : Fin n) :
    #(subLevelRow q L i) = q := by
  rcases hlat with ⟨hrow, _⟩
  exact slice_card_eq hq (fun (r, _) => r = i) (fun j => (i, j)) Prod.snd
    (fun _ => rfl)
    (fun (r, c) => ⟨fun h => Prod.ext h.symm rfl, fun h => (congrArg Prod.fst h).symm⟩)
    (hrow i)

lemma latin_col_card_eq (hlat : IsLatinSquare L) (j : Fin n) :
    #(subLevelCol q L j) = q := by
  rcases hlat with ⟨_, hcol⟩
  exact slice_card_eq hq (fun (_, c) => c = j) (fun i => (i, j)) Prod.fst
    (fun _ => rfl)
    (fun (r, c) => ⟨fun h => Prod.ext rfl h.symm, fun h => (congrArg Prod.snd h).symm⟩)
    (hcol j)

end SublevelCard

/-- A Latin square is incremental if and only if its sum- and difference-diagonals satisfy the
threshold bound for all `1 ≤ q ≤ n`. -/
lemma isIncremental_iff_diags_of_isLatinSquare {L : Fin n → Fin n → Fin n}
    (hlat : IsLatinSquare L) :
    IsIncremental L ↔
      ∀ q : ℕ, 1 ≤ q ∧ q ≤ n → SDiagsIncOk q L ∧ DDiagsIncOk q L := by
  constructor
  · intro hinc q hq
    exact ⟨hinc.sDiags_ok q hq, hinc.dDiags_ok q hq⟩
  · intro hdiag
    refine ⟨fun q hq i => (latin_row_card_eq hq hlat i).le,
            fun q hq j => (latin_col_card_eq hq hlat j).le,
            fun q hq => (hdiag q hq).1,
            fun q hq => (hdiag q hq).2⟩

lemma queensFromSquare_filter_eq_subLevelSlice (q : ℕ) (L : Fin n → Fin n → Fin n)
    (P : Fin n × Fin n → Prop) [DecidablePred P] :
    (queensFromSquare q L).filter P = subLevelSlice q L P := by
  ext ⟨i, j⟩
  simp only [queensFromSquare, subLevelSlice, mem_filter, mem_univ, true_and, and_comm]

/-- **Theorem 1:** Every incremental `LatinSquare (Fin n)` represents $(n,q)$-queens solutions
`queensFromSquare q L` for all `1 ≤ q ≤ n`. -/
theorem incremental_latinSquare_represents_nqQueens
    (L : LatinSquare (Fin n)) (hinc : IsIncremental L)
    {q : ℕ} (hq : 1 ≤ q ∧ q ≤ n) :
    IsNQQueensSol q (queensFromSquare q L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    have hrow : ∀ i : Fin n, #((queensFromSquare q L).filter fun (r, _) => r = i) = q := by
      intro i
      rw [queensFromSquare_filter_eq_subLevelSlice]
      exact latin_row_card_eq hq L.isLatinSquare i
    simp [hrow]
  · intro i
    rw [queensFromSquare_filter_eq_subLevelSlice]
    exact hinc.rows_ok q hq i
  · intro j
    rw [queensFromSquare_filter_eq_subLevelSlice]
    exact hinc.cols_ok q hq j
  · intro s
    rw [queensFromSquare_filter_eq_subLevelSlice]
    exact hinc.sDiags_ok q hq s
  · intro d
    rw [queensFromSquare_filter_eq_subLevelSlice]
    exact hinc.dDiags_ok q hq d

/-! ### Injective-majorization principle -/

/-- **Injective-Majorization Lemma (arbitrary slice):** If `f ≤ L` pointwise and `f` is injective
on `{ij | P ij}`, then `#(subLevelSlice q L P) ≤ q` for every `q`. -/
lemma slice_ok_of_le_and_inj {q : ℕ} {L : Fin n → Fin n → Fin n}
    (P : Fin n × Fin n → Prop) [DecidablePred P] (f : Fin n × Fin n → ℕ)
    (hle : ∀ i j : Fin n, f (i, j) ≤ (L i j).val)
    (hinj : ∀ ij₁ ij₂ : Fin n × Fin n, P ij₁ → P ij₂ → f ij₁ = f ij₂ → ij₁ = ij₂) :
    #(subLevelSlice q L P) ≤ q := by
  calc #(subLevelSlice q L P)
    _ ≤ #(range q) := by
      apply card_le_card_of_injOn f
      · intro (i, j) hij
        rw [mem_coe, subLevelSlice, mem_filter] at hij
        obtain ⟨_, _, hlt⟩ := hij
        rw [mem_coe, mem_range]
        have := hle i j
        omega
      · intro ij₁ h1 ij₂ h2 hfeq
        rw [mem_coe, subLevelSlice, mem_filter] at h1 h2
        obtain ⟨_, hp1, _⟩ := h1
        obtain ⟨_, hp2, _⟩ := h2
        exact hinj ij₁ ij₂ hp1 hp2 hfeq
    _ = q := card_range q

/-- **Injective-Majorization Principle (diagonals):** Majorants `fs, fd ≤ L` injective along
sum- and difference-diagonals certify diagonal bounds for all `1 ≤ q ≤ n`. -/
lemma diags_ok_of_le_and_inj {L : Fin n → Fin n → Fin n}
    (fs fd : Fin n × Fin n → ℕ)
    (hsle : ∀ i j : Fin n, fs (i, j) ≤ (L i j).val)
    (hdle : ∀ i j : Fin n, fd (i, j) ≤ (L i j).val)
    (hsinj : ∀ ij₁ ij₂ : Fin n × Fin n, sumOf ij₁ = sumOf ij₂ → fs ij₁ = fs ij₂ → ij₁ = ij₂)
    (hdinj : ∀ ij₁ ij₂ : Fin n × Fin n, diffOf ij₁ = diffOf ij₂ → fd ij₁ = fd ij₂ → ij₁ = ij₂) :
    ∀ q : ℕ, 1 ≤ q ∧ q ≤ n → SDiagsIncOk q L ∧ DDiagsIncOk q L := by
  intro q _hq
  refine ⟨fun s => ?_, fun d => ?_⟩
  · apply slice_ok_of_le_and_inj (fun ij => sumOf ij = s) fs hsle
    intro ij₁ ij₂ h1 h2 hfeq
    exact hsinj ij₁ ij₂ (h1.trans h2.symm) hfeq
  · apply slice_ok_of_le_and_inj (fun ij => diffOf ij = d) fd hdle
    intro ij₁ ij₂ h1 h2 hfeq
    exact hdinj ij₁ ij₂ (h1.trans h2.symm) hfeq

lemma cell_ext_of_sum {i₁ j₁ i₂ j₂ : Fin n} (hs : sumOf (i₁, j₁) = sumOf (i₂, j₂))
    (hj : j₁.val = j₂.val) : (i₁, j₁) = (i₂, j₂) := by
  simp only [sumOf_mk] at hs
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hj)

lemma cell_ext_of_diff {i₁ j₁ i₂ j₂ : Fin n} (hd : diffOf (i₁, j₁) = diffOf (i₂, j₂))
    (hj : j₁.val = j₂.val) : (i₁, j₁) = (i₂, j₂) := by
  simp only [diffOf_mk] at hd
  exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hj)

/-- Master existence reduction: six obligations on a column function `cf : Fin n → ℕ` and
diagonal majorants `fs, fd` yield a column permutation `σ : Equiv.Perm (Fin n)` whose
`PaperLib` `cyclicLatinSquare σ` is cyclic and incremental. -/
lemma exists_cyclic_incremental_of_majorants
    (cf : Fin n → ℕ)
    (fs fd : Fin n × Fin n → ℕ)
    (hcflt : ∀ j : Fin n, cf j < n)
    (hcfinj : ∀ j₁ j₂ : Fin n, cf j₁ = cf j₂ → j₁ = j₂)
    (hsle : ∀ i j : Fin n, fs (i, j) ≤ splitMod cf (i, j))
    (hdle : ∀ i j : Fin n, fd (i, j) ≤ splitMod cf (i, j))
    (hsinj : ∀ ij₁ ij₂ : Fin n × Fin n, sumOf ij₁ = sumOf ij₂ → fs ij₁ = fs ij₂ → ij₁ = ij₂)
    (hdinj : ∀ ij₁ ij₂ : Fin n × Fin n, diffOf ij₁ = diffOf ij₂ → fd ij₁ = fd ij₂ → ij₁ = ij₂) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) := by
  let f : Fin n → Fin n := fun j => ⟨cf j, hcflt j⟩
  have hbij : Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun j₁ j₂ heq => hcfinj j₁ j₂ (congrArg Fin.val heq), rfl⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hbij
  have hval : ∀ i j : Fin n,
      (cyclicLatinSquare σ i j).val = splitMod cf (i, j) := by
    intro i j
    simp only [cyclicLatinSquare_apply, cyclicSquare, σ, Equiv.ofBijective_apply, incrIdx, f]
    exact mod_eq_splitMod cf i j (hcflt j)
  have hinc : IsIncremental (cyclicLatinSquare σ) := by
    rw [isIncremental_iff_diags_of_isLatinSquare (cyclicLatinSquare σ).isLatinSquare]
    exact diags_ok_of_le_and_inj fs fd
      (fun i j => by rw [hval i j]; exact hsle i j)
      (fun i j => by rw [hval i j]; exact hdle i j)
      hsinj hdinj
  exact ⟨σ, isCyclic_cyclicLatinSquare σ, hinc⟩

end

end Papers.incremental_nc_coins
