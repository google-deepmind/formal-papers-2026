/-
Copyright (c) 2026 Chunyang Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunyang Wang
-/
module

public import Papers.arxiv_2609_32357.TernaryParityGadget
public import Papers.arxiv_2609_32357.LocallyTestableCode
public import Papers.arxiv_2609_32357.Parity
import Papers.arxiv_2609_32357.LawTransfer
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Expanding homogeneous parity checks to distinct ternary tests

Each row has its own block of auxiliary coordinates. The systematic message coordinates
remain at the beginning of the block, and every ternary query uses three distinct positions.
-/

namespace Papers.arxiv_2609_32357

public section

noncomputable section

open scoped BigOperators

/-- Rows of homogeneous parity equations passed by the words of a systematic binary code. -/
structure ParityCheckSystem (n k m : ℕ) where
  /-- The original encoded words. -/
  code : BinaryCode n k
  /-- The original encoded words preserve the message prefix. -/
  systematic : code.Systematic
  /-- Variables with nonzero coefficients in each parity check. -/
  check : Fin m → Finset (Fin n)
  /-- A row uses at least one coordinate. -/
  check_nonempty : ∀ i, (check i).Nonempty
  /-- Every row vanishes on all codewords. -/
  check_passes : ∀ σ i, ∑ j ∈ check i, (if code.encode σ j then (1 : ZMod 2) else 0) = 0

namespace ParityCheckSystem

variable {n k m : ℕ}

/-- The size of a row as a positive successor. -/
abbrev rowSize (C : ParityCheckSystem n k m) (i : Fin m) : ℕ := (C.check i).card - 1 + 1

theorem rowSize_eq (C : ParityCheckSystem n k m) (i : Fin m) :
    C.rowSize i = (C.check i).card :=
  Nat.sub_add_cancel (Finset.card_pos.mpr (C.check_nonempty i))

/-- Enumerate the row support in increasing coordinate order. -/
def rowScope (C : ParityCheckSystem n k m) (i : Fin m) : Fin (C.rowSize i) ↪ Fin n :=
  ((C.check i).orderIsoOfFin (C.rowSize_eq i).symm).toEquiv.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

@[simp]
theorem rowScope_mem (C : ParityCheckSystem n k m) (i : Fin m) (j : Fin (C.rowSize i)) :
    C.rowScope i j ∈ C.check i :=
  ((C.check i).orderIsoOfFin (C.rowSize_eq i).symm j).property

theorem rowScope_onto (C : ParityCheckSystem n k m) (i : Fin m) {v : Fin n}
    (hv : v ∈ C.check i) : ∃ j, C.rowScope i j = v := by
  let e := ((C.check i).orderIsoOfFin (C.rowSize_eq i).symm).toEquiv
  exact ⟨e.symm ⟨v, hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩

theorem row_parity_iff (C : ParityCheckSystem n k m) (i : Fin m) (w : Fin n → Bool) :
    TernaryParityGadget.parity (C.rowScope i) w = false ↔
      ∑ j ∈ C.check i, (if w j then (1 : ZMod 2) else 0) = 0 := by
  rw [TernaryParityGadget.parity_eq_false_iff]
  have he : Finset.map (C.rowScope i) Finset.univ = C.check i := by
    ext j
    constructor
    · intro hj
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hj
      exact C.rowScope_mem i l
    · intro hj
      obtain ⟨l, hl⟩ := C.rowScope_onto i hj
      exact Finset.mem_map.mpr ⟨l, Finset.mem_univ _, hl⟩
  let f := fun j : Fin n => if w j then (1 : ZMod 2) else 0
  have hsum : (∑ j : Fin (C.rowSize i), f (C.rowScope i j)) = ∑ j ∈ C.check i, f j := by
    calc
      _ = ∑ j ∈ Finset.map (C.rowScope i) Finset.univ, f j := by rw [Finset.sum_map]
      _ = _ := congrArg (fun S : Finset (Fin n) => ∑ j ∈ S, f j) he
  change (∑ j : Fin (C.rowSize i), f (C.rowScope i j)) = 0 ↔ (∑ j ∈ C.check i, f j) = 0
  rw [hsum]

/-- The disjoint auxiliary blocks of the expanded code. -/
abbrev Auxiliary (C : ParityCheckSystem n k m) := Σ i : Fin m, Fin (C.rowSize i) ⊕ Fin 4

/-- All original and new coordinates of the expanded code. -/
abbrev Variable (C : ParityCheckSystem n k m) := Fin n ⊕ C.Auxiliary

/-- The expanded test occurrences, indexed by the row and the test within that row. -/
abbrev Query (C : ParityCheckSystem n k m) := Σ i : Fin m, TernaryParityGadget.Test (C.rowSize i)

private def coordinateEmbedding (C : ParityCheckSystem n k m) (i : Fin m) :
    TernaryParityGadget.Variable (Fin n) (C.rowSize i) ↪ C.Variable where
  toFun v := match v with
    | .inl u => .inl u
    | .inr u => .inr ⟨i, u⟩
  inj' := by
    rintro (u | u) (v | v) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · have h' : (⟨i, u⟩ : C.Auxiliary) = ⟨i, v⟩ := Sum.inr.inj h
      have he : u = v := @sigma_mk_injective (Fin m) (fun j => Fin (C.rowSize j) ⊕ Fin 4) i
        u v h'
      exact congrArg Sum.inr he

/-- Each expanded test reads three distinct global coordinates. -/
def ternaryQuery (C : ParityCheckSystem n k m) (t : C.Query) : Fin 3 ↪ C.Variable :=
  (TernaryParityGadget.test (C.rowScope t.1) t.2).trans (C.coordinateEmbedding t.1)

/-- The canonical values of all auxiliary coordinates in an expanded word. -/
def expandWord (C : ParityCheckSystem n k m) (w : Fin n → Bool) : C.Variable → Bool :=
  Sum.elim w (fun u => TernaryParityGadget.extend (C.rowScope u.1) w (Sum.inr u.2))

@[simp]
theorem expandWord_inl (C : ParityCheckSystem n k m) (w : Fin n → Bool) (j : Fin n) :
    C.expandWord w (Sum.inl j) = w j := by simp [expandWord]

private theorem expandWord_coordinateEmbedding (C : ParityCheckSystem n k m)
    (w : Fin n → Bool) (i : Fin m) :
    C.expandWord w ∘ C.coordinateEmbedding i = TernaryParityGadget.extend (C.rowScope i) w := by
  funext v
  cases v with
  | inl j =>
    change w j = TernaryParityGadget.extend (C.rowScope i) w (TernaryParityGadget.original j)
    exact (TernaryParityGadget.extend_original _ _ _).symm
  | inr j => rfl

theorem expandWord_passes (C : ParityCheckSystem n k m) (w : Fin n → Bool)
    (h : ∀ i, ∑ j ∈ C.check i, (if w j then (1 : ZMod 2) else 0) = 0) (t : C.Query) :
    (C.expandWord w (C.ternaryQuery t 0) ^^ C.expandWord w (C.ternaryQuery t 1) ^^
      C.expandWord w (C.ternaryQuery t 2)) = false := by
  have hp := TernaryParityGadget.passes_extend_of_parity ((C.row_parity_iff t.1 w).mpr (h t.1))
  have hq := hp t.2
  rw [← C.expandWord_coordinateEmbedding w t.1] at hq
  exact hq

/-- If all ternary tests in a row pass, the original word satisfies its equation and the
existing auxiliary coordinates of the row agree with the canonical expansion. -/
theorem row_of_all_queries_pass (C : ParityCheckSystem n k m) (i : Fin m) (w : C.Variable → Bool)
    (h : ∀ t : TernaryParityGadget.Test (C.rowSize i),
      (w (C.ternaryQuery ⟨i, t⟩ 0) ^^ w (C.ternaryQuery ⟨i, t⟩ 1) ^^
        w (C.ternaryQuery ⟨i, t⟩ 2)) = false) :
    (∑ j ∈ C.check i, (if w (Sum.inl j) then (1 : ZMod 2) else 0) = 0) ∧
      ∀ v : Fin (C.rowSize i) ⊕ Fin 4, w (Sum.inr ⟨i, v⟩) =
        C.expandWord (w ∘ Sum.inl) (Sum.inr ⟨i, v⟩) := by
  let y := w ∘ C.coordinateEmbedding i
  have hy : TernaryParityGadget.Passes (C.rowScope i) y := h
  obtain ⟨hzero, heq⟩ := TernaryParityGadget.parity_and_extend_of_passes hy
  exact ⟨(C.row_parity_iff i (w ∘ Sum.inl)).mp hzero, fun v => congrFun heq (Sum.inr v)⟩

private theorem original_queried_mem (C : ParityCheckSystem n k m) (t : C.Query) (j : Fin 3)
    {v : Fin n} (h : C.ternaryQuery t j = Sum.inl v) : v ∈ C.check t.1 := by
  let z := TernaryParityGadget.test (C.rowScope t.1) t.2 j
  change C.coordinateEmbedding t.1 z = Sum.inl v at h
  cases hz : z with
  | inl u =>
    have he : u = v := Sum.inl.inj (hz ▸ h)
    have hquery : TernaryParityGadget.test (C.rowScope t.1) t.2 j =
        TernaryParityGadget.original v := hz.trans (congrArg Sum.inl he)
    obtain ⟨l, hl⟩ := TernaryParityGadget.mem_scope_of_original_query _ _ _ _ hquery
    exact hl ▸ C.rowScope_mem t.1 l
  | inr u =>
    rw [hz] at h
    cases h

private theorem auxiliary_queried_row (C : ParityCheckSystem n k m) (t : C.Query) (j : Fin 3)
    {v : C.Auxiliary} (h : C.ternaryQuery t j = Sum.inr v) : t.1 = v.1 := by
  let z := TernaryParityGadget.test (C.rowScope t.1) t.2 j
  change C.coordinateEmbedding t.1 z = Sum.inr v at h
  cases hz : z with
  | inl u => rw [hz] at h; cases h
  | inr u => exact congrArg Sigma.fst (Sum.inr.inj (hz ▸ h))

/-- A bound on the new coordinates if every row reads at most `q` original coordinates. -/
theorem auxiliary_card_le (C : ParityCheckSystem n k m) (q : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) : Fintype.card C.Auxiliary ≤ (q + 4) * m := by
  simp only [Auxiliary, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]
  calc
    _ ≤ ∑ _i : Fin m, (q + 4) := Finset.sum_le_sum (fun i _ => by
      rw [C.rowSize_eq]
      exact Nat.add_le_add_right (hQ i) 4)
    _ = _ := by simp [Nat.mul_comm]

/-- A bound on the number of expanded test occurrences. -/
theorem query_card_le (C : ParityCheckSystem n k m) (q : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) : Fintype.card C.Query ≤ (q + 5) * m := by
  simp only [Query, TernaryParityGadget.Test, Fintype.card_sigma, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit]
  calc
    _ ≤ ∑ _i : Fin m, (q + 5) := Finset.sum_le_sum (fun i _ => by
      rw [C.rowSize_eq]
      have hh := hQ i
      omega)
    _ = _ := by simp [Nat.mul_comm]

/-- The original rows reading a specified coordinate. -/
@[expose] def incidentRows (C : ParityCheckSystem n k m) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun i => j ∈ C.check i

/-- Counting the nonempty row supports gives a bound on the number of original rows. -/
theorem rows_card_le (C : ParityCheckSystem n k m) (D : ℕ)
    (hD : ∀ v, (C.incidentRows v).card ≤ D) : m ≤ D * n := by
  classical
  have hsub : (Finset.univ : Finset (Fin m)) ⊆
      (Finset.univ : Finset (Fin n)).biUnion C.incidentRows := by
    intro i _
    obtain ⟨v, hv⟩ := C.check_nonempty i
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hv⟩⟩
  calc
    m = (Finset.univ : Finset (Fin m)).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ v : Fin n, (C.incidentRows v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v : Fin n, D := Finset.sum_le_sum fun v _ => hD v
    _ = _ := by simp [Nat.mul_comm]

private def auxiliaryCover (C : ParityCheckSystem n k m) (rows : Finset (Fin m)) :
    Finset C.Variable := rows.biUnion (fun i =>
      (Finset.univ : Finset (Fin (C.rowSize i) ⊕ Fin 4)).image (fun v => Sum.inr ⟨i, v⟩))

private theorem auxiliaryCover_card_le (C : ParityCheckSystem n k m) (q : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) (rows : Finset (Fin m)) :
    (C.auxiliaryCover rows).card ≤ (q + 4) * rows.card := by
  classical
  calc
    _ ≤ ∑ i ∈ rows, ((Finset.univ : Finset (Fin (C.rowSize i) ⊕ Fin 4)).image
        (fun v => (Sum.inr ⟨i, v⟩ : C.Variable))).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ rows, (q + 4) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.card_image_le.trans
      simpa only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, C.rowSize_eq] using
        Nat.add_le_add_right (hQ i) 4
    _ = _ := by simp [Nat.mul_comm]

/-- The expanded test occurrences rejected by a given word. -/
@[expose] def failedQueries (C : ParityCheckSystem n k m)
    (w : C.Variable → Bool) : Finset C.Query :=
  Finset.univ.filter fun t =>
    (w (C.ternaryQuery t 0) ^^ w (C.ternaryQuery t 1) ^^ w (C.ternaryQuery t 2)) ≠ false

private def failedQueryRows (C : ParityCheckSystem n k m) (w : C.Variable → Bool) :
    Finset (Fin m) := (C.failedQueries w).image Sigma.fst

/-- The original homogeneous rows which reject the word. -/
@[expose] def rejectedRows (C : ParityCheckSystem n k m) (w : Fin n → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i => (∑ j ∈ C.check i, (if w j then (1 : ZMod 2) else 0)) ≠ 0

theorem rejectedRows_card_le (C : ParityCheckSystem n k m) (w : C.Variable → Bool) :
    (C.rejectedRows (w ∘ Sum.inl)).card ≤ (C.failedQueries w).card := by
  classical
  have hsub : C.rejectedRows (w ∘ Sum.inl) ⊆ C.failedQueryRows w := by
    intro i hi
    have hbad := (Finset.mem_filter.mp hi).2
    by_contra h
    have hAll (t : TernaryParityGadget.Test (C.rowSize i)) :
        (w (C.ternaryQuery ⟨i, t⟩ 0) ^^ w (C.ternaryQuery ⟨i, t⟩ 1) ^^
          w (C.ternaryQuery ⟨i, t⟩ 2)) = false := by
      by_contra hh
      exact h (Finset.mem_image.mpr ⟨⟨i, t⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩)
    exact hbad (C.row_of_all_queries_pass i w hAll).1
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Repairing the auxiliary coordinates of a word costs only a constant per failed query. -/
theorem hammingDist_expandWord_le_failedQueries (C : ParityCheckSystem n k m) (q : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) (w : C.Variable → Bool) :
    hammingDist w (C.expandWord (w ∘ Sum.inl)) ≤ (q + 4) * (C.failedQueries w).card := by
  classical
  have hsub : (Finset.univ.filter fun z : C.Variable => w z ≠ C.expandWord (w ∘ Sum.inl) z) ⊆
      C.auxiliaryCover (C.failedQueryRows w) := by
    rintro (v | ⟨i, v⟩) hv
    · exact False.elim ((Finset.mem_filter.mp hv).2 (by simp))
    have hbad := (Finset.mem_filter.mp hv).2
    apply Finset.mem_biUnion.mpr
    refine ⟨i, ?_, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
    by_contra h
    have hAll (t : TernaryParityGadget.Test (C.rowSize i)) :
        (w (C.ternaryQuery ⟨i, t⟩ 0) ^^ w (C.ternaryQuery ⟨i, t⟩ 1) ^^
          w (C.ternaryQuery ⟨i, t⟩ 2)) = false := by
      by_contra hh
      exact h (Finset.mem_image.mpr ⟨⟨i, t⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩)
    exact hbad ((C.row_of_all_queries_pass i w hAll).2 v)
  exact (Finset.card_le_card hsub).trans <|
    (C.auxiliaryCover_card_le q hQ _).trans (Nat.mul_le_mul_left _ Finset.card_image_le)

/-- Changes to a codeword can only affect auxiliaries of rows reading a changed bit. -/
theorem hammingDist_expandWord_le (C : ParityCheckSystem n k m) (q D : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) (hD : ∀ v, (C.incidentRows v).card ≤ D)
    (x y : Fin n → Bool) : hammingDist (C.expandWord x) (C.expandWord y) ≤
      (1 + (q + 4) * D) * hammingDist x y := by
  classical
  let changed : Finset (Fin n) := Finset.univ.filter fun v => x v ≠ y v
  let rows := changed.biUnion C.incidentRows
  let sourceCover := changed.image (Sum.inl : Fin n → C.Variable)
  have hsub : (Finset.univ.filter fun z : C.Variable => C.expandWord x z ≠ C.expandWord y z) ⊆
      sourceCover ∪ C.auxiliaryCover rows := by
    rintro (v | ⟨i, v⟩) hv
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hv).2⟩,
        rfl⟩)
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨i, ?_, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
    by_contra h
    have hsame (l : Fin (C.rowSize i)) : x (C.rowScope i l) = y (C.rowScope i l) := by
      by_contra hh
      exact h (Finset.mem_biUnion.mpr ⟨C.rowScope i l,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.rowScope_mem i l⟩⟩)
    exact (Finset.mem_filter.mp hv).2
      (TernaryParityGadget.extend_auxiliary_eq (C.rowScope i) x y hsame v)
  have hr : rows.card ≤ D * changed.card := by
    calc
      _ ≤ ∑ v ∈ changed, (C.incidentRows v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ changed, D := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ sourceCover.card + (C.auxiliaryCover rows).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ changed.card + (q + 4) * (D * changed.card) :=
      Nat.add_le_add Finset.card_image_le ((C.auxiliaryCover_card_le q hQ _).trans
        (Nat.mul_le_mul_left _ hr))
    _ = _ := by change _ = (1 + (q + 4) * D) * changed.card; ring

private def rowQueries (C : ParityCheckSystem n k m) (i : Fin m) : Finset C.Query :=
  (Finset.univ : Finset (TernaryParityGadget.Test (C.rowSize i))).image (fun t => ⟨i, t⟩)

private theorem rowQueries_card_le (C : ParityCheckSystem n k m) (q : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) (i : Fin m) : (C.rowQueries i).card ≤ q + 5 := by
  apply Finset.card_image_le.trans
  simp only [Finset.card_univ, TernaryParityGadget.Test, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_unit, C.rowSize_eq]
  have hi := hQ i
  omega

/-- Expanded occurrences reading a specified coordinate. -/
@[expose] def queriesAt (C : ParityCheckSystem n k m) (v : C.Variable) : Finset C.Query :=
  Finset.univ.filter fun t => ∃ j : Fin 3, C.ternaryQuery t j = v

/-- An original coordinate may be read in any test of each incident row. A new coordinate
can be read only by tests of its own row. -/
theorem query_degree_le (C : ParityCheckSystem n k m) (q D : ℕ)
    (hQ : ∀ i, (C.check i).card ≤ q) (hD : ∀ v, (C.incidentRows v).card ≤ D)
    (hDpos : 1 ≤ D) (v : C.Variable) : (C.queriesAt v).card ≤ (q + 5) * D := by
  classical
  rcases v with v | v
  · let rows := C.incidentRows v
    have hsub : C.queriesAt (Sum.inl v) ⊆ rows.biUnion C.rowQueries := by
      intro t ht
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ht).2
      exact Finset.mem_biUnion.mpr ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        C.original_queried_mem t j hj⟩,
        Finset.mem_image.mpr ⟨t.2, Finset.mem_univ _, rfl⟩⟩
    calc
      _ ≤ (rows.biUnion C.rowQueries).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ rows, (C.rowQueries i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ rows, (q + 5) := Finset.sum_le_sum fun i _ => C.rowQueries_card_le q hQ i
      _ ≤ _ := by simpa [rows, Nat.mul_comm] using Nat.mul_le_mul_left (q + 5) (hD v)
  · have hsub : C.queriesAt (Sum.inr v) ⊆ C.rowQueries v.1 := by
      intro t ht
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ht).2
      have hrow := C.auxiliary_queried_row t j hj
      obtain ⟨i, t⟩ := t
      change i = v.1 at hrow
      subst i
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    calc
      _ ≤ (C.rowQueries v.1).card := Finset.card_le_card hsub
      _ ≤ q + 5 := C.rowQueries_card_le q hQ _
      _ ≤ (q + 5) * D := by simpa only [mul_one] using Nat.mul_le_mul_left (q + 5) hDpos

/-- Index the original coordinates first, followed by the new ones in any order. -/
def indexVariables (C : ParityCheckSystem n k m) :
    C.Variable ≃ Fin (n + Fintype.card C.Auxiliary) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin C.Auxiliary)).trans finSumFinEquiv

/-- Systematic encoding of the same messages by the expanded words. -/
def systematicTernaryTests (C : ParityCheckSystem n k m) :
    SystematicParityTests (n + Fintype.card C.Auxiliary) k (Fintype.card C.Query) where
  message_le := C.code.message_le.trans (Nat.le_add_right _ _)
  encode σ := C.expandWord (C.code.encode σ) ∘ C.indexVariables.symm
  test t := (C.ternaryQuery ((Fintype.equivFin C.Query).symm t)).trans C.indexVariables.toEmbedding
  systematic σ i := by
    have h : C.indexVariables (Sum.inl (Fin.castLE C.code.message_le i)) =
        Fin.castLE (C.code.message_le.trans (Nat.le_add_right n (Fintype.card C.Auxiliary))) i := by
      exact Fin.ext rfl
    simp only [Function.comp_apply, ← h, Equiv.symm_apply_apply, expandWord_inl]
    exact C.systematic σ i
  test_passes σ t := by
    simp only [Function.comp_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply]
    exact C.expandWord_passes (C.code.encode σ) (C.check_passes σ) _

theorem encode_indexVariables (C : ParityCheckSystem n k m) (σ : Fin k → Bool) :
    C.systematicTernaryTests.encode σ ∘ C.indexVariables = C.expandWord (C.code.encode σ) := by
  funext i
  simp [systematicTernaryTests, Function.comp_def]

/- `Fintype.card_congr` on the tested subset avoids counting any representative twice. -/
private theorem card_filter_reindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (P : X → Prop) (Q : Y → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x ↔ Q (e x)) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e h)

theorem failedTests_eq_failedQueries (C : ParityCheckSystem n k m)
    (w : Fin (n + Fintype.card C.Auxiliary) → Bool) :
    (C.systematicTernaryTests.failedTests w).card =
      (C.failedQueries (w ∘ C.indexVariables)).card := by
  unfold SystematicParityTests.failedTests failedQueries
  apply card_filter_reindex (Fintype.equivFin C.Query).symm
  intro t
  rfl

theorem testsAt_eq_queriesAt (C : ParityCheckSystem n k m)
    (j : Fin (n + Fintype.card C.Auxiliary)) :
    (C.systematicTernaryTests.testsAt j).card =
      (C.queriesAt (C.indexVariables.symm j)).card := by
  unfold SystematicParityTests.testsAt queriesAt
  apply card_filter_reindex (Fintype.equivFin C.Query).symm
  intro t
  simp only [systematicTernaryTests, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    ← Equiv.eq_symm_apply]

theorem hammingDist_indexVariables (C : ParityCheckSystem n k m)
    (x y : Fin (n + Fintype.card C.Auxiliary) → Bool) :
    hammingDist (x ∘ C.indexVariables) (y ∘ C.indexVariables) = hammingDist x y := by
  refine le_antisymm (hammingDist_restrict_le C.indexVariables.toEmbedding x y) ?_
  simpa [Function.comp_def] using hammingDist_restrict_le C.indexVariables.symm.toEmbedding
    (x ∘ C.indexVariables) (y ∘ C.indexVariables)

end ParityCheckSystem

end

end

end Papers.arxiv_2609_32357
