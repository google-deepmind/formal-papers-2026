/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2611_30220.BinarySplitting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical merging and subadditivity

Proposition 20 of Pratik Patil, *Quantum Subentropy: Subadditivity and Sharp Bounds on
Discrimination Error* (arXiv:2611.30220v1), Section 5.1. Adapted from the author's Lean companion.

Binary splitting bounds the effect of merging a group of rows. Grouping by the fibers of a label
map gives monotonicity for arbitrary row merges, and transposition gives the column case.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2611_30220.ClassicalSSA

variable {I J : Type*} [Fintype J]

/-- The reciprocal product `L_t` on a finite vector. -/
@[expose] def kernel {D : Type*} [Fintype D] (t : ℝ) (w : D → ℝ) : ℝ := ∏ i, factor t (w i)

/-- Total mass in row `i`. -/
@[expose] def rowMass (p : I → J → ℝ) (i : I) : ℝ := ∑ j, p i j

/-- Total mass in column `j` over the rows in `s`. -/
@[expose] def colMass (s : Finset I) (p : I → J → ℝ) (j : J) : ℝ := ∑ i ∈ s, p i j

/-- Total mass of the subtable consisting of the rows in `s`. -/
@[expose] def mass (s : Finset I) (p : I → J → ℝ) : ℝ := ∑ i ∈ s, rowMass p i

/-- The reciprocal product of the row sums in the subtable. -/
@[expose] def rows (t : ℝ) (s : Finset I) (p : I → J → ℝ) : ℝ := ∏ i ∈ s, factor t (rowMass p i)

/-- The reciprocal product of the column sums in the subtable. -/
@[expose] def cols (t : ℝ) (s : Finset I) (p : I → J → ℝ) : ℝ := kernel t (colMass s p)

/-- The reciprocal product of all entries in the subtable. -/
@[expose] def cells (t : ℝ) (s : Finset I) (p : I → J → ℝ) : ℝ := ∏ i ∈ s, kernel t (p i)

theorem sum_colMass (s : Finset I) (p : I → J → ℝ) : (∑ j, colMass s p j) = mass s p :=
  Finset.sum_comm

theorem row_nonneg {p : I → J → ℝ} (hp : ∀ i j, 0 ≤ p i j) (i : I) : 0 ≤ rowMass p i :=
  Finset.sum_nonneg fun j _ ↦ hp i j

omit [Fintype J] in
theorem col_nonneg {p : I → J → ℝ} (hp : ∀ i j, 0 ≤ p i j) (s : Finset I) (j : J) :
    0 ≤ colMass s p j := Finset.sum_nonneg fun i _ ↦ hp i j

theorem kernel_pos {D : Type*} [Fintype D] {t : ℝ} (ht : 0 ≤ t) {w : D → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 < kernel t w := Finset.prod_pos fun i _ ↦ factor_pos ht (hw i)

private theorem collapse_rows {u v a x y d : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hxd : x ≤ d) (h : x + y ≤ a + d) :
    u * y - u * a ≤ v * d - v * x := by
  linarith only [mul_le_mul_of_nonneg_left h hu,
    mul_le_mul_of_nonneg_right huv (sub_nonneg.mpr hxd)]

/-- Collapsing the old rows to one can only decrease the deficit.
Here u and v are the cell and row products of the rows left untouched. -/
private theorem collapse_old {t : ℝ} (ht : 0 ≤ t) (s : Finset I) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (i : I)
    (ih : rows t s p + cols t s p ≤ cells t s p + factor t (mass s p)) :
    kernel t (p i) * cols t s p - kernel t (p i) * cells t s p ≤
      factor t (rowMass p i) * factor t (mass s p) - factor t (rowMass p i) * rows t s p :=
  collapse_rows (kernel_pos ht (hp i)).le (refinement ht Finset.univ _ (hp i))
    (refinement ht s _ (row_nonneg hp)) ih

private theorem insert_row_formulas [DecidableEq I] (t : ℝ) (p : I → J → ℝ)
    (i : I) (s : Finset I) (hi : i ∉ s) :
    rows t (insert i s) p = factor t (rowMass p i) * rows t s p ∧
    cols t (insert i s) p = kernel t (fun j ↦ p i j + colMass s p j) ∧
    cells t (insert i s) p = kernel t (p i) * cells t s p ∧
    mass (insert i s) p = rowMass p i + mass s p := by
  have hcol : colMass (insert i s) p = fun j ↦ p i j + colMass s p j := by
    funext j
    simp [colMass, hi]
  simp [rows, cols, cells, mass, hcol, hi]

theorem table_subadditivity {t : ℝ} (ht : 0 ≤ t) (s : Finset I) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) :
    rows t s p + cols t s p ≤ cells t s p + factor t (mass s p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rows, cols, cells, mass, colMass, kernel]
  | @insert i s hi ih =>
    have hc := collapse_old ht s p hp i ih
    have hs : kernel t (fun j ↦ p i j + colMass s p j) - kernel t (p i) * cols t s p ≤
        factor t (rowMass p i + mass s p) - factor t (rowMass p i) * factor t (mass s p) := by
      simpa only [cols, kernel, rowMass, sum_colMass] using
        binary_splitting ht Finset.univ (p i) (colMass s p) (hp i) (col_nonneg hp s)
    obtain ⟨hrows, hcols, hcells, hmass⟩ := insert_row_formulas t p i s hi
    rw [hrows, hcols, hcells, hmass]
    linarith only [hs, hc]

/-- Merging all rows in s to one, with the rows in r left separate:
the cell-product gain is at most the row-product gain. The column sums
and the total mass are identical on the two sides of the merge. -/
theorem row_merging {t : ℝ} (ht : 0 ≤ t) (s r : Finset I) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) :
    cells t r p * cols t s p - cells t r p * cells t s p ≤
      rows t r p * factor t (mass s p) - rows t r p * rows t s p := by
  apply collapse_rows (Finset.prod_nonneg fun i _ ↦ (kernel_pos ht (hp i)).le) _
    (refinement ht s _ (row_nonneg hp)) (table_subadditivity ht s p hp)
  exact Finset.prod_le_prod₀ (fun i _ ↦ (kernel_pos ht (hp i)).le)
    (fun i _ ↦ refinement ht Finset.univ _ (hp i))

omit [Fintype J] in
/-- The same merge for a group of columns, written in the transposed table. -/
theorem column_merging [Fintype I] {t : ℝ} (ht : 0 ≤ t) (s r : Finset J) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) :
    let q := fun j i ↦ p i j
    cells t r q * cols t s q - cells t r q * cells t s q ≤
      rows t r q * factor t (mass s q) - rows t r q * rows t s q :=
  row_merging ht s r _ (fun j i ↦ hp i j)

theorem table_subadditivity_strict {t : ℝ} (ht : 0 < t) (s : Finset I) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hrow : varies s (rowMass p))
    (hcol : varies Finset.univ (colMass s p)) :
    rows t s p + cols t s p < cells t s p + factor t (mass s p) := by
  classical
  rcases hrow with ⟨i, hi, l, hl, hli, hai, hal⟩
  rcases hcol with ⟨j, hj, k, hk, hkj, hbj, hbk⟩
  let r := s.erase i
  have hir : i ∉ r := Finset.notMem_erase i s
  have he : s = insert i r := (Finset.insert_erase hi).symm
  have hr : 0 < mass r p := hal.trans_le (Finset.single_le_sum
    (fun l (_ : l ∈ r) ↦ row_nonneg hp l) (Finset.mem_erase.mpr ⟨hli, hl⟩))
  have hcolsum : colMass s p = fun j ↦ p i j + colMass r p j := by
    conv_lhs => rw [he]
    funext j
    simp [colMass, hir]
  rw [hcolsum] at hbj hbk
  have hc := collapse_old ht.le r p hp i (table_subadditivity ht.le r p hp)
  have hs : kernel t (fun j ↦ p i j + colMass r p j) - kernel t (p i) * cols t r p <
      factor t (rowMass p i + mass r p) - factor t (rowMass p i) * factor t (mass r p) := by
    simpa only [cols, kernel, rowMass, sum_colMass] using
      binary_splitting_strict ht Finset.univ (p i) (colMass r p) (hp i) (col_nonneg hp r)
        hai ((sum_colMass r p).symm ▸ hr) hj hk hkj hbj hbk
  obtain ⟨hrows, hcols, hcells, hmass⟩ := insert_row_formulas t p i r hir
  rw [he, hrows, hcols, hcells, hmass]
  linarith only [hc, hs]

variable [Fintype I]

/-- The deficit in Proposition 20 for the full table. -/
@[expose] def tableDeficit (t : ℝ) (p : I → J → ℝ) : ℝ :=
  cells t Finset.univ p + factor t (mass Finset.univ p) -
    rows t Finset.univ p - cols t Finset.univ p

/-- The definition of the deficit written with the entries and marginal sums of the paper. -/
theorem tableDeficit_eq (t : ℝ) (p : I → J → ℝ) :
    tableDeficit t p =
      (1 + t * ∑ i, ∑ j, p i j)⁻¹ + (∏ i, ∏ j, (1 + t * p i j)⁻¹) -
        (∏ i, (1 + t * ∑ j, p i j)⁻¹) - ∏ j, (1 + t * ∑ i, p i j)⁻¹ := by
  simp only [tableDeficit, cells, kernel, rows, cols, rowMass, colMass, mass, factor,
    mul_comm _ t]
  rw [add_comm]

/-- Equation (36), for a table of arbitrary nonnegative mass. -/
theorem table_subadditivity_eq36 {t : ℝ} (ht : 0 ≤ t) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) :
    (∏ i, (1 + t * ∑ j, p i j)⁻¹) + (∏ j, (1 + t * ∑ i, p i j)⁻¹) ≤
      (∏ i, ∏ j, (1 + t * p i j)⁻¹) + (1 + t * ∑ i, ∑ j, p i j)⁻¹ := by
  simpa only [cells, rows, cols, kernel, rowMass, colMass, mass, factor, mul_comm _ t] using
    table_subadditivity ht Finset.univ p hp

theorem table_deficit_nonnegative {t : ℝ} (ht : 0 ≤ t) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) : 0 ≤ tableDeficit t p := by
  unfold tableDeficit
  linarith only [table_subadditivity ht Finset.univ p hp]

-- For one group of rows these are the row, column, cell and total-mass products.
private structure ProductBounds (x y a d : ℝ) : Prop where
  pos : 0 < a
  ax : a ≤ x
  ay : a ≤ y
  xd : x ≤ d
  yd : y ≤ d
  le : x + y ≤ a + d

private theorem bounds_for_table {t : ℝ} (ht : 0 ≤ t) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) :
    ProductBounds (rows t Finset.univ p) (cols t Finset.univ p)
      (cells t Finset.univ p) (factor t (mass Finset.univ p)) := by
  have hy := refinement ht Finset.univ _ (col_nonneg hp Finset.univ)
  rw [sum_colMass] at hy
  refine ⟨Finset.prod_pos (fun i _ ↦ kernel_pos ht (hp i)), ?_, ?_,
    refinement ht Finset.univ _ (row_nonneg hp), hy, table_subadditivity ht Finset.univ p hp⟩
  · exact Finset.prod_le_prod₀ (fun i _ ↦ (kernel_pos ht (hp i)).le)
      (fun i _ ↦ refinement ht Finset.univ _ (hp i))
  · unfold cells cols kernel
    rw [Finset.prod_comm]
    exact Finset.prod_le_prod₀ (fun j _ ↦ (Finset.prod_pos fun i _ ↦ factor_pos ht (hp i j)).le)
      (fun j _ ↦ refinement ht Finset.univ _ (fun i ↦ hp i j))

/-- Strictness at positive parameter is equivalent to two positive entries in each marginal. -/
theorem table_deficit_pos_iff {t : ℝ} (ht : 0 < t) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) :
    0 < tableDeficit t p ↔
      (∃ i k, k ≠ i ∧ 0 < (∑ j, p i j) ∧ 0 < (∑ j, p k j)) ∧
      (∃ j l, l ≠ j ∧ 0 < (∑ i, p i j) ∧ 0 < (∑ i, p i l)) := by
  have h : 0 < tableDeficit t p ↔
      varies Finset.univ (rowMass p) ∧ varies Finset.univ (colMass Finset.univ p) := by
    unfold tableDeficit
    constructor
    · intro hpos
      have bounds := bounds_for_table ht.le p hp
      constructor
      · by_contra hn
        have he : rows t Finset.univ p = factor t (mass Finset.univ p) :=
          (refinement_eq_iff ht Finset.univ (rowMass p) (row_nonneg hp)).2 hn
        linarith only [hpos, he, bounds.ay]
      · by_contra hn
        have he : cols t Finset.univ p = factor t (mass Finset.univ p) := by
          simpa only [cols, kernel, sum_colMass] using
            (refinement_eq_iff ht Finset.univ _ (col_nonneg hp Finset.univ)).2 hn
        linarith only [hpos, he, bounds.ax]
    · rintro ⟨hr, hc⟩
      linarith only [table_subadditivity_strict ht Finset.univ p hp hr hc]
  simpa [varies, rowMass, colMass] using h

private theorem ProductBounds.mul {x y a d X Y A D : ℝ}
    (h : ProductBounds x y a d) (H : ProductBounds X Y A D) :
    ProductBounds (x * X) (y * Y) (a * A) (d * D) := by
  have hd := (h.pos.trans_le h.ax).trans_le h.xd
  have hD := (H.pos.trans_le H.ax).trans_le H.xd
  refine ⟨mul_pos h.pos H.pos, mul_le_mul h.ax H.ax H.pos.le (h.pos.trans_le h.ax).le,
    mul_le_mul h.ay H.ay H.pos.le (h.pos.trans_le h.ay).le,
    mul_le_mul h.xd H.xd (H.pos.trans_le H.ax).le hd.le,
    mul_le_mul h.yd H.yd (H.pos.trans_le H.ay).le hd.le, ?_⟩
  linarith only [mul_nonneg h.pos.le (sub_nonneg.mpr H.le),
    mul_nonneg (sub_nonneg.mpr h.ax) (sub_nonneg.mpr H.xd),
    mul_nonneg (sub_nonneg.mpr h.ay) (sub_nonneg.mpr H.yd),
    mul_nonneg (sub_nonneg.mpr h.le) hD.le]

private theorem bounds_for_groups {G : Type*} (s : Finset G) {x y a d : G → ℝ}
    (hs : ∀ g, ProductBounds (x g) (y g) (a g) (d g)) :
    ProductBounds (∏ g ∈ s, x g) (∏ g ∈ s, y g) (∏ g ∈ s, a g) (∏ g ∈ s, d g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      (show ProductBounds 1 1 1 1 from ⟨zero_lt_one, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)
  | @insert g s hg ih =>
    simpa only [Finset.prod_insert hg] using (hs g).mul ih

private theorem ProductBounds.mul_eq_extreme {x y a d X Y A D : ℝ}
    (h : ProductBounds x y a d) (H : ProductBounds X Y A D)
    (hr : x + y = a + d → x = d ∨ y = d) (hr' : X + Y = A + D → X = D ∨ Y = D)
    (he : x * X + y * Y = a * A + d * D) : x * X = d * D ∨ y * Y = d * D := by
  have hD := (H.pos.trans_le H.ax).trans_le H.xd
  -- These four nonnegative terms sum to the deficit of the product.
  have h₁ := mul_nonneg h.pos.le (sub_nonneg.mpr H.le)
  have h₂ := mul_nonneg (sub_nonneg.mpr h.ax) (sub_nonneg.mpr H.xd)
  have h₃ := mul_nonneg (sub_nonneg.mpr h.ay) (sub_nonneg.mpr H.yd)
  have h₄ := mul_nonneg (sub_nonneg.mpr h.le) hD.le
  have z₁ : a * (A + D - (X + Y)) = 0 := by linarith only [he, h₁, h₂, h₃, h₄]
  have z₂ : (x - a) * (D - X) = 0 := by linarith only [he, h₁, h₂, h₃, h₄]
  have z₃ : (y - a) * (D - Y) = 0 := by linarith only [he, h₁, h₂, h₃, h₄]
  have z₄ : (a + d - (x + y)) * D = 0 := by linarith only [he, h₁, h₂, h₃, h₄]
  have e := hr (sub_eq_zero.mp ((mul_eq_zero.mp z₄).resolve_right hD.ne')).symm
  have E := hr' (sub_eq_zero.mp ((mul_eq_zero.mp z₁).resolve_left h.pos.ne')).symm
  rcases e with e | e <;> rcases E with E | E
  · exact Or.inl (by rw [e, E])
  · rcases mul_eq_zero.mp z₂ with u | v
    · exact Or.inr (by rw [E, show y = d by linarith only [e, sub_eq_zero.mp u, h.ay, h.yd]])
    · exact Or.inl (by rw [e, sub_eq_zero.mp v])
  · rcases mul_eq_zero.mp z₃ with u | v
    · exact Or.inl (by rw [E, show x = d by linarith only [e, sub_eq_zero.mp u, h.ax, h.xd]])
    · exact Or.inr (by rw [e, sub_eq_zero.mp v])
  · exact Or.inr (by rw [e, E])

private theorem product_eq_extreme {B : Type*} (s : Finset B) {x y a d : B → ℝ}
    (hb : ∀ j, ProductBounds (x j) (y j) (a j) (d j))
    (hr : ∀ j, x j + y j = a j + d j → x j = d j ∨ y j = d j) :
    ((∏ j ∈ s, x j) + (∏ j ∈ s, y j) = (∏ j ∈ s, a j) + ∏ j ∈ s, d j) ↔
      (∏ j ∈ s, x j) = (∏ j ∈ s, d j) ∨ (∏ j ∈ s, y j) = ∏ j ∈ s, d j := by
  classical
  constructor
  · induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hb j).mul_eq_extreme (bounds_for_groups s hb) (hr j) ih
  · have H := bounds_for_groups s hb
    rintro (hx | hy)
    · linarith only [hx, H.le, H.ay]
    · linarith only [hy, H.le, H.ax]

private theorem prod_eq_all {B : Type*} [Fintype B] (x d : B → ℝ) (hx : ∀ j, 0 < x j)
    (hd : ∀ j, x j ≤ d j) : (∏ j, x j) = ∏ j, d j ↔ ∀ j, x j = d j := by
  constructor
  · intro he j
    by_contra hn
    exact (Finset.prod_lt_prod₀ (fun k _ ↦ hx k) (fun k _ ↦ hd k)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hd j) hn⟩).ne he
  · intro he
    rw [funext he]

/-- Multiplying the slice comparisons in Theorem 22 preserves the inequality. Equality at a
positive parameter requires the same outer marginal to be concentrated in every slice. -/
theorem slice_product_comparison {B : Type*} [Fintype B] {t : ℝ} (ht : 0 < t)
    (p : B → I → J → ℝ) (hp : ∀ b i j, 0 ≤ p b i j) :
    let s : Finset I := Finset.univ
    let x := fun b ↦ rows t s (p b)
    let y := fun b ↦ cols t s (p b)
    let a := fun b ↦ cells t s (p b)
    let d := fun b ↦ factor t (mass s (p b))
    ((∏ b, x b) + (∏ b, y b) ≤ (∏ b, a b) + ∏ b, d b) ∧
    (((∏ b, x b) + (∏ b, y b) = (∏ b, a b) + ∏ b, d b) ↔
      (∀ b, ¬ varies s (rowMass (p b))) ∨ (∀ b, ¬ varies Finset.univ (colMass s (p b)))) := by
  dsimp only
  have h := fun b ↦ bounds_for_table ht.le (p b) (hp b)
  have hrow b := refinement_eq_iff ht Finset.univ (rowMass (p b)) (row_nonneg (hp b))
  have hcol b := refinement_eq_iff ht Finset.univ _ (col_nonneg (hp b) Finset.univ)
  simp_rw [sum_colMass] at hcol
  have he b : rows t Finset.univ (p b) + cols t Finset.univ (p b) =
      cells t Finset.univ (p b) + factor t (mass Finset.univ (p b)) →
      rows t Finset.univ (p b) = factor t (mass Finset.univ (p b)) ∨
      cols t Finset.univ (p b) = factor t (mass Finset.univ (p b)) := by
    intro eq
    by_contra! hn
    exact (table_subadditivity_strict ht Finset.univ (p b) (hp b)
      (by by_contra hr; exact hn.1 ((hrow b).2 hr))
      (by by_contra hc; exact hn.2 ((hcol b).2 hc))).ne eq
  refine ⟨(bounds_for_groups Finset.univ h).le, (product_eq_extreme Finset.univ h he).trans ?_⟩
  rw [prod_eq_all _ _ (fun b ↦ (h b).pos.trans_le (h b).ax) (fun b ↦ (h b).xd),
    prod_eq_all _ _ (fun b ↦ (h b).pos.trans_le (h b).ay) (fun b ↦ (h b).yd)]
  exact or_congr (forall_congr' hrow) (forall_congr' hcol)

variable {G : Type*} [Fintype G]

/-- Replace the rows in each fiber of a label map by their sum. -/
@[expose] def mergeRows [DecidableEq G] (f : I → G) (p : I → J → ℝ) (g : G) (j : J) : ℝ :=
  ∑ i, if f i = g then p i j else 0

/-- The deficit decreases under row merging, including a single pair or any partition of rows. -/
theorem merge_rows_deficit [DecidableEq G] (f : I → G) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tableDeficit t (mergeRows f p) ∧ tableDeficit t (mergeRows f p) ≤ tableDeficit t p := by
  classical
  let q := mergeRows f p
  let w (g : G) (i : I) (j : J) := if f i = g then p i j else 0
  have hw (g i j) : 0 ≤ w g i j := by dsimp [w]; split <;> simp [hp]
  have hq (g j) : 0 ≤ q g j := Finset.sum_nonneg (fun i _ ↦ hw g i j)
  refine ⟨table_deficit_nonnegative ht q hq, ?_⟩
  have H := (bounds_for_groups Finset.univ (fun g ↦ bounds_for_table ht (w g) (hw g))).le
  have row_eq (g i) : rowMass (w g) i = if f i = g then rowMass p i else 0 := by
    by_cases hi : f i = g <;> simp [rowMass, w, hi]
  have cell_eq (g i) : kernel t (w g i) = if f i = g then kernel t (p i) else 1 := by
    by_cases hi : f i = g <;> simp [kernel, w, hi]
  have hrows : (∏ g, rows t Finset.univ (w g)) = rows t Finset.univ p := by
    unfold rows
    rw [Finset.prod_comm]
    simp [row_eq, apply_ite (factor t)]
  have hcells : (∏ g, cells t Finset.univ (w g)) = cells t Finset.univ p := by
    unfold cells
    rw [Finset.prod_comm]
    simp [cell_eq]
  have hcols : (∏ g, cols t Finset.univ (w g)) = cells t Finset.univ q := rfl
  have hg (g) : mass Finset.univ (w g) = rowMass q g := (sum_colMass _ _).symm
  have hproducts : rows t Finset.univ p + cells t Finset.univ q ≤
      cells t Finset.univ p + rows t Finset.univ q := by
    have hmerged : (∏ g, factor t (rowMass q g)) = rows t Finset.univ q := rfl
    simpa only [hrows, hcols, hcells, hg, hmerged] using H
  have hcol : colMass Finset.univ q = colMass Finset.univ p := by
    funext j
    simp only [colMass, q, mergeRows]
    rw [Finset.sum_comm]
    simp
  have hmass : mass Finset.univ q = mass Finset.univ p := by
    rw [← sum_colMass, hcol, sum_colMass]
  have hdifference : tableDeficit t p - tableDeficit t q =
      (cells t Finset.univ p + rows t Finset.univ q) -
        (rows t Finset.univ p + cells t Finset.univ q) := by
    unfold tableDeficit cols
    rw [hmass, hcol]
    ring
  exact sub_nonneg.mp (hdifference.symm ▸ sub_nonneg.mpr hproducts)

private theorem deficit_transpose (t : ℝ) (p : I → J → ℝ) :
    tableDeficit t (fun j i ↦ p i j) = tableDeficit t p := by
  simp only [tableDeficit, cells, kernel, mass, rows, cols, rowMass, colMass]
  rw [Finset.prod_comm (f := fun j i ↦ factor t (p i j)), Finset.sum_comm (f := fun j i ↦ p i j)]
  ring

/-- Replace the columns in each fiber of a label map by their sum. -/
@[expose] def mergeColumns [DecidableEq G] (f : J → G) (p : I → J → ℝ) (i : I) (g : G) : ℝ :=
  ∑ j, if f j = g then p i j else 0

/-- The deficit decreases under column merging. -/
theorem merge_columns_deficit [DecidableEq G] (f : J → G) (p : I → J → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ tableDeficit t (mergeColumns f p) ∧
      tableDeficit t (mergeColumns f p) ≤ tableDeficit t p := by
  have h := merge_rows_deficit f (fun j i ↦ p i j) (fun j i ↦ hp i j) ht
  rw [deficit_transpose t p] at h
  rw [← deficit_transpose t (mergeColumns f p)]
  exact h

end Papers.arxiv_2611_30220.ClassicalSSA
