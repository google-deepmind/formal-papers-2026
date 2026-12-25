/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The lower bound theorem for cubical polytopes.
   arXiv:2612.40165v1, 24 December 2026.
   https://arxiv.org/abs/2612.40165v1
   The author retains copyright in the paper.
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Papers.arxiv_2612_40165.ConeSeven.Signs
public import Papers.arxiv_2612_40165.Geometry.Imports

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Triangular support coordinates for projected cubes

We use a seven-dimensional specialization of the deformed-cube idea of
Adin, Kalmanovich and Nevo. There are `r + 1` consecutive directions and
six anchor directions. For a fixed sign word the normal coordinates satisfy

`x₀ = y₀`,   `xᵢ₊₁ = pᵢ · z − ε σᵢ xᵢ`,   `zⱼ = yⱼ₊₁`.

These coordinates are linear in the seven entries of `y`, even when `ε`
vanishes. Only the construction of the exposed vertices requires `ε > 0`.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN

/-- Seven real coordinates for a support direction or a realized vertex. -/
abbrev Y := Fin 7 → ℝ
/-- The last six coordinates, corresponding to the anchors. -/
abbrev Z := Fin 6 → ℝ
/-- Positions in the recurrence, including the initial value. -/
abbrev Chain (r : ℕ) := Fin (r + 1)
/-- Chain positions together with the six independent anchors. -/
abbrev Index (r : ℕ) := Chain r ⊕ Fin 6
/-- A choice of sign at every chain position and anchor. -/
abbrev Word (r : ℕ) := Bits (Index r)
/-- Coefficients of the linear forms in the recurrence. -/
abbrev Rows (r : ℕ) := Fin r → Z
/-- The deformation parameter and the list of recurrence rows. -/
abbrev Params (r : ℕ) := ℝ × Rows r

variable {r : ℕ}

/-- The six anchor coordinates of a direction. -/
def tail (y : Y) : Z := fun j => y j.succ

/-- Prepend the initial chain entry to the anchor coordinates. -/
def vector (a : ℝ) (z : Z) : Y := Fin.cons a z

@[simp] theorem tail_vector (a : ℝ) (z : Z) : tail (vector a z) = z := by
  ext j
  simp [tail, vector]

@[simp] theorem vector_zero (a : ℝ) (z : Z) : vector a z 0 = a := rfl

theorem vector_tail (y : Y) : vector (y 0) (tail y) = y := Fin.cons_self_tail y

@[simp] theorem tail_zero : tail 0 = 0 := rfl

@[simp] theorem tail_add (x y : Y) : tail (x + y) = tail x + tail y := rfl

@[simp] theorem tail_smul (a : ℝ) (y : Y) : tail (a • y) = a • tail y := rfl

/-- Chain coordinates. Only values through index `r` are used. -/
def row (P : Params r) (s : Word r) (y : Y) : ℕ → ℝ
  | 0 => y 0
  | k + 1 =>
    if h : k < r then
      P.2 ⟨k, h⟩ ⬝ᵥ tail y - P.1 * signVal (s (.inl ⟨k, by omega⟩)) * row P s y k
    else 0

/-- Complete list of normal coordinates. -/
def value (P : Params r) (s : Word r) (y : Y) : Index r → ℝ
  | .inl i => row P s y i.val
  | .inr j => tail y j

@[simp] theorem row_zero (P : Params r) (s : Word r) (y : Y) : row P s y 0 = y 0 := rfl

theorem row_succ (P : Params r) (s : Word r) (y : Y) {k : ℕ} (hk : k < r) :
    row P s y (k + 1) = P.2 ⟨k, hk⟩ ⬝ᵥ tail y -
      P.1 * signVal (s (.inl ⟨k, by omega⟩)) * row P s y k := by
  rw [row, dite_eq_left hk]

@[simp] theorem value_left (P : Params r) (s : Word r) (y : Y) (i : Chain r) :
    value P s y (.inl i) = row P s y i.val := rfl

@[simp] theorem value_right (P : Params r) (s : Word r) (y : Y) (j : Fin 6) :
    value P s y (.inr j) = tail y j := rfl

theorem value_step (P : Params r) (s : Word r) (y : Y) (i : Fin r) :
    value P s y (.inl i.succ) = P.2 i ⬝ᵥ tail y -
      P.1 * signVal (s (.inl i.castSucc)) * value P s y (.inl i.castSucc) :=
  row_succ P s y i.isLt

theorem row_add (P : Params r) (s : Word r) (x y : Y) (k : ℕ) :
    row P s (x + y) k = row P s x k + row P s y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : k < r
    · simp only [row_succ _ _ _ h, tail_add, dotProduct_add, ih]
      ring
    simp [row, h]

theorem row_smul (P : Params r) (s : Word r) (a : ℝ) (x : Y) (k : ℕ) :
    row P s (a • x) k = a * row P s x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : k < r
    · simp only [row_succ _ _ _ h, tail_smul, dotProduct_smul, smul_eq_mul, ih]
      ring
    simp [row, h]

/-- Every row is a linear form in the independent coordinates. -/
def form (P : Params r) (s : Word r) (i : Index r) : Y →ₗ[ℝ] ℝ where
  toFun y := value P s y i
  map_add' x y := by
    cases i with
    | inl k => exact row_add _ _ _ _ _
    | inr j => rfl
  map_smul' a x := by
    cases i with
    | inl k => exact row_smul _ _ _ _ _
    | inr j => rfl

@[simp] theorem form_apply (P : Params r) (s : Word r) (i : Index r) (y : Y) :
    form P s i y = value P s y i := rfl

theorem value_smul (P : Params r) (s : Word r) (a : ℝ) (y : Y) (i : Index r) :
    value P s (a • y) i = a * value P s y i := (form P s i).map_smul a y

theorem value_sub (P : Params r) (s : Word r) (x y : Y) (i : Index r) :
    value P s (x - y) i = value P s x i - value P s y i := (form P s i).map_sub _ _

theorem continuous_row (s : Word r) (k : ℕ) :
    Continuous fun q : Params r × Y => row q.1 s q.2 k := by
  induction k with
  | zero => simp only [row_zero]; fun_prop
  | succ k ih =>
    by_cases h : k < r
    · simp only [row_succ _ _ _ h, dotProduct, tail]
      fun_prop
    simp only [row, dite_eq_right h]
    exact continuous_const

theorem continuous_value (s : Word r) (i : Index r) :
    Continuous fun q : Params r × Y => value q.1 s q.2 i := by
  cases i with
  | inl k => exact continuous_row _ _
  | inr j => simp only [value_right, tail]; fun_prop

theorem value_continuousAt {X : Type*} [TopologicalSpace X] {p : X → Params r} {y : X → Y}
    {x : X} (hp : ContinuousAt p x) (hy : ContinuousAt y x) (s : Word r) (i : Index r) :
    ContinuousAt (fun z => value (p z) s (y z) i) x :=
  (continuous_value s i).continuousAt.comp (hp.prodMk_nhds hy)

/-- Nonzero chain coordinates when all anchors vanish. -/
theorem row_ne_zero {P : Params r} (hP : P.1 ≠ 0) (s : Word r)
    {y : Y} (hy : y ≠ 0) (hz : tail y = 0) {k : ℕ} (hk : k ≤ r) :
    row P s y k ≠ 0 := by
  induction k with
  | zero =>
    intro h
    apply hy
    ext i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact congrFun hz i
  | succ k ih =>
    rw [row_succ _ _ _ (by omega), hz, dotProduct_zero, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hP (signVal_ne_zero _)) (ih (by omega)))

/-- The nonnegative chamber, excluding the origin. -/
def Feasible (P : Params r) (s : Word r) (y : Y) : Prop :=
  y ≠ 0 ∧ ∀ i, 0 ≤ value P s y i

/-- Exactly the coordinates in `A` vanish. -/
def Exposes (P : Params r) (s : Word r) (A : Finset (Index r)) : Prop :=
  ∃ y : Y, (∀ i ∈ A, value P s y i = 0) ∧ (∀ i ∉ A, 0 < value P s y i)

end Cubical.ConeSeven.AKN

end
end Papers.arxiv_2612_40165
