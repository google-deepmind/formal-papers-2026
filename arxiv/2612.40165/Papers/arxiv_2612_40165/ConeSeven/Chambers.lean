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

public import Papers.arxiv_2612_40165.ConeSeven.Recurrence

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Coverage by the triangular support chambers

Starting from an arbitrary seven-dimensional normal, read its anchors
and last chain entry first. Recover the remaining signed entries backwards.
The forward recurrence then gives nonnegative magnitudes, with a choice
of sign at every vanishing coordinate.
-/

open Set Cubical.ConeSeven

noncomputable section

namespace Cubical.ConeSeven.AKN

variable {r : ℕ}

/-- The support direction from a signed final chain entry and six signed anchors. -/
def normal (P : Params r) (s : Word r) (y : Y) : Y :=
  vector (signVal (s (.inl (Fin.last r))) * row P s y r)
    (fun j => signVal (s (.inr j)) * tail y j)

@[simp] theorem normal_zero (P : Params r) (s : Word r) (y : Y) :
    normal P s y 0 = signVal (s (.inl (Fin.last r))) * row P s y r := rfl

@[simp] theorem normal_succ (P : Params r) (s : Word r) (y : Y) (j : Fin 6) :
    normal P s y j.succ = signVal (s (.inr j)) * tail y j := by
  simp [normal, vector]

theorem normal_ne_zero {P : Params r} (hP : P.1 ≠ 0) {s : Word r} {y : Y} (hy : y ≠ 0) :
    normal P s y ≠ 0 := by
  intro h
  have hz : tail y = 0 := by
    ext j
    have := congrFun h j.succ
    simpa using this
  have hh := congrFun h 0
  exact row_ne_zero hP s hy hz le_rfl (by simpa using hh)

/-- The signed entries, solved backwards. -/
def backward (P : Params r) (u : Y) : Chain r → ℝ :=
  Fin.reverseInduction (motive := fun _ => ℝ) (u 0)
    (fun i a => (P.2 i ⬝ᵥ (fun j => |tail u j|) - |a|) / P.1)

@[simp] theorem backward_last (P : Params r) (u : Y) :
    backward P u (Fin.last r) = u 0 := Fin.reverseInduction_last

theorem backward_prev (P : Params r) (u : Y) (i : Fin r) :
    backward P u i.castSucc =
      (P.2 i ⬝ᵥ (fun j => |tail u j|) - |backward P u i.succ|) / P.1 :=
  Fin.reverseInduction_castSucc i

/-- Signs recovered by solving backwards from a support direction. -/
def chamber (P : Params r) (u : Y) : Word r :=
  Sum.elim (fun i => signBit (backward P u i)) (fun j => signBit (tail u j))

/-- Magnitudes of the first chain entry and the anchors in the backward solution. -/
def start (P : Params r) (u : Y) : Y :=
  vector |backward P u 0| (fun j => |tail u j|)

theorem forward_backward {P : Params r} (hP : P.1 ≠ 0) (u : Y) (i : Chain r) :
    value P (chamber P u) (start P u) (.inl i) = |backward P u i| := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [value_step, ih]
    have he : chamber P u (.inl i.castSucc) = signBit (backward P u i.castSucc) := rfl
    rw [he, mul_assoc, signBit_mul_abs, backward_prev, mul_div_cancel₀ _ hP]
    simp [start]

theorem normal_backward {P : Params r} (hP : P.1 ≠ 0) (u : Y) :
    normal P (chamber P u) (start P u) = u := by
  ext j
  cases j using Fin.cases with
  | zero =>
    change signVal (signBit (backward P u (Fin.last r))) *
      value P (chamber P u) (start P u) (.inl (Fin.last r)) = _
    rw [forward_backward hP, signBit_mul_abs, backward_last]
  | succ j =>
    rw [normal_succ]
    change signVal (signBit (tail u j)) * tail (start P u) j = _
    rw [start, tail_vector]
    exact signBit_mul_abs _

/-- Every nonzero normal is realized in at least one nonzero chamber. -/
theorem exists_chamber {P : Params r} (hP : P.1 ≠ 0) {u : Y} (hu : u ≠ 0) :
    ∃ (s : Word r) (y : Y), Feasible P s y ∧ normal P s y = u := by
  refine ⟨chamber P u, start P u, ⟨?_, ?_⟩, normal_backward hP u⟩
  · intro h
    apply hu
    have he := normal_backward hP u
    rw [h] at he
    have hrow : row P (chamber P u) 0 r = 0 :=
      (form P (chamber P u) (.inl (Fin.last r))).map_zero
    rw [← he]
    ext j
    cases j using Fin.cases <;> simp [hrow]
  · rintro (i | j)
    · rw [forward_backward hP]
      exact abs_nonneg _
    · rw [value_right, start, tail_vector]
      exact abs_nonneg _

end Cubical.ConeSeven.AKN

end
end Papers.arxiv_2612_40165
