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

public import Papers.arxiv_2612_40165.ConeSeven.Boxes
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace Papers.arxiv_2612_40165

/-!
# Support functions of sign cubes
-/

open Set

noncomputable section

namespace Cubical.ConeSeven

variable {I : Type*}

/-- Boolean sign convention, true positive. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

/-- At zero either sign works. -/
def signBit (x : ℝ) : Bool := decide (0 ≤ x)

@[simp] theorem signVal_true : signVal true = 1 := rfl
@[simp] theorem signVal_false : signVal false = -1 := rfl

@[simp] theorem signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num

@[simp] theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num

@[simp] theorem signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by cases b <;> norm_num

@[simp] theorem signVal_abs (b : Bool) : |signVal b| = 1 := by cases b <;> norm_num

@[simp] theorem signBit_signVal (b : Bool) : signBit (signVal b) = b := by
  cases b <;> norm_num [signBit]

theorem signBit_mul_abs (x : ℝ) : signVal (signBit x) * |x| = x := by
  by_cases h : 0 ≤ x
  · simp [signBit, h, abs_of_nonneg h]
  · simp [signBit, h, abs_of_neg (not_le.mp h)]

theorem signVal_mul_le_abs (b : Bool) (x : ℝ) : signVal b * x ≤ |x| := by
  cases b
  · simpa using neg_le_abs x
  · simpa using le_abs_self x

theorem signVal_mul_eq_iff (b : Bool) (x : ℝ) :
    signVal b * x = |x| ↔ x ≠ 0 → b = signBit x := by
  rcases lt_trichotomy x 0 with h | h | h
  · cases b <;> simp [signBit, h.not_ge, abs_of_neg h, h.ne]
    linarith
  · subst x
    simp
  · cases b <;> simp [signBit, h.le, abs_of_pos h, h.ne']
    linarith

theorem signVal_product_eq_one_iff (a b : Bool) :
    signVal a * signVal b = 1 ↔ a = b := by
  cases a <;> cases b <;> norm_num

open Classical in
/-- Support direction exposing a prescribed set of free signs. -/
def boxDirection (s : Bits I) (A : Finset I) : I → ℝ :=
  fun i => if i ∈ A then 0 else signVal (s i)

variable [Fintype I]

/-- The free signs at the maximum of a linear functional. -/
def zeroCoords (u : I → ℝ) : Finset I :=
  Finset.univ.filter fun i => u i = 0

@[simp] theorem mem_zeroCoords (u : I → ℝ) (i : I) : i ∈ zeroCoords u ↔ u i = 0 := by
  simp [zeroCoords]

/-- Maximum value on the sign cube. -/
def supportValue (u : I → ℝ) := ∑ i, |u i|

theorem support_nonneg (u : I → ℝ) : 0 ≤ supportValue u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem support_pos (u : I → ℝ) (hu : u ≠ 0) : 0 < supportValue u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩

theorem score_le (s : Bits I) (u : I → ℝ) :
    (∑ i, signVal (s i) * u i) ≤ supportValue u :=
  Finset.sum_le_sum fun _ _ => signVal_mul_le_abs _ _

theorem score_eq_iff (s : Bits I) (u : I → ℝ) :
    (∑ i, signVal (s i) * u i) = supportValue u ↔
      s ∈ box (fun i => signBit (u i)) (zeroCoords u) := by
  unfold supportValue
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => signVal_mul_le_abs (s i) (u i))]
  simp [box, signVal_mul_eq_iff]

@[simp] theorem zeroCoords_boxDirection (s : Bits I) (A : Finset I) :
    zeroCoords (boxDirection s A) = A := by
  ext i
  by_cases h : i ∈ A <;> simp [boxDirection, h]

theorem score_boxDirection_iff (s t : Bits I) (A : Finset I) :
    (∑ i, signVal (t i) * boxDirection s A i) = supportValue (boxDirection s A) ↔
      t ∈ box s A := by
  rw [score_eq_iff, zeroCoords_boxDirection]
  have hs : s ∈ box (fun i => signBit (boxDirection s A i)) A :=
    fun i hi => by simp [boxDirection, hi]
  rw [← box_eq_of_mem hs]

theorem support_boxDirection_pos (s : Bits I) (A : Finset I) (ha : A ≠ Finset.univ) :
    0 < supportValue (boxDirection s A) := by
  apply support_pos
  intro h
  have he := zeroCoords_boxDirection s A
  rw [h] at he
  exact ha (by simpa [zeroCoords] using he.symm)

end Cubical.ConeSeven

end
end Papers.arxiv_2612_40165
