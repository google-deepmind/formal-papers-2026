/-
Copyright (c) 2026 Haris Mekic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haris Mekic
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Papers.real_clifford_fierz_crossing.CliffordClockShift

Over `ℂ`, let `χ` be the standard additive character of `ZMod q`. The Weyl operator
`W(a,b)` sends `eⱼ` to `χ(bj) e_{j+a}`. The row cut uses `W(a,b) ⊗ W(a,b)⁻¹`.
The two factors contribute to the same commutator phase; the factor two is a consequence
of matrix multiplication, not part of the definition of the operator.
-/

@[expose] public section

namespace Papers.real_clifford_fierz_crossing.CliffordClockShift

open scoped Kronecker
open ZMod (stdAddChar)

variable {q : Nat} [NeZero q]

/-- The clock phase at one is a primitive `q`-th root of unity, also for composite `q`. -/
theorem clock_primitive_root (q : Nat) [NeZero q] :
    IsPrimitiveRoot (stdAddChar (1 : ZMod q)) q := by
  have h (n : Nat) : stdAddChar (1 : ZMod q) ^ n = 1 ↔ q ∣ n := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      ← (stdAddChar (N := q)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff,
      ZMod.natCast_eq_zero_iff]
  exact ⟨(h q).mpr dvd_rfl, fun n => (h n).mp⟩

/-- A clock followed by a cyclic shift: the only nonzero entry in column `j` is in row `j+a`. -/
noncomputable def clockShift (a b : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun i j => if i = j + a then stdAddChar (b * j) else 0

theorem clockShift_zero : clockShift (0 : ZMod q) 0 = 1 := by
  ext i j
  simp [clockShift, Matrix.one_apply]

theorem clockShift_mul (a b a' b' : ZMod q) :
    clockShift a b * clockShift a' b' =
      stdAddChar (a' * b) • clockShift (a + a') (b + b') := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (j + a')]
  · have hj : j + a' + a = j + (a + a') := by ring
    simp only [clockShift, Matrix.of_apply, hj, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    split
    · rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    · simp
  · intro k _ hk
    simp [clockShift, hk]
  · simp

/-- The phase correction in the inverse compensates for changing the order of clock and shift. -/
noncomputable def clockShiftInv (a b : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  stdAddChar (a * b) • clockShift (-a) (-b)

theorem clockShift_inverse (a b : ZMod q) :
    clockShift a b * clockShiftInv a b = 1 ∧ clockShiftInv a b * clockShift a b = 1 := by
  unfold clockShiftInv
  rw [Matrix.mul_smul, Matrix.smul_mul, clockShift_mul, clockShift_mul, smul_smul, smul_smul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  simp [clockShift_zero]

/-- The row-cut tensor, indexed by pairs of residues. -/
noncomputable def rowCutW (a b : ZMod q) :
    Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  clockShift a b ⊗ₖ clockShiftInv a b

/-- The projective multiplication law on the tensor product. -/
theorem rowCutW_mul (a b a' b' : ZMod q) :
    rowCutW a b * rowCutW a' b' =
      stdAddChar (a' * b - a * b') • rowCutW (a + a') (b + b') := by
  have hinv : clockShiftInv a b * clockShiftInv a' b' =
      stdAddChar (-(a * b')) • clockShiftInv (a + a') (b + b') := by
    unfold clockShiftInv
    rw [Matrix.smul_mul, Matrix.mul_smul, clockShift_mul, neg_add, neg_add,
      smul_smul, smul_smul, smul_smul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 2
    ring
  unfold rowCutW
  rw [← Matrix.mul_kronecker_mul, clockShift_mul, hinv, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

theorem rowCutW_mul_neg (a b : ZMod q) : rowCutW a b * rowCutW (-a) (-b) = 1 := by
  rw [rowCutW_mul, show -a * b - a * -b = 0 by ring, add_neg_cancel, add_neg_cancel]
  simp only [AddChar.map_zero_eq_one, one_smul, rowCutW, clockShiftInv, zero_mul,
    neg_zero, clockShift_zero, Matrix.one_kronecker_one]

/-- Switching the two row-cut tensors doubles the alternating exponent. -/
theorem rowCutW_exchange (a b a' b' : ZMod q) :
    rowCutW a b * rowCutW a' b' =
      stdAddChar (2 * (a' * b - a * b')) • (rowCutW a' b' * rowCutW a b) := by
  rw [rowCutW_mul, rowCutW_mul, smul_smul, ← AddChar.map_add_eq_mul,
    add_comm a' a, add_comm b' b,
    show 2 * (a' * b - a * b') + (a * b' - a' * b) = a' * b - a * b' by ring]

/-- The matrix commutator `A B A⁻¹ B⁻¹` is a scalar matrix. -/
theorem rowCutW_commutator (a b a' b' : ZMod q) :
    rowCutW a b * rowCutW a' b' * rowCutW (-a) (-b) * rowCutW (-a') (-b') =
      stdAddChar (2 * (a' * b - a * b')) • 1 := by
  rw [rowCutW_exchange, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc (rowCutW a' b'),
    rowCutW_mul_neg, Matrix.mul_one, rowCutW_mul_neg]

theorem rowCutW_commute_iff (a b a' b' : ZMod q) :
    Commute (rowCutW a b) (rowCutW a' b') ↔ 2 * (a' * b - a * b') = 0 := by
  constructor
  · intro h
    have hc := rowCutW_commutator a b a' b'
    rw [h.eq, Matrix.mul_assoc (rowCutW a' b'), rowCutW_mul_neg, Matrix.mul_one,
      rowCutW_mul_neg] at hc
    apply ZMod.injective_stdAddChar
    simpa using (congrArg (fun M => M (0, 0) (0, 0)) hc.symm)
  · intro h
    change rowCutW a b * rowCutW a' b' = rowCutW a' b' * rowCutW a b
    rw [rowCutW_exchange, h, AddChar.map_zero_eq_one, one_smul]

/-- The integer test on representatives is exact, including negative determinants. -/
theorem rowCutW_not_commute_iff (q : Nat) [NeZero q] (a b a' b' : Nat) :
    ¬ Commute (rowCutW (a : ZMod q) b) (rowCutW a' b') ↔
      (2 * ((a' : Int) * b - (a : Int) * b')) % (q : Int) ≠ 0 := by
  rw [rowCutW_commute_iff, Ne, ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- All pairs of row-cut tensors commute. -/
def RowCutAbelian (q : Nat) [NeZero q] : Prop :=
  ∀ a b a' b' : ZMod q, Commute (rowCutW a b) (rowCutW a' b')

theorem rowCutAbelian_iff_phase (q : Nat) [NeZero q] : RowCutAbelian q ↔ 2 % q = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_ofNat]
  constructor
  · intro h
    simpa using (rowCutW_commute_iff ..).mp (h 0 1 1 0)
  · intro h a b a' b'
    rw [rowCutW_commute_iff, h, zero_mul]

/-- Arithmetic part of the criterion, with the degenerate modulus `1` excluded. -/
theorem rowCutPhaseEven_iff_q_eq_2 (q : Nat) (hq : 2 ≤ q) : 2 % q = 0 ↔ q = 2 := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun h => le_antisymm (Nat.le_of_dvd (by decide) h) hq, fun h => h ▸ dvd_rfl⟩

/-- Among moduli at least two, the entire family of row-cut matrices commutes only at two. -/
theorem row_cut_commutator_abelian_iff_q_eq_2 (q : Nat) [NeZero q] (hq : 2 ≤ q) :
    RowCutAbelian q ↔ q = 2 := by
  rw [rowCutAbelian_iff_phase, rowCutPhaseEven_iff_q_eq_2 q hq]

end Papers.real_clifford_fierz_crossing.CliffordClockShift
