/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/
module

/- Source paper attribution (adapted work):
Samuil Petkov, Five Squarings for an Extremal Odd Polynomial (30 December 2026).
Manuscript at paper/main.pdf and original Lean proofs in lean/ at
https://github.com/SamPetkov/five-squarings/tree/b007e0d46c197516ddde971f2c13095fcb154434
Manuscript licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
Proofs adapted from the author's Apache-2.0 companion. Changes include
imports, module boundaries, namespace, helper visibility and numerical formatting.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Papers.other_five_squarings.Paper46Deriv
public import Papers.other_five_squarings.Paper46RayContraction
public import Mathlib.Algebra.BigOperators.Fin

namespace Papers.other_five_squarings

@[expose] public section

/-!
The degree-33 residual in the order used by the integer witness.
The derivative along a line is proved for this residual. The root theorem
takes numerical bounds, with no derivative or invertibility hypotheses.
-/

namespace Paper46Bridge

open Paper46System

/-- Abscissae first, followed by odd Chebyshev coefficients. -/
def colIndex : ColIdx ≃ Fin 33 :=
  finSumFinEquiv (m := 16) (n := 17)

/-- Contact equations, endpoint equation, then stationarity equations. -/
def rowIndex : RowIdx ≃ Fin 33 :=
  let first : (Fin 16 ⊕ Unit) ≃ Fin 17 :=
    (Equiv.sumCongr (Equiv.refl (Fin 16)) finOneEquiv.symm).trans
      (finSumFinEquiv (m := 16) (n := 1))
  (Equiv.sumCongr first (Equiv.refl (Fin 16))).trans
    (finSumFinEquiv (m := 17) (n := 16))

theorem colIndex_abscissa (i : Fin 16) : (colIndex (.inl i)).val = i.val := rfl

theorem colIndex_coefficient (k : Fin 17) : (colIndex (.inr k)).val = 16 + k.val := rfl

theorem rowIndex_contact (i : Fin 16) : (rowIndex (.inl (.inl i))).val = i.val := rfl

theorem rowIndex_endpoint : (rowIndex (.inl (.inr ()))).val = 16 := by
  change 16 + (finOneEquiv.symm ()).val = 16
  exact congrArg (fun i : Fin 1 => 16 + i.val) (Subsingleton.elim (finOneEquiv.symm ()) 0)

theorem rowIndex_stationarity (i : Fin 16) : (rowIndex (.inr i)).val = 17 + i.val := rfl

/-- Interpret the witness vector without changing its entries. -/
def unpack {α : Type} (z : Fin 33 → α) (c : ColIdx) : α := z (colIndex c)

/-- Residual of the contact equations indexed by a single set of 33 rows. -/
noncomputable def F33 (z : Fin 33 → ℝ) (i : Fin 33) : ℝ :=
  evalFReal (unpack z) (rowIndex.symm i)

/-- Jacobian entry after identifying the row and column indices with Fin 33. -/
noncomputable def J33 (z : Fin 33 → ℝ) (i j : Fin 33) : ℝ :=
  evalJReal (unpack z) (rowIndex.symm i) (colIndex.symm j)

/-- No equations are lost or added by flattening the system. -/
theorem F33_eq_zero_iff (z : Fin 33 → ℝ) :
    F33 z = 0 ↔ ∀ r : RowIdx, evalFReal (unpack z) r = 0 := by
  constructor
  · intro h r
    have hr : evalFReal (unpack z) (rowIndex.symm (rowIndex r)) = 0 :=
      congrFun h (rowIndex r)
    rw [rowIndex.symm_apply_apply] at hr
    exact hr
  · intro h
    exact funext fun i => h (rowIndex.symm i)

/-- The left-to-right real accumulator agrees with the finite sum. -/
theorem realSumFrom_eq_fin (f : ℕ → ℝ) (n : ℕ) :
    DyadicChebSums.realSumFrom 0 f n = ∑ j : Fin n, f j.val := by
  induction n with
  | zero =>
    rw [DyadicChebSums.realSumFrom_zero, Fin.sum_univ_zero]
  | succ n ih =>
    rw [DyadicChebSums.realSumFrom_succ, ih]
    exact (Fin.sum_univ_castSucc (fun j : Fin (n + 1) => f j.val)).symm

/-- The guarded accumulator never reads the padding outside the finite block. -/
theorem guarded_sum (n : ℕ) (f : Fin n → ℝ) :
    DyadicChebSums.realSumFrom 0
      (fun j => if hj : j < n then f ⟨j, hj⟩ else 0) n = ∑ j : Fin n, f j := by
  rw [realSumFrom_eq_fin]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [dite_eq_left j.isLt]

/-- Assembly of the two derivative blocks in the witness column order. -/
theorem jacobianVecProd_eq_dot (z v : Fin 33 → ℝ) (i : Fin 33) :
    Paper46Deriv.jacobianVecProd (unpack z) (unpack v) (rowIndex.symm i) =
      ∑ j : Fin 33, J33 z i j * v j := by
  let f : Fin 33 → ℝ := fun j => J33 z i j * v j
  let g : ColIdx → ℝ := fun c =>
    evalJReal (unpack z) (rowIndex.symm i) c * unpack v c
  have hg (c : ColIdx) : g c = f (colIndex c) := by
    dsimp only [g, f, J33, unpack]
    rw [colIndex.symm_apply_apply]
  calc
    _ = (∑ j : Fin 16, g (.inl j)) + ∑ k : Fin 17, g (.inr k) :=
      congrArg₂ (· + ·) (guarded_sum 16 (fun j => g (.inl j)))
        (guarded_sum 17 (fun k => g (.inr k)))
    _ = (∑ j : Fin 16, f (colIndex (.inl j))) +
          ∑ k : Fin 17, f (colIndex (.inr k)) := by
      simp only [hg]
    _ = ∑ j : Fin 33, f j := (Fin.sum_univ_add (a := 16) (b := 17) f).symm

/-- Exact derivative of every scalar residual along every affine line. -/
theorem hasDerivAt_F33_line (x v : Fin 33 → ℝ) (t : ℝ) (i : Fin 33) :
    HasDerivAt (fun s : ℝ => F33 (x + s • v) i)
      (∑ j : Fin 33, J33 (x + t • v) i j * v j) t :=
  Paper46Deriv.hasDerivAt_congr_deriv
    (Paper46Deriv.hasDerivAt_evalFReal_ray_at (unpack x) (unpack v) t (rowIndex.symm i))
    (jacobianVecProd_eq_dot (x + t • v) v i)

/-- A zero of the original contact and stationarity equations from real row bounds. -/
theorem existsUnique_zero_of_row_bounds
    {z₀ : Fin 33 → ℝ} {R : Fin 33 → Fin 33 → ℝ} {r η q : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hq : 0 ≤ q) (hq1 : q < 1)
    (hstep : η + q * r ≤ r)
    (hres : ∀ i : Fin 33, |∑ j : Fin 33, R i j * F33 z₀ j| ≤ η)
    (hrow : ∀ z ∈ Metric.closedBall z₀ r, ∀ i : Fin 33,
      ∑ j : Fin 33, |BoxContraction.defectMatrix R (J33 z) i j| ≤ q) :
    ∃! z : Fin 33 → ℝ, z ∈ Metric.closedBall z₀ r ∧
      ∀ a : RowIdx, evalFReal (unpack z) a = 0 := by
  obtain ⟨z, ⟨hz, hF⟩, huniq⟩ :=
    BoxContractionLine.existsUnique_zero_closedBall_preconditioned_of_lineDeriv
      (F := F33) (JF := J33) (R := R) (z₀ := z₀)
      hr hη hq hq1 hstep hres (fun x v t i _ => hasDerivAt_F33_line x v t i) hrow
  refine ⟨z, ⟨hz, (F33_eq_zero_iff z).mp hF⟩, ?_⟩
  rintro w ⟨hw, hG⟩
  exact huniq w ⟨hw, (F33_eq_zero_iff w).mpr hG⟩

/-! ## Exact integer tests for the centre and the closed cube -/

/-- The witness centre and radius have already been shifted to the shared scale D. -/
noncomputable def center (D : ℤ) (a : Fin 33 → ℤ) (i : Fin 33) : ℝ :=
  (a i : ℝ) / (D : ℝ)

/-- Integer endpoint pair for coordinate i of a box with center a and half-width ρ. -/
def cube (a : Fin 33 → ℤ) (ρ : ℤ) (i : Fin 33) : DyadicIV :=
  ⟨a i - ρ, a i + ρ⟩

theorem cube_mem {D ρ : ℤ} (hD : 0 < D) (hρ : 0 ≤ ρ) (a : Fin 33 → ℤ)
    {z : Fin 33 → ℝ} (hz : z ∈ Metric.closedBall (center D a) ((ρ : ℝ) / D))
    (i : Fin 33) : DyadicIV.Mem D (cube a ρ i) (z i) := by
  have hr : 0 ≤ (ρ : ℝ) / D := div_nonneg (by exact_mod_cast hρ) (by exact_mod_cast hD.le)
  rw [DyadicIV.mem_iff_div D hD]
  change ((a i - ρ : ℤ) : ℝ) / D ≤ z i ∧ z i ≤ ((a i + ρ : ℤ) : ℝ) / D
  rw [Int.cast_sub, Int.cast_add, sub_div, add_div]
  exact (BoxContraction.mem_closedBall_iff_bounds hr).mp hz i

/-- Outward-rounded residual at the exact centre. -/
def residualBox (D : ℤ) (a : Fin 33 → ℤ) (i : Fin 33) : DyadicIV :=
  evalFIV D (unpack (cube a 0)) (rowIndex.symm i)

/-- Outward-rounded Jacobian on the entire cube. -/
def jacobianBox (D : ℤ) (a : Fin 33 → ℤ) (ρ : ℤ) (i j : Fin 33) : DyadicIV :=
  evalJIV D (unpack (cube a ρ)) (rowIndex.symm i) (colIndex.symm j)

theorem residualBox_mem {D : ℤ} (hD : 0 < D) (a : Fin 33 → ℤ) (i : Fin 33) :
    DyadicIV.Mem D (residualBox D a i) (F33 (center D a) i) := by
  refine evalFIV_mem D hD (unpack (cube a 0)) (unpack (center D a)) ?_ (rowIndex.symm i)
  intro c
  rw [DyadicIV.mem_iff_div D hD]
  simp only [unpack, cube, center, sub_zero, add_zero]
  exact ⟨le_rfl, le_rfl⟩

theorem jacobianBox_mem {D ρ : ℤ} (hD : 0 < D) (hρ : 0 ≤ ρ) (a : Fin 33 → ℤ)
    {z : Fin 33 → ℝ} (hz : z ∈ Metric.closedBall (center D a) ((ρ : ℝ) / D))
    (i j : Fin 33) :
    DyadicIV.Mem D (jacobianBox D a ρ i j) (J33 z i j) :=
  evalJIV_mem D hD (unpack (cube a ρ)) (unpack z)
    (fun c => cube_mem hD hρ a hz (colIndex c)) (rowIndex.symm i) (colIndex.symm j)

/-- An integer matrix row at scale B multiplied by intervals at scale D,
with the result retained at scale B*D. -/
def dotBox (w : Fin 33 → ℤ) (u : Fin 33 → DyadicIV) : DyadicIV :=
  ⟨∑ j, (DyadicIV.scaleInt (u j) (w j)).lo, ∑ j, (DyadicIV.scaleInt (u j) (w j)).hi⟩

theorem dotBox_mem {B D : ℤ} (hB : 0 < B) (w : Fin 33 → ℤ)
    (u : Fin 33 → DyadicIV) (x : Fin 33 → ℝ)
    (hx : ∀ j, DyadicIV.Mem D (u j) (x j)) :
    DyadicIV.Mem (B * D) (dotBox w u) (∑ j, ((w j : ℝ) / B) * x j) := by
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have eq : ((B * D : ℤ) : ℝ) * (∑ j, ((w j : ℝ) / B) * x j) =
      ∑ j, (D : ℝ) * ((w j : ℝ) * x j) := by
    rw [Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    calc
      _ = (D : ℝ) * ((((w j : ℝ) / B) * B) * x j) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hb.ne']
  unfold DyadicIV.Mem
  rw [eq]
  dsimp only [dotBox]
  rw [Int.cast_sum, Int.cast_sum]
  constructor
  · exact Finset.sum_le_sum fun j _ =>
      (DyadicIV.scaleInt_mem D (u j) (w j) (x j) (hx j)).1
  · exact Finset.sum_le_sum fun j _ =>
      (DyadicIV.scaleInt_mem D (u j) (w j) (x j) (hx j)).2

/-- Largest absolute value of the two integer endpoints. -/
def magnitude (u : DyadicIV) : ℤ := max |u.lo| |u.hi|

theorem abs_le_magnitude {S : ℤ} (hS : 0 < S) {u : DyadicIV} {x : ℝ}
    (hx : DyadicIV.Mem S u x) : |x| ≤ (magnitude u : ℝ) / S := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have h := BoxContraction.abs_le_max_abs_of_mem_Icc hx.1 hx.2
  rw [abs_mul, abs_of_pos hs] at h
  rw [le_div_iff₀ hs, mul_comm, magnitude, Int.cast_max, Int.cast_abs, Int.cast_abs]
  exact h

/-- One entry of I-RJ with outward subtraction and the exact diagonal offset. -/
def defectBox (B D : ℤ) (w : Fin 33 → Fin 33 → ℤ) (J : Fin 33 → Fin 33 → DyadicIV)
    (i j : Fin 33) : DyadicIV :=
  DyadicIV.sub (DyadicIV.fromInt (B * D) (if i = j then 1 else 0))
    (dotBox (w i) (fun k => J k j))

theorem defectBox_mem {B D : ℤ} (hB : 0 < B) (w : Fin 33 → Fin 33 → ℤ)
    (U : Fin 33 → Fin 33 → DyadicIV) (J : Fin 33 → Fin 33 → ℝ)
    (hJ : ∀ k j, DyadicIV.Mem D (U k j) (J k j)) (i j : Fin 33) :
    DyadicIV.Mem (B * D) (defectBox B D w U i j)
      (BoxContraction.defectMatrix (fun a b => (w a b : ℝ) / B) J i j) := by
  have hd : ((if i = j then 1 else 0 : ℤ) : ℝ) = if i = j then 1 else 0 := by
    by_cases h : i = j <;> simp [h]
  have h := DyadicIV.sub_mem (B * D) _ _ _ _
    (DyadicIV.fromInt_mem (B * D) (if i = j then 1 else 0))
    (dotBox_mem hB (w i) (fun k => U k j) (fun k => J k j) (fun k => hJ k j))
  rw [hd] at h
  exact h

/-- The remaining hypotheses are finite integer tests. Here a and ρ are
the centre numerators and radius at scale D, w is the inverse candidate
at scale B, and η,q are upper numerators at scale B*D. -/
theorem existsUnique_zero_of_integer_rows
    (a : Fin 33 → ℤ) (w : Fin 33 → Fin 33 → ℤ) (B D ρ η q : ℤ)
    (hB : 0 < B) (hD : 0 < D) (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hq : 0 ≤ q)
    (hq1 : q < B * D) (hstep : η * D + q * ρ ≤ ρ * (B * D))
    (hres : ∀ i, magnitude (dotBox (w i) (residualBox D a)) ≤ η)
    (hrow : ∀ i, ∑ j, magnitude (defectBox B D w (jacobianBox D a ρ) i j) ≤ q) :
    ∃! z : Fin 33 → ℝ, z ∈ Metric.closedBall (center D a) ((ρ : ℝ) / D) ∧
      ∀ r : RowIdx, evalFReal (unpack z) r = 0 := by
  have hBD : 0 < B * D := mul_pos hB hD
  have hs : (0 : ℝ) < ((B * D : ℤ) : ℝ) := by exact_mod_cast hBD
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  refine existsUnique_zero_of_row_bounds
    (R := fun i j => (w i j : ℝ) / B) (z₀ := center D a)
    (r := (ρ : ℝ) / D) (η := (η : ℝ) / ((B * D : ℤ) : ℝ))
    (q := (q : ℝ) / ((B * D : ℤ) : ℝ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact div_nonneg (by exact_mod_cast hρ) hd.le
  · exact div_nonneg (by exact_mod_cast hη) hs.le
  · exact div_nonneg (by exact_mod_cast hq) hs.le
  · exact (div_lt_one hs).mpr (by exact_mod_cast hq1)
  · rw [div_mul_eq_mul_div₀, ← add_div, div_le_div_iff₀ hs hd, add_mul,
      mul_assoc (q : ℝ), div_mul_cancel₀ _ hd.ne']
    exact_mod_cast hstep
  · intro i
    have hm := dotBox_mem hB (w i) (residualBox D a) (F33 (center D a))
      (residualBox_mem hD a)
    exact (abs_le_magnitude hBD hm).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hres i) hs.le)
  · intro z hz i
    have hm := defectBox_mem hB w (jacobianBox D a ρ) (J33 z)
      (jacobianBox_mem hD hρ a hz) i
    calc
      _ ≤ ∑ j : Fin 33, (magnitude (defectBox B D w (jacobianBox D a ρ) i j) : ℝ) /
          ((B * D : ℤ) : ℝ) :=
        Finset.sum_le_sum fun j _ => abs_le_magnitude hBD (hm j)
      _ ≤ _ := by
        rw [← Finset.sum_div, ← Int.cast_sum]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hrow i) hs.le

end Paper46Bridge

end

end Papers.other_five_squarings
