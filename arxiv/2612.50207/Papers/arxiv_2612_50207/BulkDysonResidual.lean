/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.BulkTraceEquations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Diagonal residuals in the sample bulk equations -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix MeasureTheory

variable {p q m r : ℕ}
local notation "I" => Fin p ⊕ Fin q

/-- The residual in view a after replacing every deleted score compression by the
diagonal matrix of the two full-sample traces. The row count m and the Gram
divisor n are kept separate. -/
noncomputable def bulkTraceResidual (n : ℕ) (Z : Matrix (Fin m) I ℝ)
    (x y t : ℝ) (a : Fin 2) : ℝ :=
  let u := bulkResolventTraces n Z x y t
  let U := diagonal ![u.1, u.2]
  (if a = 0 then (p : ℝ) else (q : ℝ)) / n -
    t * (if a = 0 then x else y) * (if a = 0 then u.1 else u.2) -
    ((m : ℝ) / n) * (dysonTraceMatrix t u.1 u.2 * U) a a

/-- At every threshold t ≥ 1, the residual is exactly the sum of the
row replacement errors divided by the original divisor. -/
theorem bulkTraceResidual_eq_row_sum (n : ℕ) (Z : Matrix (Fin (r+1)) I ℝ)
    {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 1 ≤ t) (a : Fin 2) :
    let u := bulkResolventTraces n Z x y t
    let U := diagonal ![u.1, u.2]
    let Mᵢ := fun i ↦ bulkScoreCompression n (Z i)
      (bulkShiftedPencil n (Z.submatrix i.succAbove id) x y t)⁻¹
    bulkTraceResidual n Z x y t a =
      (∑ i, (bulkDysonRowTerm t (Mᵢ i) - bulkDysonRowTerm t U) a a) / n := by
  intro u U Mᵢ
  have h := bulkResolventTraces_deleted_row_equations n Z hx hy ht
  have hd : (if a = 0 then (p : ℝ) else (q : ℝ)) / n =
      t * (if a = 0 then x else y) * (if a = 0 then u.1 else u.2) +
      (∑ i, bulkDysonRowTerm t (Mᵢ i) a a) / n := by
    fin_cases a
    · simpa using h.1
    · simpa using h.2
  have he : bulkDysonRowTerm t U = dysonTraceMatrix t u.1 u.2 * U :=
    bulkDysonRowTerm_at_traces n Z hx hy ht
  change (if a = 0 then (p : ℝ) else (q : ℝ)) / n -
      t * (if a = 0 then x else y) * (if a = 0 then u.1 else u.2) -
      (((r+1 : ℕ) : ℝ) / n) * (dysonTraceMatrix t u.1 u.2 * U) a a = _
  rw [hd, ← he]
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Averaging integrable row errors preserves a uniform mean absolute bound,
with the exact ratio between the number of rows and the divisor. -/
theorem integrable_abs_row_average_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (f : Fin m → Ω → ℝ) {C : ℝ}
    (hI : ∀ i, Integrable (f i) P) (hC : ∀ i, (∫ ω, |f i ω| ∂P) ≤ C) :
    Integrable (fun ω ↦ |(∑ i, f i ω) / (n : ℝ)|) P ∧
    (∫ ω, |(∑ i, f i ω) / (n : ℝ)| ∂P) ≤ ((m : ℝ) / n) * C := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hJ := ((integrable_finsetSum Finset.univ fun i _ ↦ hI i).div_const (n : ℝ)).abs
  have hK := (integrable_finsetSum Finset.univ fun i _ ↦ (hI i).abs).div_const (n : ℝ)
  refine ⟨hJ, (integral_mono hJ hK fun ω ↦ ?_).trans ?_⟩
  · rw [abs_div, abs_of_nonneg hn]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn
  · rw [integral_div, integral_finsetSum _ fun i _ ↦ (hI i).abs]
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hC i) hn).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end Papers.arxiv_2612_50207.SphericalDesign
