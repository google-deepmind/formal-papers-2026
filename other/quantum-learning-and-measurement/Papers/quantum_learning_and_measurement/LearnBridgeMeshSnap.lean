/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshModel
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A finite mesh rounded toward zero with explicit spacing
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Bands
namespace Mesh
open Spectrum

variable {s M G t u v h w x R δ C : ℝ} {ℓ J p : ℕ} {n : ℤ} {A : Finset ℝ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M}

open scoped Classical in
/-- `point` is given by `if a.1 then -(a.2*h) else a.2*h`. -/
def point (h : ℝ) (a : Bool × ℕ) := if a.1 then -(a.2*h) else a.2*h

open scoped Classical in
/-- `sites` is given by `(univ ×ˢ range (⌈R/h⌉₊+1)).image (point h)`. -/
def sites (R h : ℝ) :=
  (univ ×ˢ range (⌈R/h⌉₊+1)).image (point h)

open scoped Classical in
/-- `snap` is given by `if w < 0 then -(⌊|w|/h⌋₊ * h) else ⌊|w|/h⌋₊ * h`. -/
def snap (h w : ℝ) : ℝ :=
  if w < 0 then -(⌊|w|/h⌋₊ * h) else ⌊|w|/h⌋₊ * h

open scoped Classical in
theorem snap_mem (hh : 0 < h) (hw : |w| ≤ R) : snap h w ∈ sites R h := by
  have he := (Nat.floor_le (div_nonneg (abs_nonneg w) hh.le)).trans
    ((div_le_div_of_nonneg_right hw hh.le).trans (Nat.le_ceil _))
  refine mem_image.mpr ⟨(decide (w < 0),⌊|w|/h⌋₊),mem_product.mpr
    ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp he))⟩,?_⟩
  simp [point,snap]

open scoped Classical in
theorem bracket (hh : 0 < h) (w : ℝ) : |snap h w| ≤ |w| ∧ |w - snap h w| ≤ h := by
  have hl := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (abs_nonneg w) hh.le))
  have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (|w|/h))
  have ha : 0 ≤ (⌊|w|/h⌋₊:ℝ)*h := by positivity
  by_cases he : w < 0
  · rw [snap,ite_eq_left he,abs_neg,abs_of_nonneg ha]
    refine ⟨hl,abs_le.mpr ?_⟩
    rw [abs_of_neg he] at hl hu ⊢
    constructor <;> linarith
  rw [snap,ite_eq_right he,abs_of_nonneg ha]
  refine ⟨hl,abs_le.mpr ?_⟩
  rw [abs_of_nonneg (le_of_not_gt he)] at hl hu ⊢
  constructor <;> linarith

open scoped Classical in
theorem snap_profile (hh : 0 < h) (hs : 0 < s) (w : ℝ) :
    profile s (snap h w) ≤ profile s w :=
  add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg _) (bracket hh w).1 hs.le)

open scoped Classical in
theorem snap_measurable (h : ℝ) : Measurable (snap h) := by
  unfold snap
  have hv : Measurable (fun w : ℝ => (⌊|w|/h⌋₊:ℝ)*h) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ)*h)).comp
      (continuous_abs.measurable.div_const h).nat_floor
  exact Measurable.ite measurableSet_Iio hv.neg hv

open scoped Classical in
/-- `cell` is given by `{w : ℝ | |w| ≤ R ∧ snap h w = a}`. -/
def cell (R h a : ℝ) := {w : ℝ | |w| ≤ R ∧ snap h w = a}

open scoped Classical in
theorem cell_measurable (R h a : ℝ) : MeasurableSet (cell R h a) :=
  (measurableSet_le continuous_abs.measurable measurable_const).inter
    ((snap_measurable h) (measurableSet_singleton _))


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
