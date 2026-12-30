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

public import Papers.quantum_learning_and_measurement.LearnBridgeMeshSnap

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integration over the truncated rounding cells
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

variable {E : Type} [NormedAddCommGroup E]
    {ν : Measure ℝ} {F : ℝ → ℝ → E}

open scoped Classical in
/-- `clipped` is given by `if |w| ≤ R then F (snap h w) w else 0`. -/
def clipped (R h : ℝ) (F : ℝ → ℝ → E) (w : ℝ) :=
  if |w| ≤ R then F (snap h w) w else 0

open scoped Classical in
theorem collapse (hh : 0 < h) (R : ℝ) (F : ℝ → ℝ → E) :
    (fun w => ∑ a : sites R h, (cell R h a.val).indicator (F a.val) w) =
      clipped R h F := by
  funext w
  by_cases hw : |w| ≤ R
  · let a : sites R h := ⟨snap h w,snap_mem hh hw⟩
    rw [sum_eq_single_of_mem a (mem_univ a),clipped,ite_eq_left hw,
      Set.indicator_of_mem (show w ∈ cell R h a.val from ⟨hw,rfl⟩)]
    intro b _ hb
    exact Set.indicator_of_notMem (fun e : w ∈ cell R h b.val => hb (Subtype.ext e.2.symm)) _
  rw [clipped,ite_eq_right hw]
  exact sum_eq_zero fun a _ =>
    Set.indicator_of_notMem (fun e : w ∈ cell R h a.val => hw e.1) _

open scoped Classical in
theorem clipped_int (hh : 0 < h) (R : ℝ) (hf : ∀ x, Integrable (F x) ν) :
    Integrable (clipped R h F) ν := by
  rw [← collapse hh]
  exact integrable_finsetSum _ fun a _ => (hf a.val).indicator (cell_measurable _ _ _)

open scoped Classical in
theorem collect [NormedSpace ℝ E] (hh : 0 < h) (R : ℝ) (hf : ∀ x, Integrable (F x) ν) :
    (∑ a : sites R h, ∫ w in cell R h a.val, F a.val w ∂ν) =
      ∫ w, clipped R h F w ∂ν := by
  rw [← collapse hh,integral_finsetSum _ fun a _ =>
    (hf a.val).indicator (cell_measurable _ _ _)]
  exact sum_congr rfl fun _ _ => (integral_indicator (cell_measurable _ _ _)).symm


end Mesh
end Bands
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
