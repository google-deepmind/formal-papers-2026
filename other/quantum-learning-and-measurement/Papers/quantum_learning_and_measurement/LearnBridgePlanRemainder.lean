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

public import Papers.quantum_learning_and_measurement.LearnBridgeBillTotal
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkPolicy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Outstanding charges for the projected screening rule
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Plan
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {N L : ℕ}
open Fleet

variable {r m₀ : ℕ}
open Sequence


variable {steps : Fin (m₀ + 1) → ℕ} {U : Feature ι} {w₀ : Sheet ι steps}

open scoped Classical in
theorem before (B : BinaryDevice) (T : Tuning M G) (t u : ℝ) (U : Feature ι)
    (j : ℕ) (v w : Sheet ι steps) :
    Gate.live B T t u U (paste j v w) j ↔ Gate.live B T t u U v j := by
  constructor
  · intro h i hi
    simpa only [paste,ite_eq_left hi] using h i hi
  intro h i hi
  simpa only [paste,ite_eq_left hi] using h i hi

open scoped Classical in
theorem previous (h : Gate.live B T t u U w₀ j) (hij : k ≤ j) : Gate.live B T t u U w₀ k :=
  fun i hi => h i (hi.trans_le hij)

open scoped Classical in
/-- `debt` is given by `∑ i : Fin (m₀+1), if j ≤ i.val then Gate.asked B T t u U w i else 0`. -/
def debt (B : BinaryDevice) (T : Tuning M G) (t u : ℝ) (U : Feature ι)
    (j : ℕ) (w : Sheet ι steps) :=
  ∑ i : Fin (m₀+1), if j ≤ i.val then Gate.asked B T t u U w i else 0

open scoped Classical in
theorem debt_zero (B : BinaryDevice) (T : Tuning M G) (t u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) : debt B T t u U 0 w = Gate.work B T t u U w := by
  simp [debt,Gate.work]

open scoped Classical in
theorem debt_full (B : BinaryDevice) (T : Tuning M G) (t u : ℝ) (U : Feature ι)
    (w : Sheet ι steps) : debt B T t u U (m₀+1) w = 0 := by
  exact sum_eq_zero fun i _ => ite_eq_right (not_le.mpr i.isLt)

open scoped Classical in
theorem debt_stopped (h : ¬ Gate.live B T t u U w₀ j) : debt B T t u U j w₀ = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases he : j ≤ i.val
  · rw [ite_eq_left he,Gate.asked,ite_eq_right (fun hr => h (previous hr he))]
  exact ite_eq_right he

open scoped Classical in
theorem debt_next (i : Fin (m₀ + 1)) (h : Gate.live B T t u U w₀ i.val) :
    debt B T t u U i.val w₀ = width ι * steps i + debt B T t u U (i.val+1) w₀ := by
  have he (a : Fin (m₀+1)) : (if i.val ≤ a.val then Gate.asked B T t u U w₀ a else 0) =
      (if a = i then width ι * steps i else 0) +
      (if i.val+1 ≤ a.val then Gate.asked B T t u U w₀ a else 0) := by
    by_cases ha : a = i
    · subst a
      simp [Gate.asked,h]
    have hx : a.val ≠ i.val := fun e => ha (Fin.ext e)
    simp only [ite_eq_right ha,zero_add,show i.val+1 ≤ a.val ↔ i.val ≤ a.val by omega]
  simp only [debt,he,sum_add_distrib]
  simp


end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
