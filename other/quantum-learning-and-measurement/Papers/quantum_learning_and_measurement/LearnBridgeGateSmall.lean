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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateScreen

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Conditional survival probability at a small residual
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Gate
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}
variable {x y z w a q h d R D : ℝ} {r : Set.Icc (0 : ℝ) 1} {U V : Feature ι}

open scoped Classical in
theorem no_event (B : BinaryDevice) (r : Set.Icc (0 : ℝ) 1) (k : ℕ) {H : Prop}
    (h : ¬H) (f : Outcomes k → Prop) :
    (shots B r k).avg (fun w => mark (H ∧ f w)) = 0 := by
  simp [h,mark,Law.const]

open scoped Classical in
theorem small (T : Tuning M G) (hg : Geometry P n U v h) (hb : Budget B h t R D k)
    (hu : gap (target P n) U ≤ t) (he : gap V U ≤ t) :
    (observe B T P n k).avg (fun w => mark (survive B T v t V w)) ≤
      2 * (width ι:ℝ) * (Real.exp (-R) + gap (target P n) U / t) := by
  let test (z : Menu ι) (w : Outcomes k) := (h = 0 → weightAt T P n z = 1) ∧
    2*(4*weight T v*t) < weightAt T P n z * |raw B w - (ideal T P n z).val|
  have hf (w : Data ι k) : mark (survive B T v t V w) ≤
      ∑ z, mark (test z (w z)) :=
    mark_union (fun h => witness hg hb.accuracy hu he h)
  refine (Law.mono _ hf).trans ?_
  rw [Law.sum_avg]
  have hs (z : Menu ι) :
      (observe B T P n k).avg (fun w => mark (test z (w z))) ≤
        2 * (Real.exp (-R) + gap (target P n) U / t) := by
    rw [show (observe B T P n k).avg (fun w => mark (test z (w z))) =
      (shots B (ideal T P n z) k).avg (fun w => mark (test z w)) from
        independent_one (Y := fun _ : Menu ι => Outcomes k)
          (fun i => shots B (ideal T P n i) k) z (fun w => mark (test z w))]
    by_cases ho : h = 0 → weightAt T P n z = 1
    · refine le_trans ?_ (rare (hg.proxy B T z) hb (gap_nn _ _) hu le_rfl ho)
      exact Law.mono _ fun _ => mark_mono And.right
    have := gap_nn (target P n) U
    have := hb.accuracy
    unfold test
    rw [no_event B _ _ ho]
    positivity
  refine (sum_le_sum fun z _ => hs z).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,width]
  ring


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
