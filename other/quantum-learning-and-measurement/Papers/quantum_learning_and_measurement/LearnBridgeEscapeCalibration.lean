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

public import Papers.quantum_learning_and_measurement.LearnBridgeReceiverRecords

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Local spectral mass for all measurable final records with classical adaptation
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

open QuantumLearning.Control.Readout (Detector effect)
open QuantumLearning.Control (majorant majorant_sum)
open Calibration

variable {G : ℝ} {X : Type} {D : X → Spectrum ι M} {P Q : Spectrum ι M} {r : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

open Readout

theorem event_four {p : ℕ} {d : ℝ} (G : ℝ) (h : P.Close Q p d) (hp : 1 ≤ p)
    (hd : 0 ≤ d) : eventDistance G P Q ≤ Receiver.scale p M G * d :=
  (eventDistance_le _ _ _).trans (metric_four G h hp hd)

theorem event_covered (D : X → Spectrum ι M) (hG : 0 < G) (hr : 0 < r) :
    Covered (fun x y => eventDistance G (D x) (D y)) ↔ Escape D r :=
  (Tuning.fixed M hG).covered_iff hr ((Tuning.fixed M hG).test_le D)
    (fun _ _ => eventDistance_le _ _ _)

variable [Nonempty X] [Nonempty ι]

theorem binary_escape (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    Calibrates (T.settings D) (fun x y => eventDistance G (D x) (D y)) ↔ Escape D r :=
  T.binary_iff hr (T.test_le D) (fun _ _ => eventDistance_le _ _ _)

theorem escape (T : Tuning M G) (D : X → Spectrum ι M) (hr : 0 < r) :
    UniformCalibration (experiments T D) (fun x y => eventDistance G (D x) (D y)) ↔
      Escape D r :=
  T.adaptive_iff hr (T.test_le D) (fun _ _ => eventDistance_le _ _ _)
    (fun _ _ => eventDistance_symm _ _ _) (fun _ _ _ => eventDistance_triangle _ _ _ _)
    (experiments_regular T D) (experiments_include T D)

theorem escape_class (D : X → Spectrum ι M) (hG : 0 < G) (hr : 0 < r) :
    UniformCalibration (experiments (Tuning.fixed M hG) D)
      (fun x y => eventDistance G (D x) (D y)) ↔ Escape D r :=
  escape _ D hr


end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
