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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakSession
public import Papers.quantum_learning_and_measurement.LearnBridgeSeqObstruction
public import Papers.quantum_learning_and_measurement.LearnBridgeLabEscape

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The no-calibration direction of the spectral escape criterion via Wick subsequences
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Subsequence
open Calibration.Subsequence Wick

variable {X ι : Type} [Fintype ι] {M G B : ℝ}
  {D : X → Spectrum ι M} {z : ℕ → X} {k n : ℕ}

open Calibration
open Wick.Readout (Tuning)
open Wick.During (operational operational_symm operational_triangle)
variable {r : ℝ}

open scoped Classical in
theorem compact (G : ℝ) (D : X → Spectrum ι M) : CompactLaws (Lab.experiments G D) := by
  intro z
  obtain ⟨φ,hφ,hm⟩ := extract D z
  exact ⟨φ,hφ,fun _ _ _ h => hm.session h⟩

open scoped Classical in
theorem covered (h : UniformCalibration (Lab.experiments G D) (Lab.distance G D)) :
    Covered (Lab.distance G D) :=
  (compact G D).necessary h (Lab.geometry G D).symm (Lab.geometry G D).triangle

open scoped Classical in
theorem escape [Nonempty X] [Nonempty ι] (D : X → Spectrum ι M) (hg : 0 < G) (hr : 0 < r) :
    UniformCalibration (Lab.experiments G D) (Lab.distance G D) ↔ Escape D r := by
  let T := Tuning.fixed M hg
  have hc := During.questions T D
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have hb := covered h
    rw [Lab.distance_law] at hb
    exact T.escape_of_bounded hr hb hc
  rw [Lab.distance_law]
  exact (Lab.includes T D).sufficient ((T.binary_iff hr hc
    (fun x y => (During.operational_le G D x y).trans (eventDistance_le _ _ _))).mpr h)


end Subsequence
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
