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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateGeometry

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A Euclidean test against the common estimate and its small-signal witness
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
/-- `margin` is given by `Original.dimension ι * (parityFactor T * (2*(4*weight T v)))`. -/
def margin (T : Tuning M G) (ι : Type) [Fintype ι] (v : ℝ) :=
  Original.dimension ι * (parityFactor T * (2*(4*weight T v)))

open scoped Classical in
/-- `threshold` is given by `margin T ι v + 2`. -/
def threshold (T : Tuning M G) (ι : Type) [Fintype ι] (v : ℝ) :=
  margin T ι v + 2

open scoped Classical in
theorem margin_nn (T : Tuning M G) (ι : Type) [Fintype ι] (hv : 1 ≤ v) :
    0 ≤ margin T ι v := by
  have := zero_lt_one.trans_le (weight_ge T hv)
  have := parityFactor_pos T
  unfold margin Original.dimension
  positivity

open scoped Classical in
theorem threshold_ge (T : Tuning M G) (ι : Type) [Fintype ι] (hv : 1 ≤ v) :
    2 ≤ threshold T ι v := le_add_of_nonneg_left (margin_nn _ _ hv)

open scoped Classical in
/-- `survive` is given by `threshold T ι v * t < gap (Original.read B T w) V`. -/
def survive (B : BinaryDevice) (T : Tuning M G) (v t : ℝ) (V : Feature ι)
    (w : Data ι k) : Prop :=
  threshold T ι v * t < gap (Original.read B T w) V

variable {data : Data ι k}

open scoped Classical in
theorem close (ht : 0 < t) (hv : 1 ≤ v) (hb : h = 0 → T.band P n ≤ 2 * (4 * weight T v * t))
    (he : ∀ z, (h = 0 → weightAt T P n z = 1) →
      Original.discrepancy B T P n data z ≤ 2 * (4 * weight T v * t)) :
    gap (Original.read B T data) (target P n) ≤ margin T ι v * t := by
  have hh := zero_lt_one.trans_le (weight_ge T hv)
  have hd : 0 ≤ Original.dimension ι := Real.sqrt_nonneg _
  refine (Original.size_upper _).trans ((mul_le_mul_of_nonneg_left
    (recovered (by positivity) hb he) hd).trans_eq ?_)
  rw [margin]
  ring

open scoped Classical in
theorem Geometry.low (hg : Geometry P n U v h) (ht : 0 < t)
    (hu : gap (target P n) U ≤ t) (T : Tuning M G) (hz : h = 0) :
    T.band P n ≤ 2*(4*weight T v*t) := by
  have hv := zero_lt_one.trans_le hg.lower
  have hh := hg.trace
  rw [hz,zero_add] at hh
  have hA := level_pos T
  have hx : T.band P n ≤ Dark.level T * P.both n :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (P.both_nonneg _)
  refine hx.trans ((mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left hu hv.le)) hA.le).trans ?_)
  unfold weight
  linarith [mul_pos (mul_pos hA hv) ht]

open scoped Classical in
theorem witness (hg : Geometry P n U v h) (ht : 0 < t)
    (hu : gap (target P n) U ≤ t) (he : gap V U ≤ t) (hy : survive B T v t V data) :
    ∃ z, (h = 0 → weightAt T P n z = 1) ∧
      2*(4*weight T v*t) < Original.discrepancy B T P n data z := by
  by_contra! H
  have hx := close ht hg.lower (hg.low ht hu T) H
  have hh := triangle (target P n) U V
  rw [gap_comm U V] at hh
  unfold survive threshold at hy
  linarith [triangle (Original.read B T data) (target P n) V]


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
