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

public import Papers.quantum_learning_and_measurement.LearnBridgeGateRisk

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Averaging over the common estimate without assuming independence across projected modes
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
variable {N L i i₀ : ℕ}
variable {steps : Fin (L + 1) → ℕ}

variable [Nonempty ι]

open scoped Classical in
/-- `lossAt` in averaging over the common estimate without assuming independence across projected
modes. -/
def lossAt (B : BinaryDevice) (T : Tuning M G) (P : Spectrum ι M)
    (s t : ℝ) (a : Project.Index ℓ) (steps : Fin (L + 1) → ℕ) (D : Issue) (j : ℕ) :=
  (Project.observeBatch B T P s t ℓ).avg fun data =>
    (screen B T P a.val steps).avg fun w =>
      (D.law B T P a.val).avg fun y =>
        gap (decide B T (scale ι M s) t (Project.estimator B T s t ℓ data a) w
          (Reporting.quoted D B T y)) (target P a.val) ^ (2*j)

open scoped Classical in
/-- `riskCost` is given by `factor T ι (scale ι M s) (Reporting.unitCost T ι j) (2*j)`. -/
def riskCost (T : Tuning M G) (ι : Type) [Fintype ι] (s : ℝ) (j : ℕ) :=
  factor T ι (scale ι M s) (Reporting.unitCost T ι j) (2*j)

open scoped Classical in
theorem riskCost_nn (T : Tuning M G) (hm : 0 ≤ M) (s : ℝ) (j : ℕ) :
    0 ≤ riskCost T ι s j :=
  factor_nn T ι (scale_ge ι hm s) (Reporting.unitCost_nn T hm j) _

open scoped Classical in
theorem mode (T : Tuning M G) (hp : Moment P s) (hs : 0 < s) (hδ : 0 < δ)
    (hb : Valid B t (Project.height s ℓ) (2 * size ℓ) N steps)
    (a : Project.Index ℓ) (hj : 1 ≤ j) (single : Bool) :
    lossAt B T P s t a steps (Reporting.report B s t δ ℓ single) j ≤
      riskCost T ι s j *
        (t^(2*j) / size ℓ^2 +
        min (t^(2*j)) (t^(2*j-1) * Original.size (Project.residual s P ℓ a)) +
        Project.risk B T P s t j a + Reporting.correction T P s δ ℓ j a.val single) := by
  have ht := hb.accuracy
  have hm := P.nonneg
  let D := Reporting.report B s t δ ℓ single
  have hf := Reporting.guarantee B T hp hs (mem_filter.mp a.property).1 ht hδ j single
  have he (data : Project.BatchData B ι s t ℓ) :=
    risk T hb (projection hp a) (Project.estimator B T s t ℓ data a) (by omega : 1 ≤ 2*j)
      (Reporting.unitCost_nn T hm j) (Reporting.correction_nn T P s δ ℓ j a.val single)
      (D.law B T P a.val) (Reporting.quoted D B T) hf
  refine (Law.mono _ he).trans ?_
  rw [Law.left,Law.add,Law.add,Law.const,Law.const]
  have hz := size_pos ℓ
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (add_le_add ?_ le_rfl) le_rfl) le_rfl) (riskCost_nn T hm s j)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hz.le (by linarith) 2)


end Gate
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
