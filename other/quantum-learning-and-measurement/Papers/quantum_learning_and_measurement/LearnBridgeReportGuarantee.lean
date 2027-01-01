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

public import Papers.quantum_learning_and_measurement.LearnBridgeReportReserve

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One-batch and adaptive reporting guarantees in a common data format
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary
namespace Dark
namespace Reporting
open Calibration ProductTest Samples Wick.Readout Bands Spectrum

variable {s M G t u v A b : ℝ} {ℓ l d k j : ℕ} {n : ℤ}
    {ι : Type} [Fintype ι] {P Q : Spectrum ι M} {B : BinaryDevice} {T : Tuning M G}
variable {m δ C : ℝ} {J p : ℕ}

open scoped Classical in
/-- `plannedCost` is given by `rawCost T ι j * (2^j * reserveCost M ^ j + 1)`. -/
def plannedCost (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  rawCost T ι j * (2^j * reserveCost M ^ j + 1)

open scoped Classical in
/-- `supplement` is given by `rawCost T ι j * 2^j * δ^(2*j) * extra P s ℓ n ^ j`. -/
def supplement (T : Tuning M G) (P : Spectrum ι M) (s δ : ℝ) (ℓ j : ℕ) (n : ℤ) :=
  rawCost T ι j * 2^j * δ^(2*j) * extra P s ℓ n ^ j

variable [Nonempty ι]

open scoped Classical in
theorem plannedCost_nn (T : Tuning M G) (hm : 0 ≤ M) (j : ℕ) :
    0 ≤ plannedCost T ι j := by
  have := rawCost_nn (ι := ι) T j
  have := reserveCost_nn hm
  unfold plannedCost
  positivity

open scoped Classical in
theorem supplement_nn (T : Tuning M G) (P : Spectrum ι M) (s δ : ℝ)
    (ℓ j : ℕ) (n : ℤ) : 0 ≤ supplement T P s δ ℓ j n :=
  mul_nonneg (mul_nonneg (mul_nonneg (rawCost_nn _ _) (by positivity))
    ((even_two_mul _).pow_nonneg _)) (pow_nonneg (extra_nn _ _ _ _) _)

open scoped Classical in
/-- `quoted` is given by `Original.read B T w.2`. -/
def quoted (D : Issue) (B : BinaryDevice) (T : Tuning M G) (w : D.Record ι) :=
  Original.read B T w.2

open scoped Classical in
theorem predetermined (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s) (hs : 0 < s)
    (hn : n ∈ shell ℓ) (ht : 0 < t) (hδ : 0 < δ) (j : ℕ) :
    let D := fixedIssue B s t δ ℓ
    (D.law B T P n).avg (fun r => Original.size (quoted D B T r - target P n)^(2*j)) ≤
      plannedCost T ι j * t^(2*j) + supplement T P s δ ℓ j n := by
  have hm := (planned_enough B s ht δ ℓ).1
  have hx := extra_nn P s ℓ n
  have hc := reserveCost_nn P.nonneg
  have hv := planned_variance B hp hs hn ht hδ
  have he := power_pair
    (div_nonneg (add_nonneg B.rho_nonneg (P.both_nonneg n)) hm.pos.le)
    (by positivity) (by positivity) hv j
  let f (y : Data ι (Original.repetitions B (planned B s t δ ℓ))) :=
    Original.size (Original.read B T y - target P n)^(2*j)
  refine (Issue.fixed_avg B T P n _ f).trans_le ?_
  refine (Original.original_moment B T P n j hm.pos).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add he (pow_le_pow_left₀
    (div_nonneg zero_le_one hm.pos.le) (hm.inverse ht) (2*j))) (rawCost_nn T j)).trans_eq ?_
  rw [plannedCost,supplement,mul_pow _ (t^2),mul_pow (δ^2),pow_mul,pow_mul]
  ring

open scoped Classical in
/-- `report` is given by `if single then fixedIssue B s t δ ℓ else adaptiveIssue B t`. -/
def report (B : BinaryDevice) (s t δ : ℝ) (ℓ : ℕ) (single : Bool) :=
  if single then fixedIssue B s t δ ℓ else adaptiveIssue B t

open scoped Classical in
/-- `unitCost` is given by `plannedCost T ι j + pilotCost T ι j`. -/
def unitCost (T : Tuning M G) (ι : Type) [Fintype ι] (j : ℕ) :=
  plannedCost T ι j + pilotCost T ι j

open scoped Classical in
theorem guarantee (B : BinaryDevice) (T : Tuning M G) (hp : Moment P s) (hs : 0 < s)
    (hn : n ∈ shell ℓ) (ht : 0 < t) (hδ : 0 < δ) (j : ℕ) (single : Bool) :
    let D := report B s t δ ℓ single
    (D.law B T P n).avg (fun r => Original.size (quoted D B T r - target P n)^(2*j)) ≤
      unitCost T ι j * t^(2*j) + (if single then supplement T P s δ ℓ j n else 0) := by
  have ht' := pow_nonneg ht.le (2*j)
  cases single
  · exact (adaptive B T P n ht j).trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (plannedCost_nn T P.nonneg j)) ht').trans (le_add_of_nonneg_right
          le_rfl))
  exact (predetermined B T hp hs hn ht hδ j).trans
    (add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (pilotCost_nn T j)) ht') le_rfl)


end Reporting
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
