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

public import Papers.quantum_learning_and_measurement.LearnBridgeGaussianRate
public import Papers.quantum_learning_and_measurement.LearnBridgeMeshPerformance
public import Papers.quantum_learning_and_measurement.LearnBridgeIdealSettings

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Every pilot and parity bit in the noiseless survey is a physical setting
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick
namespace Readout


open Calibration ProductTest Samples Bands Tuning

variable {G σ δ C r : ℝ} {J : ℕ} [Nonempty ι]
  (T : Tuning M G) (P : Spectrum ι M)

namespace Plan
variable (U : Plan)
variable {β ε : ℝ} {N : ℕ}
open Operational (clean)
open Fleet

open scoped Classical in
theorem seen_clean (a : Set.Icc (0 : ℝ) 1) : Dark.seen clean a = a := by
  apply Subtype.ext
  simp [Dark.seen,clean]

open scoped Classical in
theorem pilot_test (n : ℤ) :
    Dark.Hardware ι M G clean Bool (fun P => coin (T.rate P n)) := by
  have he := Dark.allowed_pilot ι clean T n
  simp only [Dark.pilot,seen_clean] at he
  exact he

omit [Nonempty ι] in
open scoped Classical in
theorem parity_test (n : ℤ) (z : Station ι) :
    Dark.Hardware ι M G clean Bool (fun P => coin (T.event P n z)) := by
  have he := Dark.allowed_read clean T n (false,z)
  simp only [seen_clean] at he
  exact he

open scoped Classical in
theorem initial_run :
    Routine (Dark.Hardware ι M G clean) 1
      (fun P f => (U.firstLaw T P).avg fun w => f w U.prepaid) :=
  Routine.stocks (U := U.Prelude) (fun _ _ => false) (fun n P => U.initial T P n)
    (fun n => U.pilots n) (fun n => Dark.repeated (pilot_test T n.val) (U.pilots n))

omit [Nonempty ι] in
open scoped Classical in
theorem repeat_run (n : ℤ) (k : ℕ) :
    Routine (Dark.Hardware ι M G clean) 1
      (fun P f => (T.batch P n k).avg fun w => f w (Fintype.card (Station ι) * k)) := by
  have he := Routine.stocks (U := fun _ : Station ι => Outcomes k) (fun _ _ => false)
    (fun z P => iid (coin (T.event P n z)) k) (fun _ => k)
    (fun z => Dark.repeated (parity_test T n z) k)
  simp only [sum_const,card_univ,smul_eq_mul] at he
  exact he

open scoped Classical in
/-- `charge` is given by `∑ n : U.frame, Fintype.card (Station ι) * repeats (U.multiplier n) (w
n)`. -/
def charge (ι : Type) [Fintype ι] (w : U.First) :=
  ∑ n : U.frame, Fintype.card (Station ι) * repeats (U.multiplier n) (w n)

omit [Nonempty ι] in
open scoped Classical in
theorem subsequent (w : U.First) :
    Routine (Dark.Hardware ι M G clean) 1
      (fun P f => (U.secondLaw T P w).avg fun y => f y (U.charge ι w)) :=
  Routine.stocks (U := fun n : U.frame => U.Stage ι n (w n)) (fun _ _ _ => false)
    (fun n P => U.additional T P n (w n))
    (fun n => Fintype.card (Station ι) * repeats (U.multiplier n) (w n))
    (fun n => repeat_run T n.val _)


end Plan
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
