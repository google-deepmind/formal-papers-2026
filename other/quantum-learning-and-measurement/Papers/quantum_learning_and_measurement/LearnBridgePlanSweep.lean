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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanStopped

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Batch sharing before the projected screening reference exists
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
theorem tail_realized (B : BinaryDevice) (T : Tuning M G) (n : ℤ) (t u : ℝ) (U : Feature ι)
    (v : Sheet ι steps) (hj : j + r = m₀ + 1) :
    Routine (Hardware ι M G B) r (tail B T n t u U j v) := by
  induction r generalizing j v with
  | zero =>
    rw [show j = m₀+1 by omega,tail_full]
    exact Routine.now _
  | succ r ih =>
    by_cases h : Gate.live B T t u U v j
    swap
    · rw [tail_stopped n (by omega) h]
      exact Routine.point _ _ _
    let i : Fin (m₀+1) := ⟨j,by omega⟩
    refine Eq.mp (congrArg (Routine (Hardware ι M G B) (r+1)) (tail_next n i h).symm) ?_
    exact Routine.next (count := fun _ => width ι * steps i)
      (P := fun P => observe B T P n (steps i)) (one_batch ι B T n (steps i))
      (fun x => tail B T n t u U (i.val+1) (Function.update v i x))
      (fun _ => ih _ (by dsimp [i]; omega))

open scoped Classical in
theorem run {A : Type} (B : BinaryDevice) (T : Tuning M G) (n : ℤ) (t u : ℝ)
    (U : A → Feature ι) (steps : Fin (m₀ + 1) → ℕ) :
    Shared (Hardware ι M G B) m₀ (fun a P f => (screen B T P n steps).avg
      (fun w => f (Gate.final B T t u (U a) w) (Gate.work B T t u (U a) w))) := by
  let v : Sheet ι steps := fun _ _ _ => false
  let Q := fun a (x : Data ι (steps 0)) => tail B T n t u (U a) 1 (Function.update v 0 x)
  have hq (a : A) (x : Data ι (steps 0)) :
      Routine (Hardware ι M G B) m₀ (Q a x) :=
    tail_realized _ _ _ _ _ _ _ (by omega)
  have he := Routine.inspect (count := fun _ => width ι*steps 0)
    (P := fun P => observe B T P n (steps 0))
    (one_batch ι B T n (steps 0)) Q hq
  refine Eq.mp (congrArg (Shared (Hardware ι M G B) m₀) ?_) he
  funext a
  have hh : Gate.live B T t u (U a) v 0 := fun i hi => (Nat.not_lt_zero _ hi).elim
  refine (tail_next n 0 hh).symm.trans ?_
  funext P f
  simp only [Fin.val_zero,tail,paste_zero,debt_zero]


end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
