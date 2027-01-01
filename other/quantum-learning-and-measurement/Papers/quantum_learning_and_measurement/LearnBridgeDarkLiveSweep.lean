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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkStoppedSweep

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Law and charge of a nonanticipating screen with a random reference
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Dark
open Calibration ProductTest Samples

variable {I X : Type} [Fintype I] [Fintype X] {Y : I → Type} [∀ i, Fintype (Y i)]
  {L : Law X} {f : X → ℝ} {p : Set.Icc (0 : ℝ) 1} {k j r : ℕ}
  {B : BinaryDevice} {q a b c d h δ ε : ℝ}

variable {R u A : ℝ}

open Wick.Readout
variable {G D : ℝ} {T : Tuning M G} {P Q : Spectrum ι M}

open Bands Spectrum
variable {J ℓ l : ℕ} {S : Finset ℤ} {σ α β C : ℝ}

variable {K N p₀ : ℕ} {η : ℝ}

variable {F : ℤ → Feature ι}

variable {H : ℤ → Feature ι}

variable {a₀ m₀ i₀ : ℕ}

open Fleet

namespace Sequence

variable {steps : Fin (m₀ + 1) → ℕ} {U : Feature ι} {w₀ : Sheet ι steps}

open scoped Classical in
theorem tail_realized (B : BinaryDevice) (T : Tuning M G) (n : ℤ) (u : ℝ) (U : Feature ι)
    (v : Sheet ι steps) (hj : j + r = m₀ + 1) :
    Routine (Hardware ι M G B) r (tail B T n u U j v) := by
  induction r generalizing j v with
  | zero =>
    rw [show j = m₀+1 by omega,tail_full]
    exact Routine.now _
  | succ r ih =>
    by_cases h : Ready B T u U v j
    swap
    · rw [tail_stopped n (by omega) h]
      exact Routine.point _ _ _
    let i : Fin (m₀+1) := ⟨j,by omega⟩
    refine Eq.mp (congrArg (Routine (Hardware ι M G B) (r+1)) (tail_next n i h).symm) ?_
    exact Routine.next (count := fun _ => width ι * steps i)
      (P := fun P => observe B T P n (steps i)) (one_batch ι B T n (steps i))
      (fun x => tail B T n u U (i.val+1) (Function.update v i x))
      (fun _ => ih _ (by dsimp [i]; omega))

open scoped Classical in
theorem run {A : Type} (B : BinaryDevice) (T : Tuning M G) (n : ℤ) (u : ℝ)
    (U : A → Feature ι) (steps : Fin (m₀ + 1) → ℕ) :
    Shared (Hardware ι M G B) m₀ (fun a P f => (screen B T P n steps).avg
      (fun w => f (Passed B T u (U a) w) (sweepCost B T u (U a) w))) := by
  let v : Sheet ι steps := fun _ _ _ => false
  let Q := fun a (x : Data ι (steps 0)) => tail B T n u (U a) 1 (Function.update v 0 x)
  have hq (a : A) (x : Data ι (steps 0)) :
      Routine (Hardware ι M G B) m₀ (Q a x) :=
    tail_realized _ _ _ _ _ _ (by omega)
  have he := Routine.inspect (count := fun _ => width ι*steps 0)
    (P := fun P => observe B T P n (steps 0))
    (one_batch ι B T n (steps 0)) Q hq
  refine Eq.mp (congrArg (Shared (Hardware ι M G B) m₀) ?_) he
  funext a
  have hh : Ready B T u (U a) v 0 := fun i hi => (Nat.not_lt_zero _ hi).elim
  refine (tail_next n 0 hh).symm.trans ?_
  funext P f
  simp only [Fin.val_zero,tail,paste_zero,debt_zero]


end Sequence
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
