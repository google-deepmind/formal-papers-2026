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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkRemainder

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Conditional law of the next actually used screening setting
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
/-- `tail` is given by `fun P f => (screen B T P n steps).avg fun w => f (Passed B T u U (paste j
v w)) (debt B T u U j (paste j v w))`. -/
def tail (B : BinaryDevice) (T : Tuning M G) (n : ℤ) (u : ℝ) (U : Feature ι)
    (j : ℕ) (v : Sheet ι steps) : Eval (Spectrum ι M) Prop :=
  fun P f => (screen B T P n steps).avg fun w =>
    f (Passed B T u U (paste j v w)) (debt B T u U j (paste j v w))

open scoped Classical in
theorem tail_stopped (n : ℤ) (hj : j ≤ m₀ + 1) (h : ¬ Ready B T u U w₀ j) :
    tail B T n u U j w₀ = ret False := by
  funext P f
  refine (Law.avg_congr _ (g := fun _ => f False 0) ?_).trans (Law.const _ _)
  intro w
  have hn := mt (before B T u U j w₀ w).mp h
  have he : ¬ Passed B T u U (paste j w₀ w) := fun h' => hn (previous h' hj)
  rw [debt_stopped hn,eq_false he]

open scoped Classical in
theorem tail_full (B : BinaryDevice) (T : Tuning M G) (n : ℤ) (u : ℝ) (U : Feature ι)
    (v : Sheet ι steps) :
    tail B T n u U (m₀+1) v = ret (Passed B T u U v) := by
  funext P f
  simp only [tail,paste_full,debt_full,Law.const,ret]

open scoped Classical in
theorem tail_next (n : ℤ) (i : Fin (m₀ + 1)) (h : Ready B T u U w₀ i.val) :
    tail B T n u U i.val w₀ = (fun P f =>
      (observe B T P n (steps i)).avg (fun x =>
        tail B T n u U (i.val+1) (Function.update w₀ i x) P
          (fun p k => f p (width ι * steps i + k)))) := by
  funext P f
  refine (refresh_if (U := fun j => Data ι (steps j))
    (fun j => observe B T P n (steps j)) i
    (fun w => f (Passed B T u U (paste i.val w₀ w)) (debt B T u U i.val (paste i.val w₀ w)))
    (fun x w =>
      f (Passed B T u U (paste (i.val+1) (Function.update w₀ i x) w))
        (width ι*steps i + debt B T u U (i.val+1)
          (paste (i.val+1) (Function.update w₀ i x) w))) ?_).symm
  intro x w
  have hh := (before B T u U i.val w₀ (Function.update w i x)).mpr h
  rw [debt_next i hh,paste_next]


end Sequence
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
