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

public import Papers.quantum_learning_and_measurement.LearnBridgeDarkHardware

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The direct and adaptively sized reporting assays fit in the declared rounds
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

namespace Issue

open scoped Classical in
/-- `dummy` is given by `⟨fun _ => false,fun _ _ => false⟩`. -/
def dummy (D : Issue) (ι : Type) : D.Record ι :=
  ⟨fun _ => false,fun _ _ => false⟩

variable [Nonempty ι]

open scoped Classical in
/-- `experiment` is given by `fun P f => (D.law B T P n).avg (fun y => f y (D.price y))`. -/
def experiment (D : Issue) (ι : Type) [Fintype ι] [Nonempty ι] (B : BinaryDevice)
    (T : Tuning M G) (n : ℤ) : Eval (Spectrum ι M) (D.Record ι) :=
  fun P f => (D.law B T P n).avg (fun y => f y (D.price y))

open scoped Classical in
theorem direct (D : Issue) (ι : Type) [Fintype ι] [Nonempty ι] (B : BinaryDevice)
    (T : Tuning M G) (n : ℤ) (hd : D.pre = 0) :
    Routine (Hardware ι M G B) 1 (D.experiment ι B T n) := by
  let w : Outcomes D.pre := fun _ => false
  have he := (one_batch ι B T n (D.post w)).mapped
    (fun y => (⟨w,y⟩ : D.Record ι))
  refine Eq.mp (congrArg (Routine (Hardware ι M G B) 1) ?_) he
  funext P f
  rw [experiment,law,joint_avg]
  have h₁ : ∀ u : Outcomes D.pre, u = w := by
    intro u
    funext i
    exact (Nat.not_lt_zero _ (i.isLt.trans_eq hd)).elim
  refine Eq.symm ((Law.avg_congr _ (g := fun _ =>
    (observe B T P n (D.post w)).avg (fun y => f ⟨w,y⟩ (width ι*D.post w))) ?_).trans
    (Law.const _ _))
  intro u
  rw [h₁ u]
  refine Law.avg_congr _ fun y => ?_
  exact congrArg (f ⟨w,y⟩) (show D.pre+width ι*D.post w = width ι*D.post w by omega)

open scoped Classical in
theorem adaptive_two (D : Issue) (ι : Type) [Fintype ι] [Nonempty ι] (B : BinaryDevice)
    (T : Tuning M G) (n : ℤ) :
    Routine (Hardware ι M G B) 2 (D.experiment ι B T n) := by
  let Q : Outcomes D.pre → Eval (Spectrum ι M) (D.Record ι) :=
    fun w P f => (observe B T P n (D.post w)).avg
      (fun y => f ⟨w,y⟩ (width ι*D.post w))
  have hq (w : Outcomes D.pre) : Routine (Hardware ι M G B) 1 (Q w) :=
    (one_batch ι B T n (D.post w)).mapped (fun y => (⟨w,y⟩ : D.Record ι))
  have he := Routine.next (count := fun _ => D.pre)
    (P := fun P => iid (coin (pilot B T P n)) D.pre)
    (repeated (allowed_pilot ι B T n) D.pre) Q hq
  refine Eq.mp (congrArg (Routine (Hardware ι M G B) 2) ?_) he
  funext P f
  rw [experiment,law,joint_avg]
  rfl

open scoped Classical in
theorem run (D : Issue) (ι : Type) [Fintype ι] [Nonempty ι] (B : BinaryDevice)
    (T : Tuning M G) (n : ℤ) (m : ℕ) (hd : m = 0 → D.pre = 0) :
    Routine (Hardware ι M G B) (m+1) (D.experiment ι B T n) := by
  rcases m.eq_zero_or_pos with hm | hm
  · rw [hm]
    exact D.direct ι B T n (hd hm)
  exact (D.adaptive_two ι B T n).delay (by omega)


end Issue
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
