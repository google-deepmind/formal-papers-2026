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

public import Papers.quantum_learning_and_measurement.LearnBridgeIdealSurveyTrials

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An actual two-batch program with a prescribed finite-mesh decoder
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
/-- `program` is given by `fun P f => (U.survey T P).avg fun w => f w (U.amount w)`. -/
def program : Eval (Spectrum ι M) (U.Record ι) :=
  fun P f => (U.survey T P).avg fun w => f w (U.amount w)

open scoped Classical in
theorem realized :
    Routine (Dark.Hardware ι M G clean) 2 (U.program T) := by
  let Q : U.First → Eval (Spectrum ι M) (U.Record ι) :=
    fun w P f => (U.secondLaw T P w).avg fun y => f ⟨w,y⟩ (U.charge ι w)
  have hq (w : U.First) : Routine (Dark.Hardware ι M G clean) 1 (Q w) :=
    (U.subsequent T w).mapped (fun y => (⟨w,y⟩ : U.Record ι))
  have he := Routine.next (count := fun _ => U.prepaid) (P := U.firstLaw T)
    (U.initial_run T) Q hq
  refine Eq.mp (congrArg (Routine (Dark.Hardware ι M G clean) 2) ?_) he
  funext P f
  simp only [program,survey_avg,amount,due_eq,Q,charge]

open scoped Classical in
/-- `best` is given by `Mesh.fit (U.table T w) hm s δ`. -/
def best (hm : 0 ≤ M) (s δ : ℝ) (w : U.Record ι) : Model ι M s :=
  Mesh.fit (U.table T w) hm s δ

open scoped Classical in
/-- `cappedBest` is given by `if N < U.amount w then blank ι hm s else U.best T hm s δ w`. -/
def cappedBest (hm : 0 ≤ M) (s δ : ℝ) (N : ℕ) (w : U.Record ι) :=
  if N < U.amount w then blank ι hm s else U.best T hm s δ w

omit [Nonempty ι] in
open scoped Classical in
theorem supported (hm : 0 ≤ M) (s δ : ℝ) (N : ℕ) (w : U.Record ι) :
    ∀ᵐ x ∂(U.cappedBest T hm s δ N w).val.ν, x ∈ Mesh.mesh M s δ := by
  rw [cappedBest]
  split
  · simp [blank,vacuum]
  exact Mesh.fit_supported _ _ _ _

open scoped Classical in
theorem physical (hm : 0 ≤ M) (s δ : ℝ) (N : ℕ) :
    Info.Policy (Dark.Hardware ι M G clean) (fun f : Model ι M s → ℝ => f) 2 N
      (fun P f => (U.survey T P).avg fun w => f (U.cappedBest T hm s δ N w)) :=
  (U.realized T).truncate _ (blank ι hm s) (fun w _ => U.best T hm s δ w) N


end Plan
end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
