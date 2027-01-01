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

public import Papers.quantum_learning_and_measurement.LearnBridgePlanCap
public import Papers.quantum_learning_and_measurement.LearnBridgeDarkUnrestricted

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A hard cap before any unaffordable batch and an actual positive-mass answer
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

namespace Book
variable (R : Book ι M G)

variable {β ε : ℝ}

open scoped Classical in
/-- `ratio` is given by `factor ι M G s (multiple T ι s β j) j`. -/
def ratio (T : Tuning M G) (ι : Type) [Fintype ι] (s β : ℝ) (j : ℕ) :=
  factor ι M G s (multiple T ι s β j) j

open scoped Classical in
/-- `answer` is given by `if R.limit β j < R.total w then blank ι hm R.s else R.solution hm (2*j)
(R.read w)`. -/
def answer (hm : 0 ≤ M) (β : ℝ) (j : ℕ) (w : R.Scenario) : Model ι M R.s :=
  if R.limit β j < R.total w then blank ι hm R.s else R.solution hm (2*j) (R.read w)

open scoped Classical in
theorem finite_answer (hm : 0 ≤ M) (β : ℝ) (j : ℕ) (w : R.Scenario) :
    ∀ᵐ x ∂(R.answer hm β j w).val.ν, x ∈ R.lattice := by
  rw [answer]
  split
  · simp [blank,vacuum]
  exact R.supported _ _ _

variable [Nonempty ι]

open scoped Classical in
theorem policy (hm : 0 ≤ M) (β : ℝ) (j : ℕ) :
    Info.Policy (Hardware ι M G R.B) (fun f : Model ι M R.s → ℝ => f)
      (R.N+1) (R.limit β j) (fun P f => (R.law P).avg fun w => f (R.answer hm β j w)) :=
  R.routine.truncate _ (blank ι hm R.s) (fun z _ => R.solution hm (2*j) z) _

open scoped Classical in
theorem guarantee (hm : 0 ≤ M) (hp : Moment P R.s) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2 * j)) (hb : 0 < β)
    (he : ratio R.T ι R.s β j * R.δ ≤ ε) :
    (R.law P).avg (fun w => mark (ε < Wick.During.distance G P (R.answer hm β j w).val)) ≤ β := by
  have hh := add_le_add (R.limit_event hp hd hj hb) (R.loss_event hp hd hj hb)
  rw [← Law.add] at hh
  refine ((R.law P).mono ?_).trans (hh.trans (by linarith : β/3 + β/3 ≤ β))
  intro w
  by_cases hu : R.limit β j < R.total w
  · rw [mark_yes hu]
    exact (mark_le _).trans (le_add_of_nonneg_right (mark_pos _))
  by_cases hv : multiple R.T ι R.s β j * R.δ^(2*j) < R.score P (2*j) (R.read w)
  · rw [mark_yes hv]
    exact (mark_le _).trans (le_add_of_nonneg_left (mark_pos _))
  have hk := (hj.exponent hd.positive).1
  have hi := (R.predict hm hp hd (by omega : 1 ≤ j)
    (multiple_pos R.T ι R.s hb j).le (le_of_not_gt hv)).trans he
  rw [answer,ite_eq_right hu,mark_no (not_lt_of_ge hi)]
  exact add_nonneg (mark_pos _) (mark_pos _)

open scoped Classical in
theorem achievable (hm : 0 ≤ M) (hd : Cover R.s R.δ R.J)
    (hj : Project.Strong R.s (2 * j)) (hb : 0 < β)
    (he : ratio R.T ι R.s β j * R.δ ≤ ε) :
    Achievable ι M G R.s β ε R.B (R.N+1) (R.limit β j) :=
  ⟨_,R.policy hm β j,fun _ hp => R.guarantee hm hp hd hj hb he⟩


end Book

end Plan
end Dark
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
