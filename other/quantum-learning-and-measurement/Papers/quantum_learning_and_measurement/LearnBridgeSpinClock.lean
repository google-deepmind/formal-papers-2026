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

public import Papers.quantum_learning_and_measurement.LearnBridgeOperationalKet

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Deterministic gate schedules and their interval generators
-/

open Finset MeasureTheory
open scoped ENNReal
noncomputable section
namespace QuantumLearning.Control

open Mesh

variable {p q n m : ℕ} {T a δ : ℝ}

open LastTime
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
namespace Spin
open Probe Volterra Joint

variable {l b r t : ℝ} {j : Fin 3} {g : Choice}

/-- Clock in deterministic gate schedules and their interval generators. -/
inductive Clock
  | fixed (j : Fin 3) (g : Choice)
  | splice (b : ℝ) (P Q : Clock)

namespace Clock

/-- `label` in deterministic gate schedules and their interval generators. -/
def label : Clock → ℝ → Fin 3 × Choice
  | .fixed j g, _ => (j,g)
  | .splice b P Q, t => if t < b then P.label t else Q.label t

theorem strong (P : Clock) {V : Type*} [TopologicalSpace V] {f : Fin 3 → Choice → ℝ → V}
    (hf : ∀ j g, StronglyMeasurable (f j g)) :
    StronglyMeasurable (fun t => f (P.label t).1 (P.label t).2 t) := by
  induction P with
  | fixed j g => exact hf j g
  | splice b P Q hp hq =>
    classical
    convert StronglyMeasurable.piecewise (s := Set.Iio b) measurableSet_Iio hp hq using 1
    · funext t
      by_cases h : t < b <;> simp [label, Set.piecewise, h]
    · exact Classical.decPred _

variable [CompleteSpace E] (P Q : Clock) (M : Bath E a)

/-- `gen` is given by `dressed M (P.label t).1 (P.label t).2 t`. -/
def gen (t : ℝ) := dressed M (P.label t).1 (P.label t).2 t

theorem generator : Generator (P.gen M) (3*a) :=
  ⟨P.strong (f := dressed M) (fun j g => (dressed_generator M j g).measurable),
    fun t => (dressed_generator M _ _).limited t⟩

/-- `run` is given by `evolve (P.gen M) l r`. -/
def run (l r : ℝ) := evolve (P.gen M) l r

theorem fixed_run (hl : l ≤ r) (j : Fin 3) (g : Choice) (v : Spin.Q E) :
    (fixed j g).run M l r v = star (gate j g) (evolve (raw M) l r (gate j g v)) :=
  congrArg (fun A : Op (Spin.Q E) => A v) (dressed_evolve M j g hl)

theorem splice_run (hl : l ≤ b) (hr : b ≤ r) (v : Spin.Q E) :
    (splice b P Q).run M l r v = Q.run M b r (P.run M l b v) := by
  have hh := (splice b P Q).generator M
  have h₁ : Set.EqOn ((splice b P Q).gen M) (P.gen M) (Set.Ico l b) := by
    intro t ht
    simp [gen,label,ht.2]
  have h₂ : Set.EqOn ((splice b P Q).gen M) (Q.gen M) (Set.Ico b r) := by
    intro t ht
    simp [gen,label,ht.1.not_gt]
  rw [run,evolve_split hh hl hr,evolve_congr hh (P.generator M) hl h₁,
    evolve_congr hh (Q.generator M) hr h₂]
  rfl


end Clock
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
