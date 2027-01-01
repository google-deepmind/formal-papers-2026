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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinTransport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A controlled interaction path for one extra spin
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

open Setting
namespace Register
variable [CompleteSpace E] [CompleteSpace H]

variable (S : Bath H 1) (C : Clock) (Yread : Bool) (M : Bath E a)

/-- `field` is given by `if t < b then orientedSpin (C.label t).1 (C.label t).2 k else lift
(S.field k t)`. -/
def field (b : ℝ) (k : Fin 3) (t : ℝ) : Op (Q H) :=
  if t < b then orientedSpin (C.label t).1 (C.label t).2 k else lift (S.field k t)

theorem field_adjoint (b : ℝ) (k : Fin 3) (t : ℝ) :
    star (field S C b k t) = field S C b k t := by
  rw [field]
  split
  · exact orientedSpin_star _ _ _
  rw [star_lift,field_star]

/-- `expand` in A controlled interaction path for one extra spin. -/
def expand (b : ℝ) : Bath (Q H) 1 where
  e := prepare Yread S.e
  unit := (prepare_unit _ _).trans S.unit
  field := field S C b
  hermitian k t u v := by
    have hs := field_adjoint S C b k t
    rw [ContinuousLinearMap.star_eq_adjoint] at hs
    simpa only [hs] using (ContinuousLinearMap.adjoint_inner_left (field S C b k t) v u)
  bochner k := StronglyMeasurable.ite (p := fun t => t < b) measurableSet_Iio
    (C.strong (f := fun j g _ => orientedSpin j g k) (fun _ _ => stronglyMeasurable_const))
    (lift.continuous.comp_stronglyMeasurable (S.bochner k))
  bound k t := by
    rw [field]
    split
    · exact orientedSpin_norm _ _ _
    exact (lift_bound _).trans (S.bound _ _)

theorem early (ht : t < b) (k : Fin 3) :
    (expand S C Yread b).field k t = orientedSpin (C.label t).1 (C.label t).2 k :=
  ite_eq_left ht

theorem late (ht : b ≤ t) (k : Fin 3) :
    (expand S C Yread b).field k t = lift (S.field k t) :=
  ite_eq_right ht.not_gt

theorem first_run (hl : l ≤ b) (v : E) :
    evolve (interaction (expand S C Yread b) M) l b (atom v (expand S C Yread b).e) =
      place S.e (C.run M l b (prepare Yread v)) := by
  have hh (t) (ht : t ∈ Set.Ico l b) (w : Q E) :
      place S.e (C.gen M t w) =
        interaction (expand S C Yread b) M t (place S.e w) := by
    simp only [interaction,early S C Yread ht.2,Clock.gen,dressed_place]
  rw [Clock.run,evolve_intertwine (C.generator M) (interaction_generator _ _) hl _
    hh,place_prepare]
  rfl


end Register
end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
