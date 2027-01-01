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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpinTerminal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Purifying a predetermined sequence of laboratory slots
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

open Register

/-- Fields of `Rack` for purifying a predetermined sequence of laboratory slots: `H`, `G`,
`system`, `read`, `contract`. -/
structure Rack where
  /-- `Rack.H` has type `Type`. -/
  H : Type
  /-- `Rack.G` has type `Type`. -/
  G : Type
  [normH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  [completeH : CompleteSpace H]
  [normG : NormedAddCommGroup G]
  [innerG : InnerProductSpace ℂ G]
  /-- `Rack.system` has type `Bath H 1`. -/
  system : Bath H 1
  /-- `Rack.read` has type `ℂ → H →L[ℂ] G`. -/
  read : ℂ → H →L[ℂ] G
  /-- `Rack.contract` has type `∀ z, ‖z‖ = 1 → ‖read z‖ ≤ 1`. -/
  contract : ∀ z, ‖z‖ = 1 → ‖read z‖ ≤ 1

attribute [instance] Rack.normH Rack.innerH Rack.completeH Rack.normG Rack.innerG

theorem update_unit (isY positive : Bool) {z c : ℂ} (hz : ‖z‖ = 1) (hc : ‖c‖ = 1) :
    ‖update isY positive (z*c)‖ = 1 := by
  rw [update]
  split <;> simp [hz,hc]

/-- `Rack.coin` in purifying a predetermined sequence of laboratory slots. -/
def Rack.coin (imag : Bool) : Rack where
  H := ℂ
  G := ℂ
  system := stopped
  read := terminal imag
  contract _ h := terminal_bound imag h

/-- `Rack.insert` in purifying a predetermined sequence of laboratory slots. -/
def Rack.insert (R : Rack) (b : ℝ) (C : Clock) (isY : Bool) (c : ℂ) (hc : ‖c‖ = 1) :
    Rack where
  H := Q R.H
  G := Q R.G
  system := expand R.system C isY b
  read z := switch isY (R.read (update isY true (z*c))) (R.read (update isY false (z*c)))
  contract _ hz := switch_bound _ (R.contract _ (update_unit _ _ hz hc))
    (R.contract _ (update_unit _ _ hz hc))

/-- `Plan.purify` in purifying a predetermined sequence of laboratory slots. -/
def Plan.purify (imag : Bool) : {l r : ℝ} → Plan l r → Rack
  | _, _, .finish _ => Rack.coin imag
  | _, _, .step (b := b) _ C isY c hc tail => (tail.purify imag).insert b C isY c hc

/-- `Rack.run` is given by `Register.run R.system (R.read z) M l r v`. -/
def Rack.run (R : Rack) (M : Bath E a) (l r : ℝ) (z : ℂ) (v : E) :=
  Register.run R.system (R.read z) M l r v

theorem Rack.insert_run [CompleteSpace E] (R : Rack) (C : Clock)
    (isY : Bool) (c : ℂ) (hc : ‖c‖ = 1) (M : Bath E a) (hl : l ≤ b) (hr : b ≤ r)
    (z : ℂ) (v : E) :
    (R.insert b C isY c hc).run M l r z v =
      R.run M b r (update isY true (z*c)) (outcome isY true (C.run M l b (prepare isY v))) +
      R.run M b r (update isY false (z*c)) (outcome isY false (C.run M l b (prepare isY v))) :=
  switch_run R.system C isY (R.read _) (R.read _) M hl hr v

theorem Plan.purifies [CompleteSpace E] (P : Plan l r) (imag : Bool) (M : Bath E a)
    {z : ℂ} (hz : ‖z‖ = 1) (v : E) :
    (P.purify imag).run M l r z v = P.mass M imag z v := by
  induction P generalizing v z with
  | finish _ => exact terminal_run imag M _ _ hz v
  | step hl C isY c hc tail ih =>
    rw [purify,Rack.insert_run _ _ _ _ _ _ hl tail.ordered,ih (update_unit _ _ hz hc),
      ih (update_unit _ _ hz hc),mass]


end Spin
end QuantumLearning.Control
end

end Papers.quantum_learning_and_measurement
