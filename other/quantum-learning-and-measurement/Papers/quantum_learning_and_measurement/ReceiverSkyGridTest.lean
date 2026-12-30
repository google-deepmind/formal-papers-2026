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

public import Papers.quantum_learning_and_measurement.ReceiverSkyGridInputs

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Checking a row of the inverse by exact integer arithmetic
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open Drift

/-- Abbreviation for `Fin 15 → Point`. -/
abbrev Vector15 := Fin 15 → Point
/-- Abbreviation for `Fin 15 → ℂ`. -/
abbrev Trace15 := Fin 15 → ℂ
/-- `encoded` is given by `fun j => coord (v j)`. -/
def encoded (v : Vector15) : Trace15 := fun j => coord (v j)
/-- `basisDrift` is given by `fun j => realPoint ((j.val:ℤ)^a.val)`. -/
def basisDrift (a : Fin 3) : Vector15 :=
  fun j => realPoint ((j.val:ℤ)^a.val)

/-- `iResponse` has type `Point` in checking a row of the inverse by exact integer arithmetic. -/
def iResponse (w v : Vector15) : Point :=
  (plus (times (w 0) (v 0))
    (plus (times (w 1) (v 1))
    (plus (times (w 2) (v 2))
    (plus (times (w 3) (v 3))
    (plus (times (w 4) (v 4))
    (plus (times (w 5) (v 5))
    (plus (times (w 6) (v 6))
    (plus (times (w 7) (v 7))
    (plus (times (w 8) (v 8))
    (plus (times (w 9) (v 9))
    (plus (times (w 10) (v 10))
    (plus (times (w 11) (v 11))
    (plus (times (w 12) (v 12))
    (plus (times (w 13) (v 13))
    (times (w 14) (v 14))))))))))))))))

/-- `gridResponse` is given by `∑ j, coord (w j)*z j`. -/
def gridResponse (w : Vector15) (z : Trace15) : ℂ :=
  ∑ j, coord (w j)*z j

theorem exact_response (w v : Vector15) :
    gridResponse w (encoded v) = coord (iResponse w v) := by
  simp [gridResponse,encoded,iResponse,Fin.sum_univ_succ]

/-- `codeXY` is given by `(p.x,p.y)`. -/
def codeXY (p : Point) := (p.x,p.y)

theorem code_eq (p q : Point) (h : codeXY p = codeXY q) :
    coord p = coord q := by
  have h₁ : p.x = q.x := congrArg Prod.fst h
  have h₂ : p.y = q.y := congrArg Prod.snd h
  simp only [coord,h₁,h₂]

/-- Abbreviation for `(∀ a, codeXY (iResponse w (basisDrift a)) = codeXY Drift.zero) ∧ (∀ i,
codeXY (iResponse w (gridCentres i)) = codeXY (if i = t then pivot else Drift.zero))`. -/
abbrev dualOK (t : Fin 12) (w : Vector15) : Prop :=
  (∀ a, codeXY (iResponse w (basisDrift a)) = codeXY Drift.zero) ∧
  (∀ i, codeXY (iResponse w (gridCentres i)) = codeXY (if i = t then pivot else Drift.zero))

theorem reads_target (t : Fin 12) (w : Vector15) (h : dualOK t w) (i : Fin 12) :
    gridResponse w (encoded (gridCentres i)) = if i = t then coord pivot else 0 := by
  rw [exact_response,code_eq _ _ (h.2 i)]
  split <;> simp

theorem cancels_drift (t : Fin 12) (w : Vector15) (h : dualOK t w) (a : Fin 3) :
    gridResponse w (encoded (basisDrift a)) = 0 := by
  rw [exact_response,code_eq _ _ (h.1 a),coord_zero]

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
