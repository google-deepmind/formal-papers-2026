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

public import Papers.quantum_learning_and_measurement.WordBinaryChoice
public import Papers.quantum_learning_and_measurement.StreamSweep

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Serial and parallel realizations in any order

The order is an arbitrary enumeration of a finite index type. The same
two causal arms in each laboratory work for every such enumeration,
for all physical inputs and for every choice of their purifications.
-/

open Matrix Phase
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordBinary
open CombFactor CombFactor.Network

variable {I : Type} {P : I → List Port} {m : ℕ}

/-- Abbreviation for `history (P i)`. -/
abbrev wiresOf (P : I → List Port) (i : I) : Type := history (P i)
/-- Abbreviation for `fun i => portSpace (P i)`. -/
abbrev spaces (P : I → List Port) : Stream.Spaces (wiresOf P) :=
  fun i => portSpace (P i)

/-- `controls` in serial and parallel realizations in any order. -/
def controls (e : Fin m ≃ I) (a b : ∀ i, Arm (P i)) (c : ∀ i, Circuit (P i)) (z : I → ℂ) :=
  siteArms (P := fun t => P (e t)) (fun t => a (e t)) (fun t => b (e t))
    (fun t => c (e t)) (fun t => z (e t))

/-- `sequential` is given by `serial (controls e a b c z) u`. -/
def sequential (e : Fin m ≃ I) (a b : ∀ i, Arm (P i)) (c : ∀ i, Circuit (P i)) (z : I → ℂ)
    (u : ℂ) := serial (controls e a b c z) u

/-- On the empty sequence only the initial qubit is measured. -/
def parallel (e : Fin m ≃ I) (a b : ∀ i, Arm (P i)) (c : ∀ i, Circuit (P i)) (z : I → ℂ)
    (u : ℂ) :=
  if hm : 1 ≤ m then simultaneous (controls e a b c z) u hm else (1 + u.re) / 2

theorem readouts_eq (e : Fin m ≃ I) (a b : ∀ i, Arm (P i)) (c : ∀ i, Circuit (P i))
    (z : I → ℂ) (u : ℂ) (hc : ∀ i, (c i).ValidAt (z i)) :
    parallel e a b c z u = sequential e a b c z u := by
  unfold parallel sequential
  split
  · exact equal_readouts (fun t => branchUnit _ _ (hc (e t))) _ _
  · have h : m = 0 := by omega
    subst m
    simp [serial, sweep, phaseEffect_prob]

variable [Fintype I]

theorem ordered_bit (e : Fin m ≃ I) {a b : ∀ i, Arm (P i)} {Z : ∀ i, Sq (P i) ℂ}
    (he : ∀ i, (a i).wiresᴴ * (b i).wires = (outputDim (P i) : ℂ) • Z i)
    (c : ∀ i, Circuit (P i)) (z : I → ℂ) (u : ℂ) (hc : ∀ i, (c i).ValidAt (z i)) :
    sequential e a b c z u = Stream.phaseBit (n := wiresOf P)
      u (fun i => (c i).scaled (z i)) Z := by
  rw [sequential, controls, serial_eq (Z := fun t => Z (e t))
    (fun t => he (e t)) (fun t => hc (e t))]
  unfold Stream.phaseBit
  rw [e.prod_comp (fun i => ((c i).scaled (z i) * Z i).trace)]

variable [DecidableEq I] {X Y Z : ∀ i, Sq (P i) ℂ}
  {u : ℂ} {H K : Mat (∀ i, wiresOf P i)} {T : ℝ}

/-- Exact equality to the certified acceptance probability on the whole physical slice. -/
theorem Certificate.realize (h : Certificate (spaces P) X Y T Z u H K)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0) :
    ∃ a b : ∀ i, Arm (P i),
      (∀ i, (a i).wiresᴴ * (b i).wires = (outputDim (P i) : ℂ) • Z i) ∧
      ∀ (m : ℕ) (e : Fin m ≃ I) (c : ∀ i, Circuit (P i)) (z : I → ℂ),
        (∀ i, (c i).ValidAt (z i)) →
        sequential e a b c z u = rp H (Stream.tensor (n := wiresOf P)
          (fun i => (c i).scaled (z i))) ∧
        parallel e a b c z u = sequential e a b c z u := by
  choose a b he using fun i => arms_realized (ha i) (ho i) (h.feasible i)
  refine ⟨a, b, he, fun _ e c z hc => ⟨?_, readouts_eq e a b c z u hc⟩⟩
  rw [ordered_bit e he c z u hc]
  exact (h.probability _ (fun i => (c i).physical (z i) (hc i))).symm


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
