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

public import Papers.quantum_learning_and_measurement.WordBinaryReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The one-sixth guarantee for physical networks

The preselected word is used with a single control qubit between
laboratories or with the simultaneous parity readout. Both promises
have circuit realizations. The same arms and phase give the stated
signed contrast for every pair of realizations and every order.
-/

open Matrix Phase
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordBinary
open CombFactor WordFamily

variable {ι : Type} {P : ι → List Port}
  {X Y Z : ∀ i, Sq (P i) ℂ} {u : ℂ} {T : ℝ}

/-- `realizes` is given by `(∀ i, (c i).ValidAt (z i)) ∧ (∀ i, (c i).scaled (z i) = X i)`. -/
def realizes (P : ι → List Port) (X : ∀ i, Sq (P i) ℂ)
    (c : ∀ i, Circuit (P i)) (z : ι → ℂ) : Prop :=
  (∀ i, (c i).ValidAt (z i)) ∧ (∀ i, (c i).scaled (z i) = X i)

theorem realizes_exists (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) :
    ∃ c, ∀ z, realizes P X c z := by
  choose c hc using fun i => portProcess_realized (ha i) (ho i) (hx i)
  exact ⟨c, fun z => ⟨fun i => (hc i (z i)).1, fun i => (hc i (z i)).2⟩⟩

/-- `Physical` has type `Prop` in the one-sixth guarantee for physical networks. -/
def Physical (P : ι → List Port) (X Y : ∀ i, Sq (P i) ℂ) (T : ℝ) : Prop :=
  ∃ (a b : ∀ i, Arm (P i)) (u : ℂ), u * conj u = 1 ∧
    (∀ (m : ℕ) (hm : 1 ≤ m) (t : Fin m), axes hm u t * conj (axes hm u t) = 1) ∧
    ∀ (m : ℕ) (e : Fin m ≃ ι) (c₀ c₁ : ∀ i, Circuit (P i)) (z₀ z₁ : ι → ℂ),
      realizes P X c₀ z₀ → realizes P Y c₁ z₁ →
        T / 6 ≤ sequential e a b c₁ z₁ u - sequential e a b c₀ z₀ u ∧
        T / 6 ≤ parallel e a b c₁ z₁ u - parallel e a b c₀ z₀ u

variable [DecidableEq ι]

section Fixed
variable [Fintype ι] {H K : Mat (∀ i, wiresOf P i)}

theorem Certificate.physical (h : Certificate (spaces P) X Y T Z u H K)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0) :
    Physical P X Y T := by
  obtain ⟨a, b, he, _⟩ := h.realize ha ho
  refine ⟨a, b, u, h.unit, fun _ hm => axes_unit hm h.unit, ?_⟩
  intro m e c₀ c₁ z₀ z₁ hx hy
  rw [readouts_eq e a b c₀ z₀ u hx.1, readouts_eq e a b c₁ z₁ u hy.1, and_self,
    ordered_bit e he c₀ z₀ u hx.1, ordered_bit e he c₁ z₁ u hy.1,
    funext hx.2, funext hy.2]
  exact h.contrast

theorem list_network_sixth (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i)) :
    Physical P X Y (Stream.tAll (spaces P) X Y) := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨_, _, _, _, h⟩ := list_sixth (V := spaces P) (X := X) (Y := Y)
    (fun i => portSpace_traceless _) hx hy
  exact h.physical ha ho

end Fixed

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Binary discrimination with a choice of sequence, including adaptive competitors. -/
theorem network_sixth (slots : Ω → Finset ι)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i)) :
    ∃ w : Ω, Physical (fun i : slots w => P i) (onWord (slots w) X) (onWord (slots w) Y)
        (familyT slots (spaces P) X Y) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) X) c z) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) Y) c z) := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨w, Z, u, H, K, h⟩ := family_sixth (S := spaces P) (X := X) (Y := Y) slots
    (fun i => portSpace_traceless _) hx hy
  have hc : Certificate (spaces (fun i : slots w => P i)) (onWord (slots w) X)
      (onWord (slots w) Y) (familyT slots (spaces P) X Y) Z u H K := h
  exact ⟨w, hc.physical (fun i => ha i) (fun i => ho i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hx i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hy i)⟩


end QuantumLearning.WordBinary
end

end Papers.quantum_learning_and_measurement
