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

public import Papers.quantum_learning_and_measurement.PaperAuditFifthChoice
public import Papers.quantum_learning_and_measurement.WordBinaryNetwork

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A physical one-fifth guarantee in every order and in parallel
-/

noncomputable section
namespace QuantumLearning.Fifth

open Finset Matrix _root_.Papers.quantum_learning_and_measurement.Phase WordBinary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open CombFactor WordFamily
open scoped Matrix

variable {ι : Type} {P : ι → List Port}
  {X Y Z : ∀ i, Sq (P i) ℂ} {u : ℂ} {T : ℝ}

/-- `PhysicalFifth` has type `Prop` in A physical one-fifth guarantee in every order and in
parallel. -/
def PhysicalFifth (P : ι → List Port) (X Y : ∀ i, Sq (P i) ℂ) (T : ℝ) : Prop :=
  ∃ (a b : ∀ i, Arm (P i)) (u : ℂ), u * conj u = 1 ∧
    (∀ (m : ℕ) (hm : 1 ≤ m) (t : Fin m), axes hm u t * conj (axes hm u t) = 1) ∧
    ∀ (m : ℕ) (e : Fin m ≃ ι) (c₀ c₁ : ∀ i, Circuit (P i)) (z₀ z₁ : ι → ℂ),
      realizes P X c₀ z₀ → realizes P Y c₁ z₁ →
        T / 5 ≤ sequential e a b c₁ z₁ u - sequential e a b c₀ z₀ u ∧
        T / 5 ≤ parallel e a b c₁ z₁ u - parallel e a b c₀ z₀ u

variable [DecidableEq ι]

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

/-- Binary discrimination with a choice of sequence, including adaptive competitors. -/
theorem network_fifth (slots : Ω → Finset ι)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i)) :
    ∃ w : Ω, PhysicalFifth (fun i : slots w => P i) (onWord (slots w) X) (onWord (slots w) Y)
        (familyT slots (spaces P) X Y) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) X) c z) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) Y) c z) := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  obtain ⟨w, Z, u, H, K, h⟩ := family_fifth (S := spaces P) (X := X) (Y := Y) slots
    (fun i => portSpace_traceless _) hx hy
  have hc : Certificate (spaces (fun i : slots w => P i)) (onWord (slots w) X)
      (onWord (slots w) Y) (6 * (familyT slots (spaces P) X Y / 5)) Z u H K := h
  have hp := hc.physical (fun i => ha i) (fun i => ho i)
  unfold Physical at hp
  simp only [mul_div_cancel_left₀ _ (by norm_num : (6:ℝ) ≠ 0)] at hp
  exact ⟨w, hp,
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hx i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hy i)⟩

end QuantumLearning.Fifth
end

end Papers.quantum_learning_and_measurement
