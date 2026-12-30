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

public import Papers.quantum_learning_and_measurement.WordSelectionBinary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One qubit between laboratories using the computed sequence
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open CombFactor WordFamily WordBinary
variable {ι Ω : Type} {P : ι → List Port} {X Y : ∀ i, Sq (P i) ℂ}
  [DecidableEq ι] [Fintype Ω] [Nonempty Ω] {α : ℝ} {m : ℕ}

theorem binary_physical {slots : Ω → Finset ι} (O : Scheduler slots α) (hm : ∀ w, (slots w).card ≤
    m)
    (ha : ∀ i, inputDim (P i) ≠ 0) (ho : ∀ i, outputDim (P i) ≠ 0)
    (hx : ∀ i, proc (portSpace (P i)) (X i)) (hy : ∀ i, proc (portSpace (P i)) (Y i)) :
    letI : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
    let hV : ∀ i, traceless (spaces P i) := fun i => portSpace_traceless (P i)
    ∀ F : ∀ j, Local (binary (X := X) (Y := Y) hV hx hy j), ∃ j : Fin 32,
      (∀ k, contrast hV hx hy O F (rounds m) k ≤ contrast hV hx hy O F (rounds m) j) ∧
      let w := (F j).chosen O (rounds m)
      Physical (fun i : slots w => P i) (onWord (slots w) X) (onWord (slots w) Y)
        (α * familyT slots (spaces P) X Y) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) X) c z) ∧
      (∃ c : ∀ i : slots w, Circuit (P i), ∀ z, realizes (fun i : slots w => P i)
        (onWord (slots w) Y) c z) := by
  let _ : ∀ i, Nonempty (wiresOf P i) := fun i => history_nonempty _ (ha i) (ho i)
  intro hv F
  obtain ⟨j, hb, Z, u, H, K, h⟩ := binary_sixth hv hx hy O F hm
  let w := (F j).chosen O (rounds m)
  have hc : Certificate (spaces (fun i : slots w => P i)) (onWord (slots w) X)
      (onWord (slots w) Y) (α * familyT slots (spaces P) X Y) Z u H K := h
  exact ⟨j, hb, hc.physical (fun i => ha i) (fun i => ho i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hx i),
    realizes_exists (fun i => ha i) (fun i => ho i) (fun i => hy i)⟩


end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
