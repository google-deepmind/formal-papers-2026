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

public import Papers.quantum_learning_and_measurement.WordSelectionAngular

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Selecting a laboratory measurement using nonnegative additive weights
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordFamily WordBinary

variable {ι Ω : Type} {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, Nonempty (n i)] {slots : Ω → Finset ι} {S : Stream.Spaces n}
    {X Y D : ∀ i, Mat (n i)} {α : ℝ} {s m : ℕ}

variable (hv : ∀ i, traceless (S i)) (hx : ∀ i, proc (S i) (X i))
    (hy : ∀ i, proc (S i) (Y i))

variable (O : Scheduler slots α) (F : ∀ j, Local (binary hv hx hy j))
    [Fintype Ω] [Nonempty Ω]

variable [DecidableEq ι]

theorem binary_choice (hm : ∀ w, (slots w).card ≤ m)
    (hs : 1 + 6 * (m : ℝ) ≤ factor s)
    {j : Fin 32} (hb : ∀ k, contrast hv hx hy O F s k ≤ contrast hv hx hy O F s j)
    {G : ∀ i : slots ((F j).chosen O s), Mat (n i)}
    (hG : ∀ i : slots ((F j).chosen O s), tester (S i) (G i)) :
    let I := slots ((F j).chosen O s)
    ∃ u H K, Certificate (onWord I S) (onWord I X) (onWord I Y)
      (α * familyT slots S X Y)
      (design (onWord I X) (onWord I Y) ((F j).setting O s) G) u H K :=
  from_score (fun i => hx i) (fun i => hy i) ((F j).valid O s) hG
    (angular hv hx hy O F hm hs hb) (limit hv hx hy O)

theorem binary_sixth (hm : ∀ w, (slots w).card ≤ m) :
    ∃ j, (∀ k, contrast hv hx hy O F (rounds m) k ≤ contrast hv hx hy O F (rounds m) j) ∧
      let I := slots ((F j).chosen O (rounds m))
      achievable (onWord I S) (onWord I X) (onWord I Y) (α * familyT slots S X Y) := by
  obtain ⟨j, _, h⟩ := Finset.univ.exists_max_image
    (contrast hv hx hy O F (rounds m)) Finset.univ_nonempty
  have hb k := h k (Finset.mem_univ k)
  obtain ⟨u,H,K,hc⟩ := binary_choice hv hx hy O F hm (rounds_enough m)
    hb (fun i => uniform_tester (hv i))
  exact ⟨j,hb,_,u,H,K,hc⟩

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
