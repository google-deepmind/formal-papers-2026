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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockMoment

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Moving the annihilator and creator to opposite vacuum boundaries
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}
variable {α : Type} {L S : List α} {j : ℕ} {x₀ y₀ : α} (A : α → E)
variable [LinearOrder α]

theorem moment_left (h : (L ++ S).Pairwise (· ≤ ·))
    (ha : ∀ y ∈ L, y ≤ x₀) (hk : L.length ≤ k) :
    inner ℂ (lowerOp k (A x₀) (wordKet A k L.reverse)) (wordKet A k S) =
      (L.map fun y => link A x₀ y * moment A k ((L++S).erase y)).sum := by
  have hl : L.reverse.Pairwise (fun a b => b ≤ a) :=
    List.pairwise_reverse.mpr (List.pairwise_append.mp h).1
  rw [annihilate A (fun _ _ h₁ h₂ => le_antisymm h₂ h₁) _ hl
    (by simpa using hk),list_inner_left,List.map_reverse,List.sum_reverse]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  have hp : (L.reverse.erase y).reverse.Sublist L := by
    simpa using (List.erase_sublist (l := L.reverse) (a := y)).reverse
  have he : (L.reverse.erase y).reverse.Perm (L.erase y) :=
    (List.reverse_perm _).trans ((List.reverse_perm L).erase y)
  rw [inner_smul_left,inner_conj_symm,link_right A (ha y hy),List.erase_append_left _ hy,
    ← moment_perm A k (he.append_right S),moment_split A k (h.sublist (hp.append_right S)),
    List.reverse_reverse]

theorem moment_right (h : (L ++ S).Pairwise (· ≤ ·))
    (ha : ∀ y ∈ S, x₀ ≤ y) (hk : S.length ≤ k) :
    inner ℂ (wordKet A k L.reverse) (lowerOp k (A x₀) (wordKet A k S)) =
      (S.map fun y => link A x₀ y * moment A k ((L++S).erase y)).sum := by
  have hs := (List.pairwise_append.mp h).2.1
  rw [annihilate A (fun _ _ => le_antisymm) _ hs hk,list_inner_right]
  refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
  have he : (L++S.erase y).Perm ((L++S).erase y) := by
    refine List.perm_append_comm.trans ?_
    rw [← List.erase_append_left _ hy]
    exact List.perm_append_comm.erase _
  rw [inner_smul_right,link_left A (ha y hy),← moment_perm A k he,
    moment_split A k (h.sublist (List.erase_sublist.append_left _))]


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
