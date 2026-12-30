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

public import Papers.quantum_learning_and_measurement.LearnBridgePort
public import Papers.quantum_learning_and_measurement.LearnBridgeFinite

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A whole collective readout in the port-tree semantics

After k completed specimens the learner's private memory consists of
k independent normalized Choi registers. All Bell inputs are fixed.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open Last Lower
open scoped Kronecker

universe u

variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {pre : Earlier T} {X Y H : Mat (B × T × A)}

variable {D : Type u} [Fintype D] [DecidableEq D] {k t R : ℕ}
  {Ω : Type} [Fintype Ω]

omit [Fintype D] [DecidableEq D] in
theorem empty_register (X : Mat D) :
    route (Equiv.prodCongr (Equiv.refl _) (Equiv.ofUnique PUnit.{u+1} (Fin 0 → D)))
      (bell PUnit.{u+1}) = onRight PUnit.{u+1} (copies 0 X) := by
  ext i j
  rw [route, reindex_apply, submatrix_apply, onRight, kroneckerMap_apply, copies_apply]
  have hu : (1 : Mat PUnit.{u+1}) i.1 j.1 = 1 :=
    by rw [Matrix.one_apply, ite_eq_left (Subsingleton.elim _ _)]
  have hb : ∀ a b, bell PUnit.{u+1} a b = 1 := by
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    simp [bell_entry, invCard]
  rw [hu, hb, prod_of_isEmpty, one_mul]

omit [Fintype D] [DecidableEq D] in
theorem add_register (X : Mat D) :
    route (Equiv.prodCongr (Equiv.refl _) (Fin.consEquiv (fun _ : Fin (k+1) => D)))
      (onRight PUnit.{u+1} (X ⊗ₖ copies k X)) = onRight PUnit.{u+1} (copies (k+1) X) := by
  ext i j
  rw [route, reindex_apply, submatrix_apply, onRight, kroneckerMap_apply, kroneckerMap_apply,
    onRight, kroneckerMap_apply, copies_apply (k+1), Fin.prod_univ_succ]
  rfl

omit [Nonempty B] in
theorem Readout.port_suffix (L : Readout (B × T × A) t Ω) (pre : Earlier T)
    (ht : t ≤ R) (hk : k ≤ t) :
    PortTree (pre.start A) R (fun X => L.prob (normalized X)) (fun _ => t)
      .empty k univ (fun X => onRight PUnit.{u+1} (copies k (normalized X))) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    refine .finish L.effect (fun y _ => L.positive y) L.total (fun _ _ => rfl) ?_
    intro y _ X _
    rw [single_trace]
    rfl
  | of_succ k hk ih =>
    apply stock_one (fun X => copies k (normalized X)) pre (by omega)
    apply PortTree.local_route (Fin.consEquiv (fun _ : Fin (k+1) => B × T × A))
    simpa only [add_register] using ih

omit [Nonempty B] in
theorem Readout.port_block (L : Readout (B × T × A) t Ω) (pre : Earlier T) (ht : t ≤ R) :
    PortTree (pre.start A) R (fun X => L.prob (normalized X)) (fun _ => t)
      .empty 0 univ (fun _ => bell PUnit.{u+1}) := by
  apply PortTree.local_route (Equiv.ofUnique PUnit.{u+1} (Fin 0 → B × T × A))
  have he : (fun _ : Mat (B × T × A) =>
      route (Equiv.prodCongr (Equiv.refl _) (Equiv.ofUnique PUnit.{u+1}
        (Fin 0 → B × T × A))) (bell PUnit.{u+1})) =
      (fun X => onRight PUnit.{u+1} (copies 0 (normalized X))) :=
    funext fun X => empty_register (normalized X)
  rw [he]
  exact L.port_suffix pre ht (Nat.zero_le _)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
