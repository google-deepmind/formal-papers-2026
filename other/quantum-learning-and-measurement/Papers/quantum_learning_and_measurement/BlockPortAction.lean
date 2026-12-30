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

public import Papers.quantum_learning_and_measurement.BlockPorts

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Actual input and output routing

A is the incoming system chosen by the tester and R its remaining storage.
T is the open private register of the selected specimen. M comprises all
other private registers. The map acts on T and A and preserves every
reference, including M.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

universe u v

namespace Last

variable {B P M N A T C R : Type u}
  [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P]
  [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
  [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  [Fintype C] [DecidableEq C] [Nonempty C] [Fintype R] [DecidableEq R]
  {Ω : Type v} {p : Mat (B × P) → Ω → ℝ} {c : Ω → ℕ} {E : Finset Ω} {r k : ℕ}

/-- Move the newly delivered C to the front of the tester's register. -/
def returnPair (T C M R : Type u) :
    (T × (M × R) × C) ≃ ((T × M) × C × R) where
  toFun z := ((z.1, z.2.1.1), z.2.2, z.2.1.2)
  invFun z := (z.1.1, (z.1.2, z.2.2), z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `earlierAction` is given by `route (returnPair _ C M R) (paired C (route
(Equiv.prodProdProdComm T M A R) ρ))`. -/
def earlierAction (C : Type u) [Fintype C] [DecidableEq C]
    (ρ : Mat ((T × M) × A × R)) : Mat ((((T × A) × C) × M) × C × R) :=
  route (returnPair _ C M R) (paired C (route (Equiv.prodProdProdComm T M A R) ρ))

/-- `finalAction` is given by `route (swapHead B M R) (channel X (route ((Equiv.prodProdProdComm T
M A R).trans (Equiv.prodCongr pack (Equiv.refl (M × R)))) ρ))`. -/
def finalAction (pack : T × A ≃ P) (X : Mat (B × P))
    (ρ : Mat ((T × M) × A × R)) : Mat (M × B × R) :=
  route (swapHead B M R) (channel X
    (route ((Equiv.prodProdProdComm T M A R).trans
      (Equiv.prodCongr pack (Equiv.refl (M × R)))) ρ))

/-- `startRegister` is given by `Equiv.prodCongr (Equiv.punitProd M).symm (Equiv.refl R)`. -/
def startRegister (M R : Type u) : (M × R) ≃ ((PUnit.{u+1} × M) × R) :=
  Equiv.prodCongr (Equiv.punitProd M).symm (Equiv.refl R)

omit [Nonempty C] in
/-- Matrix-entry identity showing that the action on all other private
memories and the tester's remaining workspace is the identity. -/
theorem earlier_entry (ρ : Mat ((T × M) × A × R)) (i j : (((T × A) × C) × M) × C × R) :
    earlierAction C ρ i j =
      ρ ((i.1.1.1.1, i.1.2), i.1.1.1.2, i.2.2)
        ((j.1.1.1.1, j.1.2), j.1.1.1.2, j.2.2) *
        bell C (i.1.1.2, i.2.1) (j.1.1.2, j.2.1) := by
  rw [earlierAction, route, reindex_apply, submatrix_apply, paired_entry]
  rfl

omit [DecidableEq B] [Fintype T] [Fintype M] [Fintype R] [Fintype A] [DecidableEq P]
    [DecidableEq T] [DecidableEq M] [DecidableEq R] [DecidableEq A] in
theorem final_entry (pack : T × A ≃ P) (X : Mat (B × P))
    (ρ : Mat ((T × M) × A × R)) (i j : M × B × R) :
    finalAction pack X ρ i j =
      invCard B * ∑ a, ∑ b, X (i.2.1, a) (j.2.1, b) *
        ρ (((pack.symm a).1, i.1), (pack.symm a).2, i.2.2)
          (((pack.symm b).1, j.1), (pack.symm b).2, j.2.2) := rfl

namespace Laboratory

variable {ρ : Mat (B × P) → Mat ((T × M) × A × R)}

theorem port (next : Laboratory r p c k E (fun X => earlierAction C (ρ X))) :
    Laboratory r p c k E ρ := by
  apply routing (Equiv.prodProdProdComm T M A R)
  apply isometry (addPair (T × A) (M × R) C) (addPair_iso _ _ _)
  exact routing (returnPair _ _ _ _) next

theorem last_port (pack : T × A ≃ P) (room : k < r)
    (next : Laboratory r p c (k + 1) E (fun X => finalAction pack X (ρ X))) :
    Laboratory r p c k E ρ := by
  apply routing ((Equiv.prodProdProdComm T M A R).trans
      (Equiv.prodCongr pack (Equiv.refl (M × R))))
  apply final room
  exact routing (swapHead B M R) next

end Laboratory
end Last


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
