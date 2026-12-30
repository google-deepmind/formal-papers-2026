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

public import Papers.quantum_learning_and_measurement.GateTetraPadding

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Inserting independent channels in the order chosen by the laboratory
-/

noncomputable section
namespace QuantumLearning.GateTetra

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open QuantumLearning.Reset.Ports

variable {n : ℕ}

variable {L M : Type} [Fintype L] [Fintype M]

/-- Abbreviation for `Fin m → Bool → Mat Port`. -/
abbrev Slots (m : ℕ) := Fin m → Bool → Mat Port
/-- `productCalls` is given by `b i false ⊗ₖ b i true`. -/
def productCalls (b : Slots n) (i : Fin n) : Mat Space := b i false ⊗ₖ b i true
/-- `slotLog` is given by `logbook (productCalls b) (fun i => b i false) s`. -/
def slotLog (b : Slots n) (s : Stage (n := n)) := logbook (productCalls b) (fun i => b i false) s

/-- `onRegister` is given by `Matrix.of fun x y => ∑ a, ∑ b, C (x.1,a) (y.1,b) * ρ (a,x.2)
(b,y.2)`. -/
def onRegister (C : Mat Port) (ρ : Mat (D × L)) : Mat (D × L) :=
  Matrix.of fun x y => ∑ a, ∑ b, C (x.1,a) (y.1,b) * ρ (a,x.2) (b,y.2)

lemma entry_step (C F : Mat Port) (k : Bool) (u v : Space) (a b : Port) :
    historyEntry (C ⊗ₖ F) C (afterCall k) (takePort k a u) (takePort k b v) =
      (if k then F else C) a b * historyEntry (C ⊗ₖ F) C (beforeCall k) u v := by
  cases k
  · exact (mul_one _).symm
  · exact mul_comm _ _

lemma place_slot (b : Slots n) {s : Stage (n := n)} {i : Fin n} {k : Bool}
    (hi : s i = beforeCall k) (r t a c : D) :
    pull (attach i k r a) * slotLog b (Function.update s i (afterCall k)) *
      (pull (attach i k t c))ᴴ = b i k (r,a) (t,c) • slotLog b s := by
  rw [pull_both]
  ext u v
  simp only [Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,slotLog,logbook,
    Matrix.of_apply,productCalls]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [attach,Function.update_self,hi,entry_step]
  rw [mul_assoc]
  have hk : (if k then b i true else b i false) = b i k := by cases k <;> rfl
  rw [hk]
  congr 1
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]

end QuantumLearning.GateTetra


end

end Papers.quantum_learning_and_measurement
