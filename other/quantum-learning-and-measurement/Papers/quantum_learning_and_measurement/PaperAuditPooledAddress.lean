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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledTable

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# One query may act on a device entangled with the entire register
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} (K : Fin n → ℕ) (i : Fin n)

/-- Abbreviation for `x i`. -/
abbrev address (i : Fin n) (x : Answers n) : Label := x i

/-- `routing` is given by `(x.1,(x.1 i,x.2))`. -/
def routing (i : Fin n) (x : Answers n × D) := (x.1,(x.1 i,x.2))

/-- `expand` is given by `(rest K i ⊗ₖ M).submatrix (routing i) (routing i)`. -/
def expand (M : Mat (Label × D)) : Mat (Answers n × D) :=
  (rest K i ⊗ₖ M).submatrix (routing i) (routing i)

lemma expand_pos {M : Mat (Label × D)} (h : M.PosSemidef) :
    (expand K i M).PosSemidef :=
  ((rest_psd K i).kronecker h).submatrix _

lemma expand_linear (X Y : Mat (Label × D)) :
    expand K i (X-clean • Y) = expand K i X - clean • expand K i Y := by
  ext
  simp only [expand,submatrix_apply,kroneckerMap_apply,Matrix.sub_apply,Matrix.smul_apply,
    Complex.real_smul]
  ring

lemma expand_wire (T : Mat Label) :
    expand K i (carryWire T) = carryWire (insert K i T) := by
  ext ⟨x,m⟩ ⟨y,q⟩
  simp only [expand,submatrix_apply,kroneckerMap_apply,carryWire,routing,insert_apply,mul_assoc]

lemma expand_pull (T : Mat Label) :
    expand K i (oracleᴴ * carryWire T * oracle) =
      (select (address i))ᴴ * carryWire (insert K i T) * select (address i) := by
  ext ⟨x,m⟩ ⟨y,q⟩
  simp only [expand,submatrix_apply,kroneckerMap_apply,routing,oracle,
    pull_entry,id_eq,insert_apply,address]
  rw [mul_assoc]

theorem at_address :
    clean • ((select (address i))ᴴ * carryWire (ledger (bump K i)) * select (address i)) ≤
      carryWire (ledger K) := by
  have h := expand_pos K i (Matrix.le_iff.mp (one_call (K i)))
  rwa [expand_linear,expand_wire,expand_pull,now,later,← Matrix.le_iff] at h

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
