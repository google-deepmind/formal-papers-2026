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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledCall

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A product weight on all hidden assignments, with a separate count at each address
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {n : ℕ} (K : Fin n → ℕ) (i : Fin n)

/-- `bump` is given by `Function.update K i (K i + 1)`. -/
def bump := Function.update K i (K i + 1)
/-- `ledger` is given by `Stream.tensor (n:=fun _ => Label) fun i => value (K i)`. -/
def ledger : Mat (Answers n) := Stream.tensor (n:=fun _ => Label) fun i => value (K i)
/-- `insert` is given by `Stream.slot (n:=fun _ => Label) (fun j => value (K j)) i X`. -/
def insert (X : Mat Label) : Mat (Answers n) :=
  Stream.slot (n:=fun _ => Label) (fun j => value (K j)) i X
/-- `rest` is given by `insert K i (vecMulVec (fun _ => (1 : ℂ)) (star (fun _ => 1)))`. -/
def rest := insert K i (vecMulVec (fun _ => (1 : ℂ)) (star (fun _ => 1)))
/-- `idle` is given by `insert K i 1`. -/
def idle := insert K i 1
/-- `tally` is given by `Stream.tensor (n:=fun _ => Label) (fun i => terminal (g i))`. -/
def tally (g : Answers n) := Stream.tensor (n:=fun _ => Label) (fun i => terminal (g i))

lemma value_psd (k : ℕ) : (value k).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp ((read_psd 0).nonneg.trans (read 0 k))

lemma ledger_psd : (ledger K).PosSemidef :=
  Stream.tensor_psd fun _ => value_psd _

lemma tally_le (g : Answers n) : tally g ≤ ledger K :=
  WordFamily.tensor_mono (fun _ => read_psd _) (fun _ => read _ _)

lemma rest_psd : (rest K i).PosSemidef := by
  unfold rest insert Stream.slot
  apply Stream.tensor_psd
  intro j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    exact posSemidef_vecMulVec_self_star _
  rw [Function.update_of_ne h]
  exact value_psd _

lemma insert_apply (X : Mat Label) (x y : Answers n) :
    insert K i X x y = rest K i x y * X (x i) (y i) := by
  simp only [rest,insert,Stream.slot_apply,vecMulVec_apply,
    Pi.star_apply,star_one,mul_one,one_mul]
  rw [mul_comm]

lemma now : insert K i (value (K i)) = ledger K := by
  rw [insert,Stream.slot,ledger]
  congr 1
  ext j
  by_cases h : j = i
  · subst j; rw [Function.update_self]
  rw [Function.update_of_ne h]

lemma later : insert K i (value (K i+1)) = ledger (bump K i) := by
  rw [insert,Stream.slot,ledger,bump]
  congr 1
  funext j
  by_cases h : j = i
  · subst j; rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne h,Function.update_of_ne h]

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
