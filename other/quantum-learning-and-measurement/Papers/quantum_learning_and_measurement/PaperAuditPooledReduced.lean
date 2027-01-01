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

public import Papers.quantum_learning_and_measurement.PaperAuditPooledFault

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Tracing out the query wire leaves the Gram matrix on hidden lists
-/

noncomputable section
namespace QuantumLearning.GateTetra.Pooled

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker

open _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
variable {G : Type} [Fintype G] [DecidableEq G]

lemma rp_order {Y : Type} [Fintype Y] {A X Z : Mat Y}
    (ha : A.PosSemidef) (h : X ≤ Z) : rp A X ≤ rp A Z := by
  have he := rp_nonneg ha (Matrix.le_iff.mp h)
  rwa [rp_sub,sub_nonneg] at he

/-- `reduce` is given by `Matrix.of fun x y => ∑ i : D, B (x,i) (y,i)`. -/
def reduce (B : Mat (G × D)) : Mat G := Matrix.of fun x y =>
  ∑ i : D, B (x,i) (y,i)

omit [DecidableEq G] [Fintype G] in
lemma reduction {B : Mat (G × D)} (hb : B.PosSemidef) : (reduce B).PosSemidef := by
  have h (j : D) := hb.submatrix (fun x : G => (x,j))
  have he : reduce B = ∑ i : D, B.submatrix (fun x : G => (x,i)) (fun x : G => (x,i)) := by
    ext x y
    simp [reduce,Matrix.sum_apply]
  rw [he,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

omit [DecidableEq G] in
lemma pairing (B : Mat (G × D)) (M : Mat G) :
    rp (reduce B) M = rp B (carryWire M) := by
  apply congrArg Complex.re
  rw [Matrix.trace,Matrix.trace,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  simp only [reduce,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [carryWire]
  intro k _ hk
  simp [carryWire,hk]

/-- `delivered` is given by `reduce (select g * B * (select g)ᴴ)`. -/
def delivered (g : G → Label) (B : Mat (G × D)) :=
  reduce (select g * B * (select g)ᴴ)

lemma unchanged (g : G → Label) (B : Mat (G × D)) (M : Mat G) :
    rp (delivered g B) M = rp B ((select g)ᴴ * carryWire M * select g) := by
  rw [delivered,pairing,rp,rp,Matrix.mul_assoc (select g * B),Matrix.trace_mul_comm (select g * B),
    ← Matrix.mul_assoc,Matrix.trace_mul_comm _ B]

end QuantumLearning.GateTetra.Pooled
end

end Papers.quantum_learning_and_measurement
