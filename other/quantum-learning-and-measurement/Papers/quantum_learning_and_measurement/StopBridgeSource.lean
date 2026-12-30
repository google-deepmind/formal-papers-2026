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

public import Papers.quantum_learning_and_measurement.StopBridgeSimulator

@[expose] public section

namespace Papers.quantum_learning_and_measurement

open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius
open Phase.UnitaryMemory Phase.Certification QuantumLearning.Block.Lower

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}
open Phase.Operations

/-- `source` in the companion construction. -/
def source : Mat (B × Unit) →ₗ[ℂ] Mat B where
  toFun C := C.submatrix (fun i => (i,())) (fun i => (i,()))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `column` is given by `Matrix.of fun i _ => x i`. -/
def column (x : Ket A) : Matrix A Unit ℂ := Matrix.of fun i _ => x i

omit [DecidableEq A] in
lemma column_isometry {x : Ket A} (hx : ‖x‖ = 1) :
    (column x)ᴴ * column x = 1 := by
  ext i j
  simp only [column,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Matrix.one_apply,Subsingleton.elim i j,ite_true]
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm,hx] at h
  simpa [dotProduct] using h

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
lemma column_act (K : Matrix B A ℂ) (x : Ket A) :
    K * column x = column (act K x) := rfl

omit [Fintype B] [DecidableEq B] [DecidableEq κ] in
lemma source_operator (K : κ → Matrix B Unit ℂ) :
    source (operator K) = channelMap K 1 := by
  ext i j
  change operator K (i,()) (j,()) = _
  simp [operator_apply,channelMap,Matrix.sum_apply,Matrix.mul_apply]

omit [DecidableEq B] in
lemma Valid.state {C : Mat (B × Unit)} (hc : Valid C) :
    (source C).PosSemidef ∧ (source C).trace = 1 := by
  obtain ⟨κ,_,K,hK,rfl⟩ := hc
  rw [source_operator,channelMap_trace hK]
  exact ⟨channelMap_positive K Matrix.PosSemidef.one,by simp⟩

omit [Fintype B] [DecidableEq B] [DecidableEq κ] in
lemma source_reduced (x : Ket (B × κ)) :
    source (reduced (column x)) = omitEnv (outerKet x) := by
  ext i j
  change operator (split (column x)) (i,()) (j,()) = _
  rw [operator_apply,omitEnv_apply]
  rfl

lemma omission (X : Mat (B × κ)) :
    channelMap channelOmit X = omitEnv X := by
  ext i j
  simp [channelMap,channelOmit,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply,omitEnv_apply]

omit [DecidableEq B] in
lemma source_circuit (S : Simulator D Unit B) (x : Ket (D × S.R))
    (hp : S.prep = column x) (W : Mat D) :
    source (S.response W) =
      channelMap S.post (outerKet (act (channelTail W) x)) := by
  rw [channelMap_pure]
  ext i j
  change operator (S.branch W) (i,()) (j,()) = _
  rw [operator_apply,Matrix.sum_apply]
  simp only [Simulator.branch,hp,column_act]
  rfl

theorem obstruction_state (hm : 2 ≤ m) (hn : 0 < n) {δ : ℝ} (hd : 0 ≤ δ)
    (S : Simulator Qubit Unit Qubit) :
    ∃ V : Mat Qubit, Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      stateScale m n δ / 38880 ≤
        traceNorm (copies n (source (S.install m 1 V)) -
          copies n (echoPlusOut (echoTwo m V))) / 2 := by
  obtain ⟨V,hv,hb,he⟩ := two_state_lower hm hn hd (source.comp S.transform)
    fun W hw => (S.physical (unitary_channel W hw)).state
  rw [LinearMap.comp_apply,S.linear] at he
  exact ⟨V,hv,hb,he⟩

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
