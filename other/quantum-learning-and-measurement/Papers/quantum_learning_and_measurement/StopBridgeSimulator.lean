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

public import Papers.quantum_learning_and_measurement.StopBridgeAmplified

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

/-- Fields of `Simulator` for the companion construction: `R`, `κ`, `prep`, `post`, `isometry`,
`complete`. -/
structure Simulator (D A B : Type) [Fintype D] [DecidableEq D] [DecidableEq A] [Fintype B] where
  /-- `Simulator.R` has type `Type`. -/
  R : Type
  [reg : Fintype R]
  [eqReg : DecidableEq R]
  /-- `Simulator.κ` has type `Type`. -/
  κ : Type
  [branches : Fintype κ]
  /-- `Simulator.prep` has type `Matrix (D × R) A ℂ`. -/
  prep : Matrix (D × R) A ℂ
  /-- `Simulator.post` has type `κ → Matrix B (D × R) ℂ`. -/
  post : κ → Matrix B (D × R) ℂ
  /-- `Simulator.isometry` has type `prepᴴ * prep = 1`. -/
  isometry : prepᴴ * prep = 1
  /-- `Simulator.complete` has type `∑ i, (post i)ᴴ * post i = 1`. -/
  complete : ∑ i, (post i)ᴴ * post i = 1

attribute [instance] Simulator.reg Simulator.eqReg Simulator.branches

namespace Simulator

variable (S : Simulator D A B)

/-- `wire` is given by `Matrix.of fun u v => ∑ r, S.post i u.1 (v.1,r) * S.prep (v.2,r) u.2`. -/
def wire (i : S.κ) : Matrix (B × A) (D × D) ℂ :=
  Matrix.of fun u v => ∑ r, S.post i u.1 (v.1,r) * S.prep (v.2,r) u.2

/-- `branch` is given by `S.post i * (channelTail W * S.prep)`. -/
def branch (W : Mat D) (i : S.κ) := S.post i * (channelTail W * S.prep)

/-- `response` is given by `operator (S.branch W)`. -/
def response (W : Mat D) := operator (S.branch W)

/-- `transform` in the companion construction. -/
def transform : Mat (D × D) →ₗ[ℂ] Mat (B × A) where
  toFun := channelMap S.wire
  map_add' X Y := by simp [channelMap,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' z X := by simp [channelMap,Finset.smul_sum]

omit [Fintype A] [DecidableEq B] in
lemma wire_apply (i : S.κ) (W : Mat D) :
    S.wire i *ᵥ choiKet W = fun u => S.branch W i u.1 u.2 := by
  ext u
  simp only [Matrix.mulVec,dotProduct,wire,Matrix.of_apply,choiKet,branch,
    Matrix.mul_apply,channelTail,Matrix.kroneckerMap_apply,Fintype.sum_prod_type,
    Matrix.one_apply,Finset.sum_mul]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [Fintype A] [DecidableEq B] in
theorem linear (W : Mat D) : S.transform (choiOp W) = S.response W := by
  change channelMap S.wire (choiOp W) = operator (S.branch W)
  unfold channelMap operator
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [choiOp,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,wire_apply]
  rfl

omit [Fintype A] [DecidableEq B] in
theorem physical {C : Mat (D × D)} (hc : Channel C) : Valid (S.transform C) := by
  obtain ⟨K,hk,rfl⟩ := unitAmp_choi_decomposition hc
  let P := fun i => channelTail (r:=S.R) (K i) * S.prep
  have hp : ∑ i, (P i)ᴴ * P i = 1 :=
    channel_compose_complete (channelTail_complete hk) S.isometry
  refine ⟨_,inferInstance,compose S.post P,compose_complete S.complete hp,?_⟩
  rw [map_sum,operator,Fintype.sum_prod_type]
  simp_rw [linear]
  rfl

omit [Fintype A] [DecidableEq B] in
theorem valid {W : Mat D} (hw : Wᴴ * W = 1) : Valid (S.response W) := by
  rw [← linear]
  exact S.physical (unitary_channel W hw)

/-- `install` is given by `S.response (pureGate m U V)`. -/
def install (m : ℕ) (U V : Mat D) := S.response (pureGate m U V)

omit [Fintype A] [DecidableEq B] in
theorem install_valid (m : ℕ) {U V : Mat D} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    Valid (S.install m U V) := S.valid (pureGate_unitary hu hv)

end Simulator

theorem obstruction_channel (hm : 2 ≤ m) (hn : 0 < n) {δ : ℝ} (hd : 0 ≤ δ)
    (S : Simulator Qubit Qubit Qubit) :
    ∃ V : Mat Qubit, Vᴴ * V = 1 ∧ ‖V - 1‖ ≤ δ ∧
      channelScale m n δ / 38880 ≤
        echoHalfDiamond (echoChannelCopies n (S.install m 1 V))
          (echoChannelCopies n (choiOp (echoTwo m V))) := by
  obtain ⟨V,hv,hb,he⟩ :=
    two_channel_lower hm hn hd S.transform fun _ hc => (S.physical hc).channel
  rw [S.linear] at he
  exact ⟨V,hv,hb,he⟩

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
