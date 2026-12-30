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

public import Papers.quantum_learning_and_measurement.StopBridgeTwoLower
public import Papers.quantum_learning_and_measurement.StopBridgeCenter
public import Papers.quantum_learning_and_measurement.EchoChannelSimulation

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

/-- `vectorChoi` is given by `Matrix.vecMulVec (fun i => W i.1 i.2) (star (fun i => W i.1 i.2))`.
-/
def vectorChoi (W : Matrix B A ℂ) : Mat (B × A) :=
  Matrix.vecMulVec (fun i => W i.1 i.2) (star (fun i => W i.1 i.2))

/-- `operator` is given by `∑ i, vectorChoi (K i)`. -/
def operator (K : κ → Matrix B A ℂ) := ∑ i, vectorChoi (K i)

/-- `Valid` is given by `∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix B A ℂ), ∑ i, (K i)ᴴ * K i =
1 ∧ operator K = X`. -/
def Valid (X : Mat (B × A)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix B A ℂ),
    ∑ i, (K i)ᴴ * K i = 1 ∧ operator K = X

/-- `split` is given by `Matrix.of fun b a => Y (b,i) a`. -/
def split (Y : Matrix (B × κ) A ℂ) (i : κ) : Matrix B A ℂ :=
  Matrix.of fun b a => Y (b,i) a

/-- `reduced` is given by `operator (split Y)`. -/
def reduced (Y : Matrix (B × κ) A ℂ) : Mat (B × A) := operator (split Y)

/-- `compose` is given by `Q i.2 * K i.1`. -/
def compose (Q : η → Matrix D B ℂ) (K : κ → Matrix B A ℂ) (i : κ × η) := Q i.2 * K i.1

omit [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [DecidableEq κ] in
lemma operator_apply (K : κ → Matrix B A ℂ) (i j : B × A) :
    operator K i j = ∑ t, K t i.1 i.2 * star (K t j.1 j.2) := by
  rw [operator, Matrix.sum_apply]
  rfl

omit [DecidableEq A] [Fintype A] [DecidableEq B] [DecidableEq κ] in
lemma split_gram (Y : Matrix (B × κ) A ℂ) :
    ∑ i, (split Y i)ᴴ * split Y i = Yᴴ * Y :=
  (channelStack_gram (split Y)).symm

omit [Fintype A] [DecidableEq B] [DecidableEq κ] in
theorem reduced_valid {Y : Matrix (B × κ) A ℂ} (hy : Yᴴ * Y = 1) :
    Valid (reduced Y) :=
  ⟨κ,inferInstance,split Y,(split_gram Y).trans hy,rfl⟩

omit [Fintype A] [DecidableEq κ] [DecidableEq η] [DecidableEq D] in
lemma compose_complete {Q : η → Matrix D B ℂ} {K : κ → Matrix B A ℂ}
    (hq : ∑ i, (Q i)ᴴ * Q i = 1) (hk : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (compose Q K i)ᴴ * compose Q K i = 1 := by
  rw [Fintype.sum_prod_type,← hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [compose,Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (Q _)ᴴ]
  rw [← Matrix.mul_sum, ← Matrix.sum_mul, hq, Matrix.one_mul]

omit [DecidableEq κ] [DecidableEq η] [DecidableEq D] [DecidableEq B] [DecidableEq A]
  [Fintype D] in
theorem map_compose (Q : η → Matrix D B ℂ) (K : κ → Matrix B A ℂ) (X : Mat A) :
    channelMap (compose Q K) X = channelMap Q (channelMap K X) := by
  simp only [channelMap,Fintype.sum_prod_type,compose,Matrix.conjTranspose_mul,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq κ] [DecidableEq η] [DecidableEq D] [DecidableEq B] [DecidableEq A]
  [Fintype D] in
theorem amplify_compose (Q : η → Matrix D B ℂ) (K : κ → Matrix B A ℂ) (X : Mat (A × R)) :
    channelAmplify (compose Q K) X = channelAmplify Q (channelAmplify K X) := by
  have h : (fun i => channelTail (r:=R) (compose Q K i)) =
      compose (fun j => channelTail (r:=R) (Q j)) (fun k => channelTail (r:=R) (K k)) := by
    funext i
    simp only [compose,channelTail,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [channelAmplify,h,map_compose]
  rfl

theorem Valid.channel {C : Mat (D × D)} (hc : Valid C) : Channel C := by
  obtain ⟨κ,_,K,hK,rfl⟩ := hc
  refine ⟨Matrix.posSemidef_sum _ (fun i _ => Matrix.posSemidef_vecMulVec_self_star _),?_⟩
  rw [← Matrix.transpose_one,← hK]
  ext i j
  simp only [traceOut,Matrix.transpose_apply,Matrix.of_apply,operator_apply,Matrix.sum_apply,
      Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

theorem valid_iff_channel (C : Mat (D × D)) : Valid C ↔ Channel C := by
  refine ⟨Valid.channel,fun h => ?_⟩
  obtain ⟨K,hk,he⟩ := unitAmp_choi_decomposition h
  exact ⟨_,inferInstance,K,hk,he.symm⟩

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
