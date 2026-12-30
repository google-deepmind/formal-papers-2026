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

public import Papers.quantum_learning_and_measurement.StopBridgeInsertions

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

variable {K : Matrix B (Slots m D × A) ℂ} {f : ℂ → Mat D}
  {U Z : Mat D} {t : ℂ}

/-- `successLinear` in the companion construction. -/
def successLinear (C : Matrix B (D × D × A) ℂ) (L : Matrix (D × D × A) A ℂ) :
    Mat D →ₗ[ℂ] Matrix B A ℂ where
  toFun Z := C * channelProbe L Z
  map_add' X Y := by rw [channelProbe,Matrix.add_kronecker,Matrix.add_mul,Matrix.mul_add]; rfl
  map_smul' z X := by rw [channelProbe,Matrix.smul_kronecker,Matrix.smul_mul,
    Matrix.mul_smul]; rfl

omit [DecidableEq B] in
theorem channel_success {C : Matrix B (D × D × A) ℂ} {L : Matrix (D × D × A) A ℂ}
    (he : ChannelEcho K U L C) (hm : 0 < m) (ht : ChannelTest K)
    (hu : Uᴴ * U = 1) (h : f t = U) (hf : HasDerivAt f Z t) :
    let P := (m:ℂ) • (channelMean K U * channelEmbed Z)
    C * channelProbe L (pureGate m U U) = channelOutput K U ∧
    HasDerivAt (fun z => C * channelProbe L (pureGate m U (f z))) P t ∧
    HasDerivAt (fun z => channelOutput K (f z)) P t := by
  refine ⟨by rw [pureGate_nominal hu,he.nominal],?_,?_⟩
  · let H := LinearMap.toContinuousLinearMap (successLinear C L)
    have hh := H.hasFDerivAt.comp_hasDerivAt t (power_derivative hm hu h hf)
    rw [map_smul,show H Z = channelMean K U * channelEmbed Z from he.identity Z] at hh
    exact hh
  · have hh := amplitude_derivative hm ht hf
    rw [h] at hh
    exact hh

/-- `dummy` is given by `M.submatrix id Prod.fst`. -/
def dummy (M : Matrix B (Slots m D) ℂ) : Matrix B (Slots m D × Unit) ℂ :=
  M.submatrix id Prod.fst

omit [DecidableEq D] [Fintype D] [DecidableEq B] [Fintype B] in
lemma dummy_slice (M : Matrix B (Slots m D) ℂ) (x : Ket Unit) :
    channelSlice (dummy M) x = (x ()) • M := by
  ext i s
  simp [dummy,channelSlice,mul_comm]

omit [DecidableEq B] in
theorem dummy_test {M : Matrix B (Slots m D) ℂ} (ht : JointTester (fun _ : Unit => Mᴴ*M)) :
    ChannelTest (dummy M) := by
  intro x hx
  have hn : x () * star (x ()) = 1 := by
    have hh := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) x
    rw [EuclideanSpace.inner_eq_star_dotProduct,hx] at hh
    simpa [dotProduct] using hh
  simp only [dummy_slice,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hn,one_smul]
  exact ht

/-- `evalKet` in the companion construction. -/
def evalKet (x : Ket A) : Matrix B A ℂ →ₗ[ℂ] Ket B where
  toFun V := act V x
  map_add' V W := by simp [act,Matrix.add_mulVec]
  map_smul' z V := act_smul V x z

omit [DecidableEq B] in
theorem state_derivative {M : Matrix B (Slots m D) ℂ} (hm : 0 < m)
    (ht : JointTester (fun _ : Unit => Mᴴ*M)) (hf : HasDerivAt f Z t) :
    HasDerivAt (fun z => echoState M (f z)) ((m:ℂ) • echoInsert M (f t) Z) t := by
  let x : Ket Unit := WithLp.toLp 2 (fun _ => 1)
  let L := LinearMap.toContinuousLinearMap (evalKet (B:=B) x)
  have hh := L.hasFDerivAt.comp_hasDerivAt t (amplitude_derivative hm (dummy_test ht) hf)
  have he : channelSlice (dummy M) x = M := by rw [dummy_slice]; exact one_smul ℂ M
  rw [map_smul] at hh
  have hl (Q : Matrix B Unit ℂ) : L Q = act Q x := rfl
  simp only [Function.comp_def,hl,channelOutput_act,he,channelMean_act] at hh
  exact hh

/-- `successKet` in the companion construction. -/
def successKet (C : Matrix B (D × D) ℂ) (W : Mat D) : Mat D →ₗ[ℂ] Ket B where
  toFun Z := act C (pureKet W Z)
  map_add' X Y := by
    rw [pureKet,Matrix.add_mul]
    ext i
    simp [pureKet,pureVec,act,Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib]
  map_smul' z X := by
    rw [pureKet,Matrix.smul_mul]
    ext i
    simp [pureKet,pureVec,act,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_left_comm]

omit [DecidableEq B] in
theorem state_success {M : Matrix B (Slots m D) ℂ} {W : Mat D} {C : Matrix B (D × D) ℂ}
    (he : Echo M U W C) (hm : 0 < m) (ht : JointTester (fun _ : Unit => Mᴴ*M))
    (hu : Uᴴ * U = 1) (h : f t = U) (hf : HasDerivAt f Z t) :
    let P := (m:ℂ) • echoInsert M U Z
    act C (pureKet W (pureGate m U U)) = echoState M U ∧
    HasDerivAt (fun z => act C (pureKet W (pureGate m U (f z)))) P t ∧
    HasDerivAt (fun z => echoState M (f z)) P t := by
  refine ⟨by rw [pureGate_nominal hu,he.nominal],?_,?_⟩
  · let H := LinearMap.toContinuousLinearMap (successKet C W)
    have hh := H.hasFDerivAt.comp_hasDerivAt t (power_derivative hm hu h hf)
    rw [map_smul,show H Z = echoInsert M U Z from he.identity Z] at hh
    exact hh
  · have hh := state_derivative hm ht hf
    rw [h] at hh
    exact hh

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
