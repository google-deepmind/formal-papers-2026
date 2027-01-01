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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityArchive

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open QuantumLearning.StopBridge
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace Phase.MemorySchedule.Capacity
open Phase.VectorMemory Phase.UnitaryMemory
open Phase.Radius

variable {A B D R ι Ω Θ : Type} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype Ω] {p k : ℕ} {ks : List ℕ}
variable {f : Θ → Mat D} {X : Θ → Mat A} {Y : Θ → Mat B}
  {P : Ω → Θ → ℝ} {C : ι → Operation (Entry D A) B}
variable {F : ι → Type} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  {N : ∀ i, Operation A (F i)} {J : ι → Type} [∀ i, Fintype (J i)]
/-- `one` is given by `⟨Unit,inferInstance,fun _ => T⟩`. -/
def one (T : Matrix B A ℂ) : Operation A B :=
  ⟨Unit,inferInstance,fun _ => T⟩

/-- `unpad` is given by `⟨Option B,inferInstance,channelDecoder a Jᴴ (1-J*Jᴴ)⟩`. -/
def unpad (a : A) (J : Matrix B A ℂ) : Operation B A :=
  ⟨Option B,inferInstance,channelDecoder a Jᴴ (1-J*Jᴴ)⟩

variable {L : Matrix B A ℂ}

omit [DecidableEq B] in
theorem emb_exists (h : Fintype.card A ≤ Fintype.card B) :
    ∃ L : Matrix B A ℂ, Lᴴ * L = 1 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨Matrix.of fun i j => if i = e j then 1 else 0,?_⟩
  ext i j
  simp [Matrix.mul_apply,eq_comm,Matrix.one_apply]

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem direct (T : Matrix B A ℂ) (X : Mat A) :
    (one T).push X = T * X * Tᴴ := by
  change ∑ _ : Unit, T * X * Tᴴ = _
  rw [Fintype.sum_unique]

theorem unpad_complete (a : A) (h : Lᴴ * L = 1) :
    (unpad a L).pull 1 = 1 := by
  change ∑ i, (channelDecoder a Lᴴ (1-L*Lᴴ) i)ᴴ * 1 * channelDecoder a Lᴴ (1-L*Lᴴ) i = _
  simp only [Matrix.mul_one]
  apply channelDecoder_complete
  have hz : (1 - L * Lᴴ) * L = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one,sub_self]
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
    hz,Matrix.zero_mul,sub_zero,add_sub_cancel]

theorem unpad_exact (a : A) (h : Lᴴ * L = 1) (X : Mat A) :
    (unpad a L).push ((one L).push X) = X := by
  have hz : (1 - L * Lᴴ) * L = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one,sub_self]
  have hr (b : B) : channelResetRow a (1-L*Lᴴ) b * L = 0 := by
    ext i j
    by_cases hi : i = a
    · simpa only [Matrix.mul_apply,channelResetRow,Matrix.of_apply,ite_eq_left hi,
        Matrix.zero_apply] using Matrix.ext_iff.mpr hz b j
    simp [channelResetRow,Matrix.mul_apply,hi]
  rw [direct]
  let T := channelDecoder a Lᴴ (1-L*Lᴴ)
  change ∑ i, T i * (L * X * Lᴴ) * (T i)ᴴ = _
  rw [Fintype.sum_option]
  simp only [T,channelDecoder,← Matrix.mul_assoc,hr,h,Matrix.zero_mul,Matrix.one_mul,
    sum_const_zero,add_zero,Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc,h,Matrix.mul_one]

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
