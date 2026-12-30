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

public import Papers.quantum_learning_and_measurement.EchoObstructDiamond

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A power of a single channel observable tested on n parallel uses

Use a matrix unit on the selected positions and a fixed basis state
elsewhere.  The output test discards the unused positions by tracing them.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.UnitaryMemory

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

/-- The qubit index pairs on each copy are grouped into two strings. -/
def echoChannelCopies (n : ℕ) (C : Mat (D × D)) : Mat ((Fin n → D) × (Fin n → D)) :=
  Matrix.of fun i j => ∏ b, C (i.1 b,i.2 b) (j.1 b,j.2 b)

omit [DecidableEq D] in
theorem echoTensor_mul (A B : Fin n → Mat D) :
    tensor A * tensor B = tensor (fun b => A b * B b) := by
  ext i j : 1
  simp only [tensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => D)
    (fun b k => A b (i b) k * B b k (j b))).symm

omit [DecidableEq D] in
theorem echoTensor_trace (A : Fin n → Mat D) :
    (tensor A).trace = ∏ b, (A b).trace := by
  simp only [tensor, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => D) (fun b i => A b i i)).symm

omit [Fintype D] in
private lemma echo_tensor_one [Finite D] (n : ℕ) :
    tensor (fun _ : Fin n => (1 : Mat D)) = 1 := by
  let _ := Fintype.ofFinite D
  have h := powers_unitary (E := (1 : Mat D)) (by simp) n
  rw [← copies_adj, copies_multiply, Matrix.conjTranspose_one, Matrix.one_mul] at h
  exact h

theorem echoTensor_contract (K : Fin n → Mat D) (hk : ∀ b, (K b)ᴴ * K b ≤ 1) :
    (tensor K)ᴴ * tensor K ≤ 1 := by
  have he : (tensor K)ᴴ = tensor (fun b => (K b)ᴴ) := by
    ext i j : 1
    simp [tensor]
  rw [he, echoTensor_mul]
  apply sub_nonneg.mp
  have hh := tensor_difference (fun b => (K b)ᴴ * K b) (fun _ => 1)
    (fun b => Matrix.posSemidef_conjTranspose_mul_self _) (fun _ => Matrix.PosSemidef.one)
    (fun b => Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (hk b)))
  rw [echo_tensor_one] at hh
  exact hh.nonneg

theorem echoChannelCopies_channel {C : Mat (D × D)} (hc : Channel C) (n : ℕ) :
    Channel (echoChannelCopies n C) := by
  let pair := fun a : (Fin n → D) × (Fin n → D) => fun b => (a.1 b,a.2 b)
  refine ⟨(copies_psd n hc.1).submatrix pair, ?_⟩
  have he : QuantumLearning.CombFactor.traceOut (echoChannelCopies n C) =
      tensor (fun _ : Fin n => QuantumLearning.CombFactor.traceOut C) := by
    ext i j : 1
    simp only [QuantumLearning.CombFactor.traceOut, echoChannelCopies, tensor, Matrix.of_apply]
    exact (Fintype.prod_sum (κ := fun _ : Fin n => D)
      (fun b k => C (k,i b) (k,j b))).symm
  rw [he, hc.2, echo_tensor_one]

omit [Fintype D] [DecidableEq D] in
theorem echoChannelCopies_slice (C : Mat (D × D)) (p q : Fin n → D) :
    echoSlice (echoChannelCopies n C) p q = tensor (fun b => echoSlice C (p b) (q b)) := rfl

private def echo_string (J : Finset (Fin n)) (b : Fin n) : Fin 2 :=
  if b ∈ J then 1 else 0

private def echo_test (J : Finset (Fin n)) (b : Fin n) : Mat (Fin 2) :=
  if b ∈ J then Matrix.single 1 0 1 else 1

private lemma echo_test_contract (J : Finset (Fin n)) (b : Fin n) :
    (echo_test J b)ᴴ * echo_test J b ≤ 1 := by
  unfold echo_test
  split
  · rw [Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, one_mul]
    have hp : IsStarProjection (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) := by
      constructor
      · exact (Matrix.single_mul_single_same (1 : ℂ) 0 0 0 1).trans (by rw [mul_one])
      · change (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))ᴴ = _
        rw [Matrix.conjTranspose_single, star_one]
    exact sub_nonneg.mp hp.one_sub_nonneg
  simp

private lemma echo_test_trace {C : Mat (Fin 2 × Fin 2)} (hc : Channel C) (J : Finset (Fin n)) :
    (tensor (echo_test J) * echoSlice (echoChannelCopies n C) 0 (echo_string J)).trace =
      C (0,0) (1,1) ^ J.card := by
  rw [echoChannelCopies_slice, echoTensor_mul, echoTensor_trace]
  have ht : (echoSlice C 0 0).trace = 1 := by
    change QuantumLearning.CombFactor.traceOut C 0 0 = 1
    rw [hc.2, Matrix.one_apply_eq]
  calc
    _ = ∏ b, if b ∈ J then C (0,0) (1,1) else 1 := by
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases hb : b ∈ J
      · simp [echo_test, echo_string, hb, Matrix.trace_single_mul, echoSlice]
      simp [echo_test, echo_string, hb, ht]
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem echoPower_diamond {C B : Mat (Fin 2 × Fin 2)}
    (hc : Channel C) (hb : Channel B) {j : ℕ} (hj : j ≤ n) :
    ‖C (0,0) (1,1)^j - B (0,0) (1,1)^j‖/2 ≤
      echoHalfDiamond (echoChannelCopies n C) (echoChannelCopies n B) := by
  obtain ⟨J,_,he⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hj)
  have h := echoHalfDiamond_slice (echoChannelCopies n C) (echoChannelCopies n B)
    0 (echo_string J) (echoTensor_contract _ (echo_test_contract J))
  rwa [echo_test_trace hc, echo_test_trace hb, he] at h

end Phase.UnitaryMemory
end

end Papers.quantum_learning_and_measurement
