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

public import Papers.quantum_learning_and_measurement.StopBridgeSend

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
variable {J K : Mat (D × D)} {ρ σ : Mat (D × E)}

omit [DecidableEq D] in
theorem kraus_psd (hj : J.PosSemidef) : ∃ V : D × D → Mat D, ∑ i, choiOp (V i) = J := by
  classical
  obtain ⟨A,rfl⟩ := constant_square hj
  refine ⟨fun i => Matrix.of fun j k => A (j,k) i,?_⟩
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp [Matrix.sum_apply,Matrix.mul_apply,choiOp,choiKet,vecMulVec_apply]

omit [DecidableEq D] in
omit [DecidableEq E] [Fintype E] in
theorem send_psd [Finite E] (hj : J.PosSemidef) (hp : ρ.PosSemidef) : (send J ρ).PosSemidef := by
  classical
  let _ := Fintype.ofFinite E
  obtain ⟨V,rfl⟩ := kraus_psd hj
  rw [send_sum]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  rw [send_choi]
  exact hp.mul_mul_conjTranspose_same _

omit [DecidableEq D] in
omit [DecidableEq E] [Fintype E] in
theorem send_le [Finite E] (hj : J ≤ K) (hp : ρ.PosSemidef) : send J ρ ≤ send K ρ := by
  classical
  let _ := Fintype.ofFinite E
  rw [Matrix.le_iff,← send_sub]
  exact send_psd (Matrix.le_iff.mp hj) hp

omit [DecidableEq D] in
omit [DecidableEq E] [Fintype E] in
theorem send_mono [Finite E] (hj : J.PosSemidef) (hp : ρ ≤ σ) : send J ρ ≤ send J σ := by
  classical
  let _ := Fintype.ofFinite E
  rw [Matrix.le_iff,← send_difference]
  exact send_psd hj (Matrix.le_iff.mp hp)

/-- `push` is given by `A * ρ * Aᴴ`. -/
def push (A : Matrix C B ℂ) (ρ : Mat B) := A * ρ * Aᴴ

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem push_psd (A : Matrix C B ℂ) {P : Mat B} (hp : P.PosSemidef) :
    (push A P).PosSemidef := hp.mul_mul_conjTranspose_same _

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem push_mono (A : Matrix C B ℂ) {P Q : Mat B} (h : P ≤ Q) :
    push A P ≤ push A Q := by
  rw [Matrix.le_iff,push,push,← Matrix.sub_mul,← Matrix.mul_sub]
  exact push_psd A (Matrix.le_iff.mp h)

omit [DecidableEq B] [DecidableEq C] [Fintype C] in
theorem push_pure (A : Matrix C B ℂ) (a : Col B) :
    push A (project a) = project (A*a) := by
  rw [push,project,project,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq C] in
theorem push_trace {A : Matrix C B ℂ} (ha : Aᴴ * A = 1) (P : Mat B) :
    (push A P).trace = P.trace := by
  rw [push,trace_mul_comm,← Matrix.mul_assoc,ha,Matrix.one_mul]

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
