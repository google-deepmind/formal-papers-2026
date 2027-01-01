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

public import Papers.quantum_learning_and_measurement.StopBridgeGramLift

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

/-- `balanced` is given by `((Real.sqrt m : ℂ))⁻¹`. -/
def balanced (m : ℕ) : ℂ := ((Real.sqrt m : ℂ))⁻¹

lemma balanced_sq (m : ℕ) : star (balanced m) * balanced m = (m:ℂ)⁻¹ := by
  rw [balanced,star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,← sq,
    ← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

/-- `superpose` is given by `balanced m • channelStack P`. -/
def superpose (P : Fin m → Matrix B A ℂ) := balanced m • channelStack P

/-- `label` is given by `superpose (fun _ : Fin m => (1:Mat B))`. -/
def label (B : Type) [DecidableEq B] (m : ℕ) := superpose (fun _ : Fin m => (1:Mat B))

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
lemma superpose_gram (P : Fin m → Matrix B A ℂ) :
    (superpose P)ᴴ * superpose P = matrixMean (fun i => (P i)ᴴ * P i) := by
  rw [superpose,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    balanced_sq,channelStack_gram]
  rfl

lemma label_isometry (hm : 0 < m) : (label B m)ᴴ * label B m = 1 := by
  rw [label,superpose_gram]
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,matrixMean_const hm]

omit [Fintype A] [DecidableEq A] in
lemma average_projection (P : Fin m → Matrix B A ℂ) :
    (label B m)ᴴ * superpose P = matrixMean P := by
  rw [label,superpose,superpose,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,balanced_sq]
  congr 1
  ext i j
  simp [channelStack,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,Matrix.sum_apply]

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [DecidableEq D] in
lemma superpose_mul (P : Fin m → Matrix B D ℂ) (Q : Matrix D A ℂ) :
    superpose P * Q = superpose (fun i => P i * Q) := by
  rw [superpose,Matrix.smul_mul]
  rfl

omit [DecidableEq A] [Fintype A] in
lemma label_mul (P : Matrix B A ℂ) (m : ℕ) :
    label B m * P = superpose (fun _ : Fin m => P) := by
  rw [label,superpose_mul]
  simp only [Matrix.one_mul]

omit [DecidableEq B] [Fintype R] in
lemma compress_isometries {L : Matrix B A ℂ} {J : Matrix B R ℂ}
    (hl : Lᴴ * L = 1) (hj : Jᴴ * J = 1) :
    (1 - (Lᴴ * J)ᴴ * (Lᴴ * J)).PosSemidef := by
  classical
  have hp : IsStarProjection (L * Lᴴ) := by
    constructor
    · change L * Lᴴ * (L * Lᴴ) = L * Lᴴ
      rw [Matrix.mul_assoc,← Matrix.mul_assoc Lᴴ,hl,Matrix.one_mul]
    · change (L * Lᴴ)ᴴ = L * Lᴴ
      simp
  have hh := (Matrix.nonneg_iff_posSemidef.mp hp.one_sub_nonneg).conjTranspose_mul_mul_same J
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hj,Matrix.mul_assoc] at hh
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simpa only [Matrix.mul_assoc] using hh

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
