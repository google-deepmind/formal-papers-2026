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

public import Papers.quantum_learning_and_measurement.StopBridgeCapacityWitness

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
variable {m : ℕ} {f : Θ → Mat D} {X : Θ → Mat A} {P : Ω → Θ → ℝ}
  {C : ι → Operation (Entry D A) B}
omit [DecidableEq A] [Fintype A] in
theorem preparation [Finite A] {ρ : Mat A} (hρ : ρ.PosSemidef) :
    ∃ T : Operation Unit A, T.push 1 = ρ := by
  classical
  let _ := Fintype.ofFinite A
  obtain ⟨F,hf⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hf
  let K (a : A) : Matrix A Unit ℂ := Matrix.of fun i _ => Fᴴ i a
  refine ⟨⟨A,inferInstance,K⟩,?_⟩
  change ∑ a, K a * 1 * (K a)ᴴ = ρ
  rw [hf]
  ext i j
  simp [Matrix.sum_apply,Matrix.mul_apply,K]

omit [Fintype Ω] in
omit [DecidableEq A] [DecidableEq R] in
theorem specialize {ρ : Mat A} (hρ : ρ.PosSemidef)
    (H : Ω → Mat (R × A)) (hh : ∀ y, (H y).PosSemidef) :
    ∃ J : Ω → Mat R, (∀ y, (J y).PosSemidef) ∧
      ∀ y (Z : Mat R), (J y * Z).trace = (H y * (Z ⊗ₖ ρ)).trace := by
  classical
  obtain ⟨T,ht⟩ := preparation hρ
  let a : R × Unit ≃ R := ⟨Prod.fst,fun i => (i,()),fun _ => rfl,fun _ => rfl⟩
  let U := accompany R T
  refine ⟨fun y => (U.pull (H y)).submatrix a.symm a.symm,
    fun y => (U.pull_psd (hh y)).submatrix _,?_⟩
  intro y Z
  have he : Z.submatrix a a = Z ⊗ₖ (1 : Mat Unit) := by
    ext i j
    simp [Matrix.kroneckerMap_apply,a]
  rw [submatrix_pair,he,Operation.pairing]
  unfold U
  rw [accompany_apply,ht]

end Phase.MemorySchedule.Capacity
end

end Papers.quantum_learning_and_measurement
