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

public import Papers.quantum_learning_and_measurement.StopBridgeCoherentMean
public import Papers.quantum_learning_and_measurement.StopBridgeReusable

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset Module
open QuantumLearning.CombFactor hiding traceNorm
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker
noncomputable section
namespace Phase.Radius.Slot
open Phase.UnitaryMemory Phase.Operations

variable {D A B R κ η ω ι : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ω] [DecidableEq ω] [Fintype ι] [DecidableEq ι]
  {m n j : ℕ}

/-- `applyK` in the companion construction. -/
def applyK (P : ι → Matrix B A ℂ) : Operation A B where
  toFun := channelMap P
  map_add' X Y := by simp [channelMap,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' z X := by simp [channelMap,Finset.smul_sum]

/-- `amplitudeMatrix` is given by `Matrix.of fun z i => P i z.2 z.1`. -/
def amplitudeMatrix (P : ι → Matrix B A ℂ) : Matrix (A × B) ι ℂ :=
  Matrix.of fun z i => P i z.2 z.1

omit [DecidableEq ι] [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem applyK_eval (P : ι → Matrix B A ℂ) (X : Mat A) :
    applyK P X = ∑ i, P i * X * (P i)ᴴ := rfl

omit [DecidableEq ι] [DecidableEq B] [Fintype B] in
theorem applyK_choi (P : ι → Matrix B A ℂ) :
    choi (applyK P) = amplitudeMatrix P * (amplitudeMatrix P)ᴴ := by
  ext i j
  simp [choi,applyK_eval,Matrix.sum_apply,amplitudeMatrix,Matrix.mul_apply,Matrix.single_apply,
    ite_and]

omit [DecidableEq ι] [DecidableEq B] [Fintype B] in
theorem applyK_positive (P : ι → Matrix B A ℂ) :
    (choi (applyK P)).PosSemidef := by
  rw [applyK_choi]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq B] in
theorem kraus {F : Operation A B} (h : (choi F).PosSemidef) :
    ∃ P : A × B → Matrix B A ℂ, F = applyK P := by
  classical
  obtain ⟨M,hM⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h.nonneg
  rw [Matrix.star_eq_conjTranspose] at hM
  let P := fun i : A × B => Matrix.of fun b a => M (a,b) i
  refine ⟨P,choi_injective ?_⟩
  rw [applyK_choi,hM]
  rfl

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
