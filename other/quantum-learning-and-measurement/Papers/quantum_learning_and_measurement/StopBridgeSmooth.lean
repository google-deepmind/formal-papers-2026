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

public import Papers.quantum_learning_and_measurement.StopBridgeFirstOrder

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

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
omit [Fintype A] in
theorem smooth_linear [Finite A] (L : Mat A →ₗ[ℂ] Mat B) :
    Differentiable ℝ (fun X => L X) := by
  let _ := Fintype.ofFinite A
  exact ((LinearMap.toContinuousLinearMap L).restrictScalars ℝ).differentiable

theorem smooth_power (m : ℕ) (U : Mat D) :
    Differentiable ℝ (pureGate m U) := by
  intro V
  have h : DifferentiableAt ℝ (fun X : Mat D => X) V := differentiableAt_id
  exact ((h.mul_const Uᴴ).fun_pow (m-1)).mul h

omit [DecidableEq D] [Fintype D] in
theorem smooth_choi [Finite D] : Differentiable ℝ (choiOp (n:=D)) := by
  classical
  let _ := Fintype.ofFinite D
  let L : Mat D →ₗ[ℂ] Mat (D × D) :=
    { toFun := channelTail
      map_add' := fun X Y => Matrix.add_kronecker X Y _
      map_smul' := fun z X => Matrix.smul_kronecker z X _ }
  have he : choiOp (n:=D) = fun W => L W * choiOp 1 * star (L W) := by
    funext W
    exact (apply_bell (vectorChoi W)).symm.trans (apply_vector _ _)
  rw [he]
  intro W
  exact ((smooth_linear L W).mul_const _).mul (smooth_linear L W).star

omit [Fintype A] [DecidableEq B] in
theorem Simulator.smooth (S : Simulator D A B) (m : ℕ) (U : Mat D) :
    Differentiable ℝ (S.install m U) := by
  have h : S.install m U = S.transform ∘ choiOp ∘ pureGate m U := by
    funext V
    exact (S.linear _).symm
  rw [h]
  exact (smooth_linear _).comp (smooth_choi.comp (smooth_power m U))

omit [DecidableEq B] in
theorem Simulator.smooth_state (S : Simulator D Unit B) (m : ℕ) (U : Mat D) :
    Differentiable ℝ (source ∘ S.install m U) :=
  (smooth_linear source).comp (S.smooth _ _)

theorem Approximates.matches {S : Simulator D A B} {U : Mat D} {T : Mat D → Mat (B × A)}
    (h : Approximates m U S T) (hu : Uᴴ * U = 1) :
    Matches U (S.install m U) T :=
  h.second.matches hu (S.smooth _ _ _)

end Phase.Radius
end

end Papers.quantum_learning_and_measurement
