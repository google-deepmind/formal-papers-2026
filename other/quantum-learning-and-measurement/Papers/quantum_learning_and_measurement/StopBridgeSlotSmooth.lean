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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotDirection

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

open Phase.Metrology
variable {U Z : Mat D} {F : Operation (Slots m D) B} {f : ℝ → Mat D} {t : ℝ}

omit [DecidableEq D] [Fintype D] in
theorem entries [Finite D] (m : ℕ) (u v : Fin m → D) (s : Finset (Fin m)) :
    Differentiable ℝ (fun X : Mat D => ∏ i ∈ s, X (u i) (v i)) := by
  classical
  let _ := Fintype.ofFinite D
  induction s using Finset.induction_on with
  | empty => simp [differentiable_const]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have hh : Differentiable ℝ (fun X : Mat D => X (u i) (v i)) :=
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ (u i) (v i))).differentiable
    exact hh.mul ih

omit [DecidableEq D] [Fintype D] in
theorem smooth_copies [Finite D] (m : ℕ) : Differentiable ℝ (copies (n:=D) m) := by
  classical
  let _ := Fintype.ofFinite D
  intro X
  have hh : DifferentiableAt ℝ
      (fun Z : Mat D => fun i j => copies m Z i j) X :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => entries m i j univ X
  exact hh

omit [Fintype B] [DecidableEq B] in
omit [DecidableEq D] [Fintype D] in
theorem smooth_original [Finite D] (F : Operation (Slots m D) B) :
    Differentiable ℝ (original F) := by
  classical
  let _ := Fintype.ofFinite D
  exact (smooth_linear F).comp ((smooth_copies m).comp smooth_choi)

omit [Fintype B] [DecidableEq B] in
theorem smooth_effective (U : Mat D) (F : Operation (Slots m D) B) :
    Differentiable ℝ (effective U F) :=
  (smooth_linear (average U F)).comp (smooth_choi.comp (smooth_power m U))

omit [DecidableEq D] [Fintype D] in
theorem ray_deriv [Finite D] (U Z : Mat D) :
    HasDerivAt (fun t : ℝ => U + t • Z) Z 0 := by
  classical
  let _ := Fintype.ofFinite D
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const Z).const_add U

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
