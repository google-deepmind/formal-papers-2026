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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotTangent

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

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem linear_curve [Finite A] [Finite B] (T : Operation A B) {g : ℝ → Mat A} {Y : Mat A}
    (hg : HasDerivAt g Y t) : HasDerivAt (fun x => T (g x)) (T Y) t := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  exact ((LinearMap.toContinuousLinearMap T).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hg

omit [DecidableEq D] [Fintype D] in
theorem choi_along [Finite D] (he : f t = U) (hf : HasDerivAt f Z t) :
    HasDerivAt (fun x => choiOp (f x)) (fderiv ℝ choiOp U Z) t := by
  classical
  let _ := Fintype.ofFinite D
  subst U
  exact (smooth_choi (f t)).hasFDerivAt.comp_hasDerivAt t hf

omit [DecidableEq B] [DecidableEq D] [Fintype B] [Fintype D] in
theorem original_along [Finite B] [Finite D] (he : f t = U) (hf : HasDerivAt f Z t)
    (F : Operation (Slots m D) B) :
    HasDerivAt (original F ∘ f)
      (F (tangent m (choiOp U) (fderiv ℝ choiOp U Z))) t := by
  classical
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite D
  have ht := copies_derivative (choi_along he hf) m
  rw [he] at ht
  exact linear_curve F ht

omit [DecidableEq B] [Fintype B] in
theorem effective_along [Finite B] (hm : 0 < m) (hu : Uᴴ * U = 1)
    (he : f t = U) (hf : HasDerivAt f Z t) (F : Operation (Slots m D) B) :
    HasDerivAt (effective U F ∘ f)
      (F (tangent m (choiOp U) (fderiv ℝ choiOp U Z))) t := by
  classical
  let _ := Fintype.ofFinite B
  have hp : pureGate m U (f t) = U := by rw [he,pureGate_nominal hu]
  have hh := choi_along hp (along hm hu he hf)
  rw [map_nsmul] at hh
  have hd := linear_curve (average U F) hh
  rw [cancellation hm] at hd
  exact hd

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
