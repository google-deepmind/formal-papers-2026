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

public import Papers.quantum_learning_and_measurement.StopBridgeSlotSmooth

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

omit [DecidableEq B] [DecidableEq D] [Fintype B] [Fintype D] in
theorem along_line [Finite B] [Finite D] (G : Mat D → Mat B) (h : Differentiable ℝ G) (U Z : Mat D)
    :
    HasDerivAt (G ∘ fun t : ℝ => U + t • Z) (fderiv ℝ G U Z) 0 := by
  classical
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite D
  have hh := (h _).hasFDerivAt.comp_hasDerivAt 0 (ray_deriv U Z)
  simpa only [zero_smul,add_zero] using hh

omit [DecidableEq B] [DecidableEq D] [Fintype B] [Fintype D] in
theorem original_formula [Finite B] [Finite D] (F : Operation (Slots m D) B) (U Z : Mat D) :
    fderiv ℝ (original F) U Z = F (tangent m (choiOp U) (fderiv ℝ choiOp U Z)) := by
  classical
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite D
  exact (along_line _ (smooth_original F) U Z).unique
    (original_along (by simp) (ray_deriv U Z) F)

omit [DecidableEq B] [Fintype B] in
theorem effective_formula [Finite B] (hm : 0 < m) (hu : Uᴴ * U = 1)
    (F : Operation (Slots m D) B) (Z : Mat D) :
    fderiv ℝ (effective U F) U Z = F (tangent m (choiOp U) (fderiv ℝ choiOp U Z)) := by
  classical
  let _ := Fintype.ofFinite B
  exact (along_line _ (smooth_effective U F) U Z).unique
    (effective_along hm hu (by simp) (ray_deriv U Z) F)

omit [DecidableEq B] [Fintype B] in
theorem derivative_eq [Finite B] (hm : 0 < m) (hu : Uᴴ * U = 1)
    (F : Operation (Slots m D) B) :
    fderiv ℝ (effective U F) U = fderiv ℝ (original F) U := by
  classical
  let _ := Fintype.ofFinite B
  apply ContinuousLinearMap.ext
  intro Z
  rw [original_formula,effective_formula hm hu]

omit [DecidableEq B] [Fintype B] in
theorem local_match [Finite B] (hm : 0 < m) (hu : Uᴴ * U = 1) (F : Operation (Slots m D) B) :
    Matches U (effective U F) (original F) := by
  classical
  let _ := Fintype.ofFinite B
  refine ⟨nominal hm hu F,?_⟩
  intro E _ _ x g hg _ h
  have ha : HasFDerivAt (effective U F) (fderiv ℝ (original F) U) (g x) := by
    rw [hg,← derivative_eq hm hu]
    exact (smooth_effective U F U).hasFDerivAt
  have hb : HasFDerivAt (original F) (fderiv ℝ (original F) U) (g x) := by
    rw [hg]
    exact (smooth_original F U).hasFDerivAt
  exact ⟨_,ha.comp x h.hasFDerivAt,hb.comp x h.hasFDerivAt⟩

end Phase.Radius.Slot
end

end Papers.quantum_learning_and_measurement
