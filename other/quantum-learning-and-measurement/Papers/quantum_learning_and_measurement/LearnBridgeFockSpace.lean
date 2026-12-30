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

public import Papers.quantum_learning_and_measurement.LearnBridgeFockCCR
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Hilbert direct sum of all symmetric sectors
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real TensorProduct
noncomputable section
namespace QuantumLearning.Stationary
namespace Boson
open QuantumLearning.Control (Joint)
open QuantumLearning.Control.Joint
open QuantumLearning.Control.Probe (Op)
open UniformSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {n m k q l : ℕ} {x y f g : E}

variable (E)

/-- `layer` in hilbert direct sum of all symmetric sectors. -/
def layer : (n : ℕ) → Sector E n
  | 0 => Sector.ground E
  | n+1 => (layer n).higher

/-- Abbreviation for `(layer E n).Space`. -/
abbrev Grade (n : ℕ) := (layer E n).Space
/-- Abbreviation for `lp (Grade E) 2`. -/
abbrev Space := lp (Grade E) 2

variable {E}

/-- `put` is given by `lp.singleContinuousLinearMap ℂ (Grade E) 2 n`. -/
def put (n : ℕ) : Grade E n →L[ℂ] Space E :=
  lp.singleContinuousLinearMap ℂ (Grade E) 2 n

theorem put_norm (n : ℕ) (v : Grade E n) : ‖put n v‖ = ‖v‖ :=
  lp.norm_single (by simp : (0:ℝ≥0∞) < 2) n v

theorem put_inner (n : ℕ) (v : Grade E n) (u : Space E) :
    inner ℂ (put n v) u = inner ℂ v (u n) :=
  lp.inner_single_left n v u

theorem get_put (n : ℕ) (v : Grade E n) : put n v n = v :=
  lp.single_apply_self 2 n v

theorem get_other (v : Grade E n) (h : m ≠ n) : put n v m = 0 :=
  lp.single_apply_ne 2 n v h

theorem adjoint_put (u : Space E) (n : ℕ) : (put n).adjoint u = u n := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,put_inner]

theorem put_series (u : Space E) : HasSum (fun n => put n (u n)) u :=
  lp.hasSum_single ENNReal.ofNat_ne_top u

omit [CompleteSpace H] in
theorem ext_put {L K : Space E →L[ℂ] H}
    (h : ∀ n (v : Grade E n), L (put n v) = K (put n v)) : L = K := by
  apply ContinuousLinearMap.ext
  intro u
  have hl := (put_series u).mapL L
  simp_rw [h] at hl
  exact hl.unique ((put_series u).mapL K)

/-- `vacuum` is given by `put 0 ((layer E 0).power 0)`. -/
def vacuum (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Space E :=
  put 0 ((layer E 0).power 0)

theorem vacuum_norm (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    ‖vacuum E‖ = 1 := by
  rw [vacuum,put_norm]
  exact norm_one (α := ℂ)


end Boson
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
