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

public import Papers.quantum_learning_and_measurement.LearnBridgeLinearSeries

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Analytic Heisenberg actions with independent ket and bra propagators
-/

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace QuantumLearning.Control.Probe

open Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R S x : ℝ} {m n k : ℕ}

/-- Abbreviation for `E →L[ℂ] E`. -/
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E
/-- Abbreviation for `Op E →L[ℂ] Op E`. -/
abbrev Action (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  Op E →L[ℂ] Op E

variable {u v : ℕ → Op E}

/-- `adj` is given by `ContinuousLinearMap.adjoint (u n)`. -/
def adj (u : ℕ → Op E) (n : ℕ) := ContinuousLinearMap.adjoint (u n)

theorem adj_controlled (hu : Controlled u R) : Controlled (adj u) R := by
  intro n
  rw [adj, ContinuousLinearMap.adjoint.norm_map]
  exact hu n

theorem value_adj (hu : Controlled u R) (hx : |x| ≤ 1) :
    value (adj u) x = ContinuousLinearMap.adjoint (value u x) := by
  let f := (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := E) (F :=
      E)).toContinuousLinearEquiv.toContinuousLinearMap
  have h := ((hu.hasSum hx).mapL f).tsum_eq
  simp only [map_smulₛₗ, map_pow, Complex.conj_ofReal] at h
  exact h

/-- `left` is given by `ContinuousLinearMap.mul ℂ (Op E)`. -/
def left : Op E →L[ℂ] Action E := ContinuousLinearMap.mul ℂ (Op E)

/-- `right` is given by `(ContinuousLinearMap.mul ℂ (Op E)).flip`. -/
def right : Op E →L[ℂ] Action E := (ContinuousLinearMap.mul ℂ (Op E)).flip

omit [CompleteSpace E] in
theorem left_bound (U : Op E) : ‖left U‖ ≤ ‖U‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun X => norm_mul_le U X)

omit [CompleteSpace E] in
theorem right_bound (U : Op E) : ‖right U‖ ≤ ‖U‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun X =>
    (norm_mul_le X U).trans_eq (mul_comm _ _))

/-- `sandwich` is given by `convolve (fun n => left (adj u n)) (fun n => right (v n))`. -/
def sandwich (u v : ℕ → Op E) : ℕ → Action E :=
  convolve (fun n => left (adj u n)) (fun n => right (v n))

theorem ctlLeft (hu : Controlled u R) :
    Controlled (fun n => left (adj u n)) R :=
  fun n => (left_bound (adj u n)).trans (adj_controlled hu n)

omit [CompleteSpace E] in
theorem ctlRight (hu : Controlled u R) :
    Controlled (fun n => right (u n)) R :=
  fun n => (right_bound (u n)).trans (hu n)

theorem sandwich_controlled (hu : Controlled u R) (hv : Controlled v S) :
    Controlled (sandwich u v) (R+S) :=
  (ctlLeft hu).convolve (ctlRight hv)

theorem value_sandwich (hu : Controlled u R) (hv : Controlled v S) (hx : |x| ≤ 1) (X : Op E) :
    value (sandwich u v) x X =
      ContinuousLinearMap.adjoint (value u x) * X * value v x := by
  rw [sandwich, value_convolve (ctlLeft hu)
    (ctlRight hv) hx, value_linear (A := Op E) (B := Action E) (adj_controlled hu) left hx,
    value_linear (A := Op E) (B := Action E) hv right hx, value_adj hu hx, mul_assoc]
  rfl


end QuantumLearning.Control.Probe
end

end Papers.quantum_learning_and_measurement
