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

public import Papers.quantum_learning_and_measurement.BlockCoordinates
public import Papers.quantum_learning_and_measurement.BlockAverages
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Fisher information of the actual outcome law

The real parameter x perturbs each specimen by x 𝒜(B)/√2. We differentiate
the product inside the tester and recover the log-likelihood derivative and
the sum of squared scores in arbitrary orthonormal Hermitian coordinates.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block

variable {d D I A : Type*} [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
  [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A]
  {Ω : Type*} [Fintype I] [Fintype Ω]

namespace Wires

variable (w : Wires I D A)

/-- `path` is given by `w.pack s fun _ => 1 + (x / Real.sqrt 2) • B`. -/
def path (s : Finset I) (B : Mat D) (x : ℝ) : A :=
  w.pack s fun _ => 1 + (x / Real.sqrt 2) • B

omit [Fintype I] [PartialOrder A] [StarOrderedRing A] in
theorem path_zero (s : Finset I) (B : Mat D) : w.path s B 0 = 1 := by
  simp [path]

omit [Fintype I] [PartialOrder A] [StarOrderedRing A] in
theorem path_deriv (s : Finset I) (B : Mat D) :
    HasDerivAt (w.path s B) ((1 / Real.sqrt 2) • ∑ i ∈ s, w.put i B) 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [sum_empty, smul_zero]
    exact hasDerivAt_const _ _
  | @insert i s hi ih =>
    have he : w.path (insert i s) B =
        (fun x : ℝ => 1 + (x / Real.sqrt 2) • w.put i B) * w.path s B := by
      funext x
      simp only [path, Pi.mul_apply, pack_insert w hi, map_add, map_one,
        ← Complex.coe_smul, map_smul]
    have hd := ((hasDerivAt_id' (0 : ℝ)).div_const (Real.sqrt 2)).smul_const (w.put i B)
    have h := (hd.const_add 1).mul ih
    rw [he, sum_insert hi, smul_add]
    simpa only [zero_div, zero_smul, add_zero, path_zero, mul_one, one_mul] using h

end Wires

namespace State

/-- `continuousR` has type `A →L[ℝ] ℝ` in fisher information of the actual outcome law. -/
def continuousR (ψ : State A) : A →L[ℝ] ℝ := ψ.R.mkContinuous 1 fun x => by
  rw [one_mul, Real.norm_eq_abs, State.R_eq]
  exact (Complex.abs_re_le_norm _).trans (ψ.contractive x)

end State

namespace Tester

variable (t : Tester Ω I A) (m : Model D d) (w : Wires I D A)

/-- Outcome probability along a normalized Hermitian coordinate. -/
def law (y : Ω) (B : Mat d) (x : ℝ) : ℝ :=
  (t.effect y (w.power (m.X + (x / Real.sqrt 2) • m.signed B))).re

omit [Fintype Ω] in
theorem law_zero (y : Ω) (B : Mat d) : t.law m w y B 0 = t.p m w y := by
  simp only [law, p, zero_div, zero_smul, add_zero]

variable {t m w}

theorem law_eq (hn : t.Normalized m w) (y : Ω) (B : Mat d) :
    t.law m w y B = fun x => t.p m w y * (post hn y).R (w.path univ (m.tangent B) x) := by
  funext x
  rw [law, weighted_re hn, Wires.path]
  change _ = (t.effect y (w.power m.S * w.power _ * w.power m.S)).re
  rw [Wires.power_mul, Wires.power_mul, mul_add, mul_one, add_mul, mul_smul_comm,
    smul_mul_assoc, m.sandwich_tangent, Model.X]

/-- A score defined at every branch. Only positive-probability branches use
the logarithm. -/
def component (hn : t.Normalized m w) (y : Ω) (B : Mat d) : ℝ :=
  (Matrix.trace (B * score m w (post hn y))).re / Real.sqrt 2

theorem law_deriv (hn : t.Normalized m w) (y : Ω) (B : Mat d) :
    HasDerivAt (t.law m w y B) (t.p m w y * component hn y B) 0 := by
  rw [law_eq hn]
  apply HasDerivAt.const_mul
  have h := (post hn y).continuousR.hasFDerivAt.comp_hasDerivAt 0
      (w.path_deriv univ (m.tangent B))
  unfold State.continuousR at h
  rw [LinearMap.mkContinuous_apply, map_smul, smul_eq_mul, one_div, inv_mul_eq_div] at h
  rw [component, score_pairing]
  exact h

theorem log_score (hn : t.Normalized m w) {y : Ω} (hy : t.p m w y ≠ 0) (B : Mat d) :
    HasDerivAt (fun x => Real.log (t.law m w y B x))
      ((Matrix.trace (B * score m w (post hn y))).re / Real.sqrt 2) 0 := by
  have h := (law_deriv hn y B).log (by rw [law_zero]; exact hy)
  rw [law_zero, mul_div_cancel_left₀ _ hy] at h
  exact h

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (q : Coordinates d κ)

theorem sum_score_sq (hn : t.Normalized m w) (y : Ω) :
    ∑ a, component hn y (q.H a) ^ 2 = energy hn y / 2 := by
  have hs : IsSelfAdjoint (score m w (post hn y)) := (score_hermitian _ _ _).eq
  simp only [component, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    ← Finset.sum_div, q.parseval hs, energy]

/-- Trace of the classical Fisher matrix, defined from directional derivatives.
Division by zero contributes zero, consistent with `law_deriv`. -/
def fisher (t : Tester Ω I A) (m : Model D d) (w : Wires I D A) : ℝ :=
  ∑ y, ∑ a, (deriv (t.law m w y (q.H a)) 0) ^ 2 / t.p m w y

theorem fisher_eq (hn : t.Normalized m w) :
    t.fisher q m w = (∑ y, t.p m w y * energy hn y) / 2 := by
  rw [fisher, Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_div_assoc, ← sum_score_sq q hn, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [(law_deriv hn y _).deriv]
  by_cases hy : t.p m w y = 0
  · simp [hy]
  · field_simp

/-- The per-block Fisher trace bound from the raw tester law. -/
theorem fisher_le [DecidableEq I] (hn : t.Normalized m w) (hc : t.Causal m w) :
    t.fisher q m w ≤ 12 * (Fintype.card I : ℝ) * Real.sqrt (Fintype.card I) := by
  rw [fisher_eq q hn]
  exact limitedFI hn hc

end Tester


end QuantumLearning.Block

end

end Papers.quantum_learning_and_measurement
