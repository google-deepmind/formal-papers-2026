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

public import Papers.quantum_learning_and_measurement.FisherSLD
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Symmetry coordinates for the three-call phase experiment
-/

open Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

noncomputable section
namespace Phase.ThreeCalls


/-- The middle six populations have one common value when all three slots
can be permuted. The edge parameter is its complex modulus. -/
structure Cube (a b r : ℝ) : Prop where
  /-- `Cube.left` has type `0 ≤ a`. -/
  left : 0 ≤ a
  /-- `Cube.middle` has type `0 ≤ b`. -/
  middle : 0 ≤ b
  /-- `Cube.edge` has type `0 ≤ r`. -/
  edge : 0 ≤ r
  /-- `Cube.trace` has type `a + 3*b = 1/2`. -/
  trace : a + 3*b = 1/2
  /-- `Cube.cone` has type `3*r^2 ≤ a*(b-2*r)`. -/
  cone : 3*r^2 ≤ a*(b-2*r)

/-- Two middle orbits after choosing the final slot. -/
structure Slice (a b c r : ℝ) : Prop where
  /-- `Slice.left` has type `0 ≤ a`. -/
  left : 0 ≤ a
  /-- `Slice.pair` has type `0 ≤ b`. -/
  pair : 0 ≤ b
  /-- `Slice.middle` has type `0 ≤ c`. -/
  middle : 0 ≤ c
  /-- `Slice.edge` has type `0 ≤ r`. -/
  edge : 0 ≤ r
  /-- `Slice.trace` has type `a + b + 2*c = 1/2`. -/
  trace : a + b + 2*c = 1/2
  /-- `Slice.cone` has type `2*(a+b)*r^2 ≤ a*b*c`. -/
  cone : 2*(a+b)*r^2 ≤ a*b*c
  /-- `Slice.zero` has type `a+b = 0 → r = 0`. -/
  zero : a+b = 0 → r = 0

variable {a b c r : ℝ}

theorem edge_cap (q : Cube a b r) : a + 3*r ≤ Real.sqrt (a/2) := by
  have h := Real.sq_sqrt (show 0 ≤ a/2 by linarith [q.left])
  nlinarith [Real.sqrt_nonneg (a/2), q.left, q.edge, q.cone,
    congrArg (fun x : ℝ => a*x) q.trace]

/-- A coherent choice of the last call divides a joint edge equally between
the two branches which can flip it. This includes the singular endpoints. -/
theorem recover_slices (q : Cube a b r) :
    ∃ d e, Slice a d e (3*r/2) ∧ d + 2*e = 3*b := by
  let s := Real.sqrt (a/2)
  have hs : s^2 = a/2 := Real.sq_sqrt (by linarith [q.left])
  have h₁ : a + 3*r ≤ s := edge_cap q
  have h₂ : s ≤ 1/2 := by nlinarith [q.trace, q.middle]
  have h₃ : 0 ≤ s-a := by linarith [q.edge]
  have h₄ : 0 ≤ (1/2-s)/2 := by linarith
  have h₅ : (3*r/2)^2 ≤ ((s-a)/2)^2 := by nlinarith [q.edge]
  have h₆ : 2*a*((1/2-s)/2) = (s-a)*(a+(s-a)) := by nlinarith
  refine ⟨s-a,(1/2-s)/2, ⟨q.left,h₃,h₄,by linarith [q.edge],by ring,?_,?_⟩,
    by linarith [q.trace]⟩
  · have hk := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(a+(s-a)) by linarith [q.left])
    nlinarith only [hk, congrArg (fun x : ℝ => x*(s-a)) h₆]
  · intro h
    linarith [q.left,q.edge]

end Phase.ThreeCalls


end

end Papers.quantum_learning_and_measurement
