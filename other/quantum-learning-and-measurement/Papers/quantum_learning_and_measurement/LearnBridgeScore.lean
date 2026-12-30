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

public import Papers.quantum_learning_and_measurement.LearnBridgeTransform

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A centered quadratic comparison on each shell

Reduced to a trace against the true tensor state, the exponential
moment is bounded by the mean of a layer term and a directional count
term. This follows from the positive square of two commuting operators.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

variable {D : Type*} [Fintype D] [DecidableEq D] {P W X Q : Mat D} {t : ℕ}

omit [DecidableEq D] in
theorem mass_sub (L R X : Mat D) : mass (L - R) X = mass L X - mass R X := by
  simp only [mass, sub_mul, trace_sub, Complex.sub_re]

omit [DecidableEq D] in
theorem mass_comm (L R : Mat D) : mass L R = mass R L :=
  congrArg Complex.re (trace_mul_comm _ _)

theorem mass_one (h : Mixed X) : mass 1 X = 1 := by
  rw [mass, one_mul, h.2, Complex.one_re]

omit [DecidableEq D] in
theorem copies_mixed (h : Mixed X) (t : ℕ) : Mixed (copies t X) := by
  classical
  exact ⟨copies_nonneg t h.1, by rw [copies_trace, h.2, one_pow]⟩

omit [DecidableEq D] in
theorem event_bounds (hp : IsStarProjection P) (hx : Mixed X) :
    0 ≤ mass P X ∧ mass P X ≤ 1 := by
  classical
  exact ⟨mass_nonneg hp.nonneg hx.1, (trace_mono hx.1 hp.le_one).trans_eq (mass_one hx)⟩

omit [DecidableEq D] in
theorem comparison (a b : ℝ) (hp : 0 ≤ P) (hw : IsSelfAdjoint W) (hx : 0 ≤ X)
    (hc : Commute P W) :
    2 * (a * b * mass (P * W) X) ≤
      a ^ 2 * mass P X + b ^ 2 * mass (P * (W * W)) X := by
  classical
  let Z := a • (1 : Mat D) - b • W
  have hz : IsSelfAdjoint Z :=
    (IsSelfAdjoint.smul (IsSelfAdjoint.all a) (IsSelfAdjoint.one _)).sub
      (IsSelfAdjoint.smul (IsSelfAdjoint.all b) hw)
  have hc' : Commute P Z := ((Commute.one_right _).smul_right a).sub_right (hc.smul_right b)
  have hm := mass_nonneg ((hc'.mul_right hc').mul_nonneg hp hz.mul_self_nonneg) hx
  unfold Z at hm
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mass_sub,
    mass_smul] at hm
  linarith only [hm]

omit [DecidableEq D] in
theorem real_trace (hp : IsSelfAdjoint P) (hx : IsSelfAdjoint X) :
    (mass P X : ℂ) = Matrix.trace (P * X) := by
  have h : star (Matrix.trace (P * X)) = Matrix.trace (P * X) := by
    rw [← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, hp.star_eq, hx.star_eq,
      trace_mul_comm]
  have hi := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at hi
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

omit [DecidableEq D] in
theorem copies_mass (hp : IsSelfAdjoint P) (hx : IsSelfAdjoint X) (t : ℕ) :
    mass (copies t P) (copies t X) = mass P X ^ t := by
  classical
  rw [mass, ← copies_mul, copies_trace, ← real_trace hp hx, ← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem squared_mass (hq : IsStarProjection Q) (hx : Mixed X) (t : ℕ) (a : ℝ) :
    let W := copies t (turn Q a)
    mass (W * W) (copies t X) = (1 + (a ^ 2 - 1) * mass Q X) ^ t := by
  dsimp only
  rw [copies_turn_square a hq, copies_mass (turn_real hq) hx.1.isSelfAdjoint,
    turn_mass, hx.2, Complex.one_re]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
