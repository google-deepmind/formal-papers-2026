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

public import Papers.quantum_learning_and_measurement.ResetBridgeLearnConvex

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The unique minimum-Frobenius choice among all nearest processes
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker
open QuantumLearning.Block QuantumLearning.Block.Last QuantumLearning.Block.Lower
open QuantumLearning.Reset.Testing

noncomputable section
namespace QuantumLearning.Reset.Learning

universe u v
variable {T A B : Type u} [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {Ω : Type v} [Fintype Ω] {pre : Earlier T}
  {E F X Y J : Mat (B × T × A)}


section
variable {n : Type u} [Fintype n] {X Y : Mat n}

/-- `frobeniusSq` is given by `(Xᴴ * X).trace.re`. -/
def frobeniusSq (X : Mat n) : ℝ := (Xᴴ * X).trace.re

lemma frobenius_continuous : Continuous (frobeniusSq : Mat n → ℝ) := by
  unfold frobeniusSq
  fun_prop

lemma frobenius_positive (hx : X ≠ 0) : 0 < frobeniusSq X := by
  have h := posSemidef_conjTranspose_mul_self X
  apply lt_of_le_of_ne (Complex.nonneg_iff.mp h.trace_nonneg).1
  intro hz
  exact hx (conjTranspose_mul_self_eq_zero.mp (Phase.trace_re_zero h hz.symm))

lemma frobenius_mix (X Y : Mat n) {a b : ℝ} (hab : a + b = 1) :
    frobeniusSq (a • X + b • Y) + a*b*frobeniusSq (X-Y) =
      a*frobeniusSq X + b*frobeniusSq Y := by
  simp only [frobeniusSq,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,
    star_trivial,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,
    trace_add,trace_sub,trace_smul,Complex.add_re,Complex.sub_re,Complex.smul_re,
    smul_eq_mul]
  linear_combination (a*(Xᴴ*X).trace.re+b*(Yᴴ*Y).trace.re)*hab

theorem frobenius_strict {S : Set (Mat n)} (hs : Convex ℝ S) :
    StrictConvexOn ℝ S frobeniusSq := by
  refine ⟨hs,?_⟩
  intro X _ Y _ hne a b ha hb hab
  have hp := mul_pos (mul_pos ha hb) (frobenius_positive (sub_ne_zero.mpr hne))
  simp only [smul_eq_mul]
  linarith only [frobenius_mix X Y hab,hp]

end

omit [DecidableEq B] in
theorem unique_projection (pre : Earlier T) (J : Mat (B × T × A)) :
    ∃! X, X ∈ minimizers pre J ∧ IsMinOn frobeniusSq (minimizers pre J) X := by
  classical
  have hn : (minimizers pre J).Nonempty := Learn.nearest_exists pre J
  obtain ⟨X,hx,hm⟩ := (minimizers_compact pre J).exists_isMinOn hn
    frobenius_continuous.continuousOn
  refine ⟨X,⟨hx,hm⟩,?_⟩
  rintro Y ⟨hy,hh⟩
  exact (frobenius_strict (minimizers_convex pre J)).eq_of_isMinOn hh hm hy hx

/-- `projection` is given by `Classical.choose (unique_projection pre J).exists`. -/
def projection (pre : Earlier T) (J : Mat (B × T × A)) :=
  Classical.choose (unique_projection pre J).exists

omit [DecidableEq B] in
theorem projection_spec (pre : Earlier T) (J : Mat (B × T × A)) :
    pre.Deterministic (projection pre J) ∧
      (∀ X, pre.Deterministic X → pre.dist J (projection pre J) ≤ pre.dist J X) ∧
      (∀ X ∈ minimizers pre J, frobeniusSq (projection pre J) ≤ frobeniusSq X) := by
  classical
  obtain ⟨⟨hp,he⟩,hm⟩ := Classical.choose_spec (unique_projection pre J).exists
  exact ⟨hp,he,isMinOn_iff.mp hm⟩

omit [DecidableEq B] in
theorem projection_bound (hx : pre.Deterministic X) (J : Mat (B × T × A)) :
    pre.dist X (projection pre J) ≤ 2 * pre.dist J X := by
  classical
  apply (pre.dist_triangle X J _).trans
  rw [pre.dist_symm X J,two_mul]
  exact add_le_add le_rfl ((projection_spec pre J).2.1 _ hx)

end QuantumLearning.Reset.Learning

end

end Papers.quantum_learning_and_measurement
