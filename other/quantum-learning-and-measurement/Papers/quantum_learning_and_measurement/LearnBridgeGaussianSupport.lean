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

public import Papers.quantum_learning_and_measurement.LearnBridgeIntegrals

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact support of the Gaussian normalization

A zero quadratic expectation is zero on every rectangular matrix, since
the reference measure has full support. Conversely annihilating all the
columns annihilates the integral. These two implications identify the
support projections used in the row estimate.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] {l t : ℕ}
  {B : Mat (Fin t → D)}

omit [Fintype D] [DecidableEq D] in
theorem raw_factor (t : ℕ) (x : Grid D l) :
    raw t x = copies t (rect x) * (copies t (rect x))ᴴ := by
  rw [raw, gram, copies_mul, copies_star]

theorem gramMean_null (h : B * gramMean D t l = 0) (G : Matrix D (Fin l) ℂ) :
    B * copies t G = 0 := by
  let L := Lower.pairL (star B * B)
  let f := fun x : Grid D l => L (raw t x)
  have hc : Continuous f := L.continuous.comp (continuous_raw t)
  have hi : Integrable f (ginibre D l) := L.integrable_comp (raw_integrable t)
  have hp : 0 ≤ f := fun x => mass_nonneg (star_mul_self_nonneg B) (raw_pos t x)
  have hz : ∫ x, f x ∂ginibre D l = 0 := by
    rw [show f = _ from rfl, L.integral_comp_comm (raw_integrable t)]
    change (Matrix.trace (star B * B * gramMean D t l)).re = 0
    rw [mul_assoc, h, mul_zero, trace_zero, Complex.zero_re]
  have ha := (integral_eq_zero_iff_of_nonneg hp hi).mp hz
  have he : f = 0 := (hc.ae_eq_iff_eq (μ := volume) continuous_zero).mp
    (ginibre_dominates.ae_eq ha)
  have hg := congrFun he (unroll G)
  change (Matrix.trace (star B * B * raw t (unroll G))).re = 0 at hg
  rw [raw_factor, rect_unroll] at hg
  have hs : Matrix.trace (B * copies t G * (B * copies t G)ᴴ) =
      Matrix.trace (star B * B * (copies t G * (copies t G)ᴴ)) := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, trace_mul_cycle, star_eq_conjTranspose,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  apply Complex.ext
  · rw [hs]; exact hg
  · exact (Complex.nonneg_iff.mp
      (posSemidef_self_mul_conjTranspose (B * copies t G)).trace_nonneg).2.symm

theorem gramMean_minimal
    (h : ∀ G : Matrix D (Fin l) ℂ, B * copies t G = 0) :
    B * gramMean D t l = 0 := by
  refine (integral_const_mul_of_integrable (c := B) (raw_integrable (D := D) (l :=
      l) t)).symm.trans ?_
  have he (x : Grid D l) : B * raw t x = 0 := by
    rw [raw_factor, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  simp only [he, integral_zero]

/-- `levels` is given by `supp (gramMean D t l)`. -/
def levels (D : Type*) [Fintype D] [DecidableEq D] (t l : ℕ) := supp (gramMean D t l)

theorem levels_cover (D : Type*) [Fintype D] [DecidableEq D] (t l : ℕ) :
    Covers l (levels D t l) := by
  refine ⟨supp_projection (gramMean_pos D t l), ?_, fun _ h =>
    supp_annihilate (gramMean_minimal h)⟩
  intro G
  have hz : (levels D t l - 1) * gramMean D t l = 0 := by
    rw [sub_mul, levels, supp_mul (gramMean_pos D t l), one_mul, sub_self]
  have hh := gramMean_null hz G
  rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hh


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
