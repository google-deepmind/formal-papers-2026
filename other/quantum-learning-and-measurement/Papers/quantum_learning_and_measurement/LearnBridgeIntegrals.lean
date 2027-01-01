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

public import Papers.quantum_learning_and_measurement.LearnBridgeGaussian
public import Papers.quantum_learning_and_measurement.BlockChart

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Integrability of the collective readout and its directional statistics

The block density is a tensor power of a positive Gram matrix.
A Gaussian majorant remains after tilting by any effect, with tilt
parameter at most one quarter.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] {l t : ℕ}

/-- `raw` is given by `copies t (gram x)`. -/
def raw (t : ℕ) (x : Grid D l) := copies t (gram x)
/-- `raised` is given by `Real.exp (s * mass E (gram x)) • raw t x`. -/
def raised (t : ℕ) (E : Mat D) (s : ℝ) (x : Grid D l) :=
  Real.exp (s * mass E (gram x)) • raw t x

omit [Fintype D] [DecidableEq D] in
theorem continuous_raw (t : ℕ) : Continuous (raw t : Grid D l → Mat (Fin t → D)) :=
  (continuous_copies t).comp continuous_gram

omit [DecidableEq D] in
theorem continuous_raised (t : ℕ) (E : Mat D) (s : ℝ) :
    Continuous (raised t E s : Grid D l → Mat (Fin t → D)) := by
  classical
  exact (continuous_const.mul ((Lower.pairL E).continuous.comp continuous_gram)).rexp.smul
    (continuous_raw t)

omit [DecidableEq D] [Fintype D] in
theorem raw_pos [Finite D] (t : ℕ) (x : Grid D l) : 0 ≤ raw t x := by
  classical
  let _ := Fintype.ofFinite D
  exact copies_nonneg t (gram_nonneg x)

theorem radial_bound {a : ℝ} (ha : 0 ≤ a) (t : ℕ) {y : ℝ} (hy : y ≤ a / 4) :
    Real.exp (-a) * (Real.exp y * a ^ t) ≤
      Real.exp (-(1 / 2) * a) * ((4 : ℝ) ^ t * t.factorial) := by
  have h := Real.pow_div_factorial_le_exp (a / 4) (show 0 ≤ a / 4 by positivity) t
  rw [div_pow, div_div] at h
  have hh : a ^ t ≤ Real.exp (a / 4) * ((4 : ℝ) ^ t * t.factorial) := by
    exact (div_le_iff₀ (by positivity)).mp h
  calc
    _ ≤ Real.exp (-a) * (Real.exp y * (Real.exp (a / 4) * ((4 : ℝ) ^ t * t.factorial))) := by
      gcongr
    _ = Real.exp (-a + y + a / 4) * ((4 : ℝ) ^ t * t.factorial) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ _ := by gcongr; linarith

theorem raised_integrable (t : ℕ) {E : Mat D} (he : 0 ≤ E) (hu : E ≤ 1)
    {s : ℝ} (hs : s ≤ 1 / 4) : Integrable (raised t E s) (ginibre D l) := by
  rw [ginibre, integrable_tilted_iff (f := fun x : Grid D l => -‖x‖ ^ 2) radial_unit]
  refine ((radial (D := D) (l := l) (a := 1 / 2) (by norm_num)).mul_const
    ((4 : ℝ) ^ t * t.factorial)).mono' ?_ (ae_of_all _ ?_)
  · exact ((continuous_norm.pow 2).neg.rexp.smul
      (continuous_raised t E s)).aestronglyMeasurable
  intro x
  have hm : mass E (gram x) ≤ ‖x‖ ^ 2 := by
    apply (trace_mono (gram_nonneg x) hu).trans
    rw [one_mul, gram_trace, ← Complex.ofReal_pow, Complex.ofReal_re]
  have h : s * mass E (gram x) ≤ ‖x‖ ^ 2 / 4 :=
    (mul_le_mul hs hm (mass_nonneg he (gram_nonneg x)) (by norm_num)).trans_eq (by ring)
  simp only [raised, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply le_trans _ (radial_bound (sq_nonneg ‖x‖) t h)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (gram_copies_norm x t) (Real.exp_pos _).le) (Real.exp_pos _).le

theorem raw_integrable (t : ℕ) : Integrable (raw t) (ginibre D l) := by
  have he : raised t (0 : Mat D) 0 = (raw t : Grid D l → _) := by
    funext x
    simp [raised]
  simpa only [he] using
    raised_integrable (D := D) (l := l) t (E := 0) le_rfl zero_le_one (s := 0) (by norm_num)

/-- `gramMean` is given by `∫ x : Grid D l, raw t x ∂ginibre D l`. -/
def gramMean (D : Type*) [Fintype D] [DecidableEq D] (t l : ℕ) : Mat (Fin t → D) :=
  ∫ x : Grid D l, raw t x ∂ginibre D l

theorem gramMean_pos (D : Type*) [Fintype D] [DecidableEq D] (t l : ℕ) :
    0 ≤ gramMean D t l := integral_nonneg (raw_pos t)


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
