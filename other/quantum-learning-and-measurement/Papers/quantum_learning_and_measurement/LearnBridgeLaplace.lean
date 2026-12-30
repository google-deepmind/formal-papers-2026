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

public import Papers.quantum_learning_and_measurement.LearnBridgeChange
public import Papers.quantum_learning_and_measurement.LearnBridgeGaussianSupport

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A matrix-valued Gaussian Laplace transform

The change of variables sends a tilted Gram density back to the
original one and acts on the data space by a tensor power.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open Matrix Finset
noncomputable section
namespace QuantumLearning.Block.Learn

open MeasureTheory

variable {D : Type*} [Fintype D] [DecidableEq D] {l t : ℕ}
  {A Q : Mat D} {s : ℝ}

theorem ginibre_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Grid D l → E} (hf : Continuous f) (ha : 0 < Complex.normSq A.det)
    (hfg : ∀ x, Real.exp (-‖transform l A x‖ ^ 2) • f (transform l A x) =
       Real.exp (-‖x‖ ^ 2) • g x) :
    ∫ x, f x ∂ginibre D l = Complex.normSq A.det ^ l • ∫ x, g x ∂ginibre D l := by
  rw [ginibre, integral_tilted, integral_tilted]
  let c := ∫ x : Grid D l, Real.exp (-‖x‖ ^ 2)
  have hcont : Continuous fun x : Grid D l => (Real.exp (-‖x‖ ^ 2) / c) • f x :=
    ((continuous_norm.pow 2).neg.rexp.div_const c).smul hf
  refine (substitute hcont ha).trans ?_
  apply congrArg (_ • ·)
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [div_eq_inv_mul, mul_smul, hfg, div_eq_inv_mul, mul_smul]

theorem transformed_norm (h : star A * (1 - s • Q) * A = 1) (x : Grid D l) :
    -‖transform l A x‖ ^ 2 + s * mass Q (gram (transform l A x)) = -‖x‖ ^ 2 := by
  have he (y : Grid D l) : mass (1 - s • Q) (gram y) = ‖y‖ ^ 2 - s * mass Q (gram y) := by
    rw [mass, sub_mul, one_mul, trace_sub, Complex.sub_re, gram_trace,
      ← Complex.ofReal_pow, Complex.ofReal_re, ← mass_smul]
    rfl
  have hh := he (transform l A x)
  have h₀ : mass (1 - s • Q) (gram (transform l A x)) = ‖x‖ ^ 2 := by
    rw [mass, transform_gram, ← mul_assoc, ← mul_assoc, trace_mul_cycle,
      ← mul_assoc, h, one_mul, gram_trace, ← Complex.ofReal_pow, Complex.ofReal_re]
  linarith only [hh, h₀]

theorem integral_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Mat D} (hf : Integrable F μ) (L R : Mat D) :
    ∫ x, L * F x * R ∂μ = L * (∫ x, F x ∂μ) * R := by
  have hh : Integrable (fun x => L * F x) μ := hf.const_mul L
  rw [integral_mul_const_of_integrable hh, integral_const_mul_of_integrable hf]

theorem raised_integral (t l : ℕ) (h : star A * (1 - s • Q) * A = 1)
    (ha : 0 < Complex.normSq A.det) :
    ∫ x, raised t Q s x ∂ginibre D l =
      Complex.normSq A.det ^ l • (copies t A * gramMean D t l * star (copies t A)) := by
  let g := fun x : Grid D l => copies t A * raw t x * star (copies t A)
  have hfg (x : Grid D l) :
      Real.exp (-‖transform l A x‖ ^ 2) • raised t Q s (transform l A x) =
      Real.exp (-‖x‖ ^ 2) • g x := by
    rw [raised, smul_smul, ← Real.exp_add, transformed_norm h, transform_raw]
  exact (ginibre_change (continuous_raised t Q s) ha hfg).trans <|
    congrArg (_ • ·) (integral_sandwich (raw_integrable (D := D) (l := l) t)
      (copies t A) (star (copies t A)))

theorem gramMean_unitary (t l : ℕ) (h : star A * A = 1) :
    Commute (gramMean D t l) (copies t A) := by
  have he : Complex.normSq A.det = 1 := by
    have hh := congrArg Matrix.det h
    rw [star_eq_conjTranspose, det_mul, det_one, det_conjTranspose, Complex.star_def,
      mul_comm, Complex.mul_conj] at hh
    exact_mod_cast hh
  have hh := raised_integral t l (A := A) (Q := 0) (s := 0)
    (by simp [h]) (by rw [he]; norm_num)
  simp only [raised, zero_mul, Real.exp_zero, one_smul, he, one_pow] at hh
  change gramMean D t l = _ at hh
  change gramMean D t l * copies t A = copies t A * gramMean D t l
  calc
    _ = copies t A * gramMean D t l * star (copies t A) * copies t A :=
      congrArg (· * copies t A) hh
    _ = _ := by rw [mul_assoc, copies_unitary t h, mul_one]


end QuantumLearning.Block.Learn
end

end Papers.quantum_learning_and_measurement
