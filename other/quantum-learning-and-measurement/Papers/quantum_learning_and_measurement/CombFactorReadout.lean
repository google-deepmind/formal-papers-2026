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

public import Papers.quantum_learning_and_measurement.CombFactorRadial

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Turning a sequence of physical exposures into a displacement estimate

The interleaved norm conservation and potential inequality supply the
unit-mass scalar readout. Its half-plane integral estimate controls the
entire displacement of the purified joint state.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset Band
open scoped Matrix Topology ComplexConjugate InnerProductSpace ComplexOrder
variable {P : List Port} {G R : Register} {κ : ℝ}

open MeasureTheory Real
variable {d : Process P R}

theorem Tester.weight_rest (t : Tester P G) (h : d.Valid) :
    weight t.F d.rest = 1 := by
  rw [weight, Tester.F, ← overlap_test, ← standby, t.rest_normalized h, Complex.one_re]

theorem Tester.weight_edge (t : Tester P G) (h : d.Valid) (x : ℝ) :
    weight t.F (d.active (edge x)) = 1 := by
  rw [weight, Tester.F, ← overlap_test, ← signal, t.signal_normalized h, Complex.one_re]

theorem Tester.observation_le (t : Tester P G) (h : d.Valid) (x : ℝ) :
    ‖t.observation d (edge x)‖ ≤ 1 := by
  let a := t.observation d (edge x)
  have hp := weight_nonneg t.positive (d.active (edge x) - a • d.rest)
  rw [weight_sub t.positive, weight_smul, t.weight_edge h, t.weight_rest h, conjTranspose_smul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.star_def,
    show trace (t.F * d.active (edge x) * d.restᴴ) = a from rfl,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at hp
  change ‖a‖ ≤ 1
  nlinarith only [hp]

theorem Tester.observation_budget (t : Tester P G) (h : d.Valid) {y : ℝ} (hy : 0 < y) :
    y * (1 - (t.observation d y).re) ≤ t.spend d := by
  have ht := t.potential_bound h hy
  have hz := mul_nonneg hy.le (weight_nonneg t.positive (d.active y - d.rest))
  rw [arrayPotential, signal, standby, ← Matrix.mul_sub, overlap_test, overlap_test] at ht
  change y * weight t.F (d.active y - d.rest) - (y/2) * weight t.F (d.active y) ≤ _ at ht
  rw [weight_sub t.positive, t.weight_rest h] at ht hz
  unfold observation
  linarith only [ht, hz]

theorem Tester.readout (t : Tester P G) (h : d.Valid) :
    Readout (fun _ : Unit => t.observation d) (fun _ => 1) (t.spend d) := by
  refine ⟨fun _ => (t.observation_radial h).regular,
    fun _ => by simpa only [Complex.ofReal_one] using (t.observation_radial h).limit, ?_⟩
  intro y hy
  rw [Fintype.sum_unique]
  exact t.observation_budget h hy

theorem Tester.displacement (t : Tester P G) (h : d.Valid) :
    Integrable (fun x => weight t.F (d.active (edge x) - d.rest)) ∧
      (∫ x, weight t.F (d.active (edge x) - d.rest)) ≤ 2 * π * t.spend d := by
  obtain ⟨hi,hl⟩ := Band.quadratic_full (t.readout h) (t.observation_le h)
  have he (x : ℝ) : weight t.F (d.active (edge x) - d.rest) =
      2 * (1 - (t.observation d (edge x)).re) := by
    rw [weight_sub t.positive, t.weight_edge h, t.weight_rest h, observation]
    ring
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  linarith only [hl]

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
