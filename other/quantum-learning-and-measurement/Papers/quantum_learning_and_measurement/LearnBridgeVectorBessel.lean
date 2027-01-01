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

public import Papers.quantum_learning_and_measurement.LearnBridgeFourierEnergy

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Bessel inequality for arbitrary vector functions and finite frequency sets
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Y ι : Type*} [MeasurableSpace Y] {μ : Measure Y}
  {c : ℝ} {φ : ι → Y → ℂ} {f : Y → E}

namespace Bessel

omit [CompleteSpace E] in
theorem pointwise (u v : E) (c : ℝ) :
    2*c*part u v ≤ ‖u‖^2 + c^2 * ‖v‖^2 := by
  have hh := sq_nonneg ‖u - (c:ℂ) • v‖
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,RCLike.re_to_complex,
    Complex.re_ofReal_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at hh
  rw [part,RCLike.re_to_complex]
  linarith

variable [IsFiniteMeasure μ]

theorem System.bessel (S : System μ φ c) (s : Finset ι) (hf : Integrable f μ)
    (hf₂ : Integrable (fun y => ‖f y‖ ^ 2) μ) :
    ∑ i ∈ s, ‖coeff μ (φ i) f‖^2 ≤ c * ∫ y, ‖f y‖^2 ∂μ := by
  let v (i : ι) := coeff μ (φ i) f
  have hi := S.part_int s v hf
  have hu : Integrable (fun y => ‖synth s φ v y‖^2) μ := by
    simpa only [part,inner_self_eq_norm_sq] using S.part_int s v (S.synth_int s v)
  have hh := integral_mono ((hi.const_mul (2*c))) (hu.add (hf₂.const_mul (c^2)))
    (fun y => pointwise (synth s φ v y) (f y) c)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add hu (hf₂.const_mul (c^2)),integral_const_mul,
    S.integral_part s v hf,S.energy] at hh
  simp only [part,v,inner_self_eq_norm_sq] at hh
  apply le_of_mul_le_mul_left _ S.positive
  linarith


end Bessel
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
