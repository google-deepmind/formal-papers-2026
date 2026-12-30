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

public import Papers.quantum_learning_and_measurement.LearnBridgeFourierSynthesis

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Energy identity for the Hilbert-valued synthesis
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

variable (S : System μ φ c) (s : Finset ι) (v : ι → E)

/-- `part` is given by `RCLike.re (inner ℂ x y)`. -/
def part (x y : E) := RCLike.re (inner ℂ x y)

omit [CompleteSpace E] [MeasurableSpace Y] in
theorem part_synth (y : Y) :
    part (synth s φ v y) (f y) = ∑ i ∈ s, part (v i) (conj (φ i y) • f y) := by
  simp only [part,synth,sum_inner,map_sum,inner_smul_left,inner_smul_right]

omit [CompleteSpace E] in
theorem part_int (hf : Integrable f μ) (w : E) : Integrable (fun y => part w (f y)) μ :=
  (Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)).integrable_comp hf

theorem part_integral (hf : Integrable f μ) (w : E) :
    (∫ y, part w (f y) ∂μ) = part w (∫ y, f y ∂μ) :=
  (Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)).integral_comp_comm hf

include S

omit [CompleteSpace E] in
theorem System.part_int (hf : Integrable f μ) :
    Integrable (fun y => part (synth s φ v y) (f y)) μ := by
  simp_rw [part_synth]
  exact integrable_finsetSum _ fun i _ => Bessel.part_int (S.product hf i) _

theorem System.integral_part (hf : Integrable f μ) :
    (∫ y, part (synth s φ v y) (f y) ∂μ) =
      ∑ i ∈ s, part (v i) (coeff μ (φ i) f) := by
  simp_rw [part_synth]
  rw [integral_finsetSum _ (fun i _ => Bessel.part_int (S.product hf i) _)]
  exact sum_congr rfl fun i _ => part_integral (S.product hf i) _

variable [IsFiniteMeasure μ]

theorem System.energy :
    (∫ y, ‖synth s φ v y‖^2 ∂μ) = c * ∑ i ∈ s, ‖v i‖^2 := by
  have hh := S.integral_part s v (S.synth_int s v)
  unfold part at hh
  simp_rw [inner_self_eq_norm_sq] at hh
  rw [hh,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [S.coeff_synth s v hi,inner_smul_right,RCLike.re_to_complex,
    Complex.re_ofReal_mul,← RCLike.re_to_complex,inner_self_eq_norm_sq]


end Bessel
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
