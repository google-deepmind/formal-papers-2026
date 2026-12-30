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

public import Papers.quantum_learning_and_measurement.LearnBridgeOrderedDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Positive spectra in the trace reference measure
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

/-- Abbreviation for `EuclideanSpace ℂ ι`. -/
abbrev Fiber (ι : Type) := EuclideanSpace ℂ ι

/-- Fields of `Spectrum` for positive spectra in the trace reference measure: `ν`, `finite`,
`mass`, `vector`, `strong`, `normalized`. -/
structure Spectrum (ι : Type) [Fintype ι] (M : ℝ) where
  /-- `Spectrum.ν` has type `Measure ℝ`. -/
  ν : Measure ℝ
  /-- `Spectrum.finite` has type `IsFiniteMeasure ν`. -/
  finite : IsFiniteMeasure ν
  /-- `Spectrum.mass` has type `ν.real Set.univ ≤ M`. -/
  mass : ν.real Set.univ ≤ M
  /-- `Spectrum.vector` has type `ι → ℝ → Fiber ι`. -/
  vector : ι → ℝ → Fiber ι
  /-- `Spectrum.strong` has type `∀ i, StronglyMeasurable (vector i)`. -/
  strong : ∀ i, StronglyMeasurable (vector i)
  /-- `Spectrum.normalized` has type `∀ᵐ w ∂ν, ∑ i, ‖vector i w‖^2 = 1`. -/
  normalized : ∀ᵐ w ∂ν, ∑ i, ‖vector i w‖^2 = 1

attribute [instance] Spectrum.finite

namespace Spectrum

variable (P : Spectrum ι M)

include P in
theorem nonneg : 0 ≤ M := measureReal_nonneg.trans P.mass

theorem vector_le (i : ι) : ∀ᵐ w ∂P.ν, ‖P.vector i w‖ ≤ 1 := by
  filter_upwards [P.normalized] with w hw
  have hh := (single_le_sum (f := fun i => ‖P.vector i w‖^2)
    (fun i _ => sq_nonneg _) (mem_univ i)).trans_eq hw
  nlinarith

/-- `entry` is given by `inner ℂ (P.vector i w) (P.vector j w)`. -/
def entry (i j : ι) (w : ℝ) := inner ℂ (P.vector i w) (P.vector j w)

theorem entry_strong (i j : ι) : StronglyMeasurable (P.entry i j) :=
  (P.strong i).inner (P.strong j)

theorem entry_le (i j : ι) : ∀ᵐ w ∂P.ν, ‖P.entry i j w‖ ≤ 1 := by
  filter_upwards [P.vector_le i,P.vector_le j] with w hi hj
  exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hi).trans hj)

theorem entry_int (i j : ι) : Integrable (P.entry i j) P.ν :=
  (integrable_const _).mono' (P.entry_strong i j).aestronglyMeasurable (P.entry_le i j)

/-- `kernel` is given by `∫ w, wave (-w) t * P.entry i j w ∂P.ν`. -/
def kernel (i j : ι) (t : ℝ) := ∫ w, wave (-w) t * P.entry i j w ∂P.ν

theorem kernel_continuous (i j : ι) : Continuous (P.kernel i j) := by
  unfold kernel
  refine continuous_of_dominated (bound := fun w => ‖P.entry i j w‖)
    (fun t => ?_) (fun t => ?_) (P.entry_int i j).norm
    (Eventually.of_forall fun w => ((wave_continuous (-w)).mul continuous_const))
  · exact ((show Continuous (fun w => wave (-w) t) by unfold wave; fun_prop).stronglyMeasurable.mul
      (P.entry_strong i j)).aestronglyMeasurable
  exact Eventually.of_forall fun w => by rw [norm_mul,wave_norm,one_mul]

theorem kernel_bound (i j : ι) (t : ℝ) : ‖P.kernel i j t‖ ≤ M := by
  refine (norm_integral_le_of_norm_le (f := fun w => wave (-w) t * P.entry i j w)
    (integrable_const (1:ℝ) (μ := P.ν)) ?_).trans ?_
  · filter_upwards [P.entry_le i j] with w hw
    rw [norm_mul,wave_norm,one_mul]
    exact hw
  simpa only [integral_const,smul_eq_mul,mul_one] using P.mass


end Spectrum
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
