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

public import Papers.quantum_learning_and_measurement.LearnBridgeWeakEscape

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Unit point masses. Spectral support bounded by one has a uniform tail.
Allowing the line to range over all real frequencies destroys that property. -/

open MeasureTheory

noncomputable section
namespace QuantumLearning.PaperWitness.SpectralMass

open Stationary Calibration


/-- `line` in the companion construction. -/
def line (r : ℝ) : Spectrum Unit 1 where
  ν := Measure.dirac r
  finite := inferInstance
  mass := by simp [Measure.real]
  vector _ _ := EuclideanSpace.single () 1
  strong _ := stronglyMeasurable_const
  normalized := Filter.Eventually.of_forall fun _ => by simp

theorem unit_mass (r : ℝ) : (line r).ν.real Set.univ = 1 := by
  simp [line,Measure.real]

/-- `bounded` is given by `line x.val`. -/
def bounded (x : Set.Icc (-1 : ℝ) 1) := line x.val

theorem tail : Escape bounded 1 := by
  intro ε he
  refine ⟨3,by norm_num,?_⟩
  intro x w hw
  have hx : x.val ∉ Set.Icc (w-1) (w+1) := by
    intro h
    obtain ⟨a,b⟩ := x.property
    obtain ⟨c,d⟩ := h
    rcases le_abs.mp hw with hw | hw <;> linarith
  simp [bounded,line,Measure.real,Measure.dirac_apply' _ measurableSet_Icc,hx,he.le]

theorem finite_calibration :
    UniformCalibration (Lab.experiments 1 bounded) (Lab.distance 1 bounded) := by
  have : Nonempty (Set.Icc (-1:ℝ) 1) := ⟨⟨0,by norm_num⟩⟩
  exact (Stationary.Subsequence.escape bounded zero_lt_one zero_lt_one).mpr tail

theorem escapes : ¬ Escape line 1 := by
  intro ht
  obtain ⟨K,hK,h⟩ := ht (1/2) (by norm_num)
  have hx : K ∈ Set.Icc (K-1) (K+1) := ⟨by linarith,by linarith⟩
  have bad := h K K (le_abs_self _)
  norm_num [line,Measure.real,Measure.dirac_apply' _ measurableSet_Icc,hx] at bad

theorem impossible :
    ¬ UniformCalibration (Lab.experiments 1 line) (Lab.distance 1 line) :=
  fun hc => escapes ((Stationary.Subsequence.escape line zero_lt_one zero_lt_one).mp hc)


end QuantumLearning.PaperWitness.SpectralMass
end

end Papers.quantum_learning_and_measurement
