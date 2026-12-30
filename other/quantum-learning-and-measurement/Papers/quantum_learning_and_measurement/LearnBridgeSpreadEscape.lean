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

public import Papers.quantum_learning_and_measurement.LearnBridgeSpread

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Spreading spectra remain learnable while unit atoms fail the criterion
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology
noncomputable section
namespace QuantumLearning.Stationary
namespace Examples
open Calibration Spectrum Lab
variable {n : ℕ} {G r w : ℝ}

theorem spread_leaves (K : ℝ) :
    ∀ᶠ n in atTop, (spread n).ν.real (Set.Icc (-K) K) = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop K)] with n hn
  have he : Set.Icc (-K) K ∩ packet n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨⟨_,h₁⟩,⟨h₂,_⟩⟩ := hw
    linarith
  rw [spread_apply,he,measureReal_empty,zero_div]

theorem spread_escape (hr : 0 < r) : Escape spread r := by
  intro ε he
  refine ⟨2*(2*r/ε)+r,by positivity,?_⟩
  intro n w hw
  by_cases hn : 2*r/ε ≤ (n:ℝ)+1
  · exact (spread_band n w hr).trans
      ((div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
        (by linarith only [(div_le_iff₀ he).mp hn]))
  have hh : Set.Icc (w-r) (w+r) ∩ packet n = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hu
    rcases le_abs.mp hw with h | h <;> linarith
  rw [spread_apply,hh,measureReal_empty,zero_div]
  exact he.le

theorem point_band (n : ℕ) (hr : 0 < r) :
    (point n).ν.real (Set.Icc ((n:ℝ)+1-r) (n+1+r)) = 1 := by
  change (Measure.dirac (n+1:ℝ)).real _ = _
  rw [Measure.real,Measure.dirac_apply_of_mem (by constructor <;> linarith),ENNReal.toReal_one]

theorem point_failure (hr : 0 < r) : ¬ Escape point r := by
  intro h
  obtain ⟨K,_,hh⟩ := h (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt K
  have ht := hh n (n+1 : ℝ) (by rw [abs_of_pos (by positivity)]; linarith)
  rw [point_band n hr] at ht
  norm_num at ht

theorem contrast (hg : 0 < G) :
    UniformCalibration (experiments G spread) (distance G spread) ∧
    ¬UniformCalibration (experiments G point) (distance G point) :=
  ⟨(Lab.escape spread hg zero_lt_one).mpr (spread_escape zero_lt_one),
    fun h => point_failure zero_lt_one ((Lab.escape point hg zero_lt_one).mp h)⟩


end Examples
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
