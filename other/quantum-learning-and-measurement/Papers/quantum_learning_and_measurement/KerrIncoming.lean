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

public import Papers.quantum_learning_and_measurement.KerrRoundTrip
public import Papers.quantum_learning_and_measurement.KerrCovector

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Both ballistic controls start with precisely the colliding momenta
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- `rootRad` is given by `Real.sqrt (radial spin 1 l 0 start)`. -/
def rootRad (l : ℝ) := Real.sqrt (radial spin 1 l 0 start)
/-- `source` is given by `⟨1,l,-rootRad l / delta,0⟩`. -/
def source (l : ℝ) : Momentum := ⟨1,l,-rootRad l / delta,0⟩

/-- Time orientation is checked at the common event outside the ergoregion. -/
structure Falls (u : Momentum) : Prop where
  /-- `Falls.shell` has type `normSq u = -1`. -/
  shell : normSq u = -1
  /-- `Falls.future` has type `0 < futureTime u`. -/
  future : 0 < futureTime u
  /-- `Falls.inwards` has type `radialSpeed u < 0`. -/
  inwards : radialSpeed u < 0

variable {l : ℝ}

theorem root_sq (h : incoming l) : rootRad l ^ 2 = radial spin 1 l 0 start :=
  Real.sq_sqrt (exterior_allowed h (roots_order h).2.2.2).le

theorem root_pos (h : incoming l) : 0 < rootRad l :=
  Real.sqrt_pos.mpr (exterior_allowed h (roots_order h).2.2.2)

theorem radial_start (l : ℝ) : radialSpeed (source l) = -rootRad l / start^2 := by
  have hd := metric_gaps.1
  simp only [radialSpeed,source]
  field_simp

theorem incoming_state (h : incoming l) : Falls (source l) := by
  have hd := metric_gaps.1
  refine ⟨(shell_iff _).mpr ?_,?_,?_⟩
  · simp only [source,carter,mul_zero,show (0:ℝ)^2=0 by norm_num]
    rw [← root_sq h]
    field_simp
  · rcases h with rfl|rfl <;> norm_num [futureTime,source,delta,start,spin]
  · rw [radial_start]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (root_pos h)) (by norm_num [start])

theorem same_momentum (h : incoming l) :
    pathAt l 0 = start ∧ rateAt l 0 = radialSpeed (source l) := by
  obtain ⟨a,b,c,_,_,d,_⟩ := returns h
  have eq := (paths h (left_mem_Icc.mpr (a.trans b).le)).2.1
  rw [c,← root_sq h] at eq
  have p := root_pos h
  refine ⟨c,?_⟩
  rw [radial_start,eq_div_iff (by norm_num [start])]
  have hs : rateAt l 0 * start^2 < 0 :=
    mul_neg_of_neg_of_pos d (by norm_num [start])
  have ht : (rateAt l 0 * start^2)^2 = rootRad l ^ 2 := by
    rw [mul_pow,mul_comm,eq]
  nlinarith [sq_nonneg (rateAt l 0 * start^2 + rootRad l)]

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
