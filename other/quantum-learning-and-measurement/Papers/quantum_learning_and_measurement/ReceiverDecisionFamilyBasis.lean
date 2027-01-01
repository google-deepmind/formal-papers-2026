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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionFamilyNecessary

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A projection with constant null probability and a lower bound throughout an interval
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Family

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `rotate` in A projection with constant null probability and a lower bound throughout an
interval. -/
def rotate (a : ℝ) : Readout Bool where
  a i := if i then Real.sin a else Real.cos a
  b i := if i then Real.cos a else -Real.sin a
  c _ := 0
  d _ := 0
  complete x y := by
    rw [Fintype.sum_bool]
    simp only [intensity,Bool.false_eq_true,ite_true,ite_false]
    linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq a

/-- `tilted` is given by `rotate (π/4-r/2)`. -/
def tilted (r : ℝ) := rotate (π/4-r/2)

theorem positive_probability (a t : ℝ) : prob (rotate a) t true = Real.sin (a+t)^2 := by
  simp [prob,rotate,intensity,Real.sin_add]

theorem null (r : ℝ) : prob (tilted r) 0 false = (1+Real.sin r)/2 := by
  have h := Real.cos_two_mul (π/4-r/2)
  rw [show 2*(π/4-r/2)=π/2-r by ring,Real.cos_pi_div_two_sub] at h
  simp [tilted,prob,rotate,intensity]
  linarith only [h]

theorem rise {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    Real.sin a^2 ≤ Real.sin b^2 := by
  have h := Real.strictMonoOn_sin.monotoneOn
    (show a ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],hab.trans hb⟩)
    (show b ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],hb⟩) hab
  exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi ha
    (by linarith only [hab,hb,Real.pi_pos])) h _

theorem window {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (hu : t ≤ π - a) :
    Real.sin a^2 ≤ Real.sin t^2 := by
  rcases le_or_gt t (π/2) with h|h
  · exact rise ha ht h
  · rw [← Real.sin_pi_sub t]
    exact rise ha (by linarith only [hu]) (by linarith only [h])

theorem hit {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (hu : t ≤ π / 2) :
    (1+Real.sin r)/2 ≤ prob (tilted r) t true := by
  rw [tilted,positive_probability]
  have h := window (a:=π/4+r/2) (t:=π/4-r/2+t)
    (by linarith only [hr,Real.pi_pos]) (by linarith only [ht]) (by linarith only [hu])
  rw [show π/4+r/2 = π/2-(π/4-r/2) by ring,Real.sin_pi_div_two_sub] at h
  have he : Real.cos (π/4-r/2)^2 = (1+Real.sin r)/2 := by
    simpa [tilted,prob,rotate,intensity] using null r
  exact he.symm.le.trans h

end QuantumLearning.Receiver.Decision.Family


end

end Papers.quantum_learning_and_measurement
