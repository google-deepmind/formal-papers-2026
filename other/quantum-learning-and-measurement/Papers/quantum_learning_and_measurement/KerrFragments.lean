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

public import Papers.quantum_learning_and_measurement.KerrMerge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two opposite normal impulses with exact four-momentum conservation
-/

noncomputable section
namespace QuantumLearning.Tidal.Flow

open Set Filter Topology

/-- `beta` is given by `1/10^6`. -/
def beta : ℝ := 1/10^6
/-- `boost` is given by `1 / Real.sqrt (1-b^2)`. -/
def boost (b : ℝ) := 1 / Real.sqrt (1-b^2)
/-- `pushed` is given by `⟨merged.e,merged.l,merged.p,b⟩`. -/
def pushed (b : ℝ) : Momentum := ⟨merged.e,merged.l,merged.p,b⟩
/-- `daughter` is given by `times (boost b) (pushed b)`. -/
def daughter (b : ℝ) := times (boost b) (pushed b)
/-- `mass` is given by `m*invariant / boost b`. -/
def mass (m b : ℝ) := m*invariant / boost b

variable {b : ℝ}

theorem boost_props (h : b ^ 2 < 1) : 0 < boost b ∧ boost b ^ 2 = 1/(1-b^2) := by
  have hp := sub_pos.mpr h
  unfold boost
  exact ⟨by positivity,by rw [div_pow,one_pow,Real.sq_sqrt hp.le]⟩

theorem boost_neg (b : ℝ) : boost (-b) = boost b := by simp [boost]

theorem pushed_norm (b : ℝ) : normSq (pushed b) = -1+b^2 := by
  have h := falls_merged.shell
  unfold normSq at h
  rw [constants_merged.2.2.1] at h
  simp only [normSq,pushed]
  linarith only [h]

theorem daughter_state (h : b ^ 2 < 1) : Falls (daughter b) := by
  have ⟨hp,he⟩ := boost_props h
  unfold daughter
  refine ⟨?_,?_,?_⟩
  · rw [scale_sq,pushed_norm,he]
    field_simp [sub_pos.mpr h]
    ring
  · rw [(scale_sign _ _).2]
    exact mul_pos hp falls_merged.future
  · rw [(scale_sign _ _).1]
    exact mul_neg_of_pos_of_neg hp falls_merged.inwards

theorem counts_mass {m : ℝ} (hm : 0 < m) (h : b ^ 2 < 1) :
    0 < mass m b ∧ mass m (-b) = mass m b := by
  have hi : 0 < invariant := zero_lt_one.trans invariant_pos
  have hp := (boost_props h).1
  unfold mass
  rw [boost_neg]
  exact ⟨by positivity,rfl⟩

theorem conserve (m : ℝ) (h : b ^ 2 < 1) :
    plus (times (mass m b) (daughter b)) (times (mass m (-b)) (daughter (-b))) =
    plus (times m (source 6)) (times m (source (-6))) := by
  have hp := (boost_props h).1
  have hi : 0 < invariant := zero_lt_one.trans invariant_pos
  ext <;> simp only [mass,daughter,pushed,times,merged,plus,total,boost_neg,source] <;>
    field_simp <;> ring

end QuantumLearning.Tidal.Flow


end

end Papers.quantum_learning_and_measurement
