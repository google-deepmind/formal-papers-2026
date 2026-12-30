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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionTest

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The exact minimax discrimination threshold for the two translated families
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real


/-- `binary` is given by `if i then (1+u)/2 else (1-u)/2`. -/
def binary (u : ℝ) (i : Bool) := if i then (1+u)/2 else (1-u)/2

theorem binary_law {u : ℝ} (ha : -1 ≤ u) (hb : u ≤ 1) : Law (binary u) := by
  constructor
  · intro i
    cases i <;> simp only [binary,Bool.false_eq_true,ite_false,ite_true] <;> linarith
  · rw [Fintype.sum_bool]
    simp only [binary,Bool.false_eq_true,ite_false,ite_true]
    ring

theorem exact_pair {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ π / 2) :
    Valid (binary (-Real.sin t),binary (Real.sin t)) ∧
    Real.cos t = affinity (binary (-Real.sin t)) (binary (Real.sin t)) := by
  have hl := Real.neg_one_le_sin t
  have hr := Real.sin_le_one t
  have hp := binary_law (u := -Real.sin t) (by linarith) (by linarith)
  have hq := binary_law hl hr
  refine ⟨⟨hp,hq⟩,?_⟩
  have h := bool_identity hp hq
  have hx : (binary (Real.sin t) true-binary (-Real.sin t) true) = Real.sin t := by
    simp [binary]
    ring
  have hy : (Real.sqrt (binary (-Real.sin t) true)*Real.sqrt (binary (-Real.sin t) false) -
      Real.sqrt (binary (Real.sin t) true)*Real.sqrt (binary (Real.sin t) false)) = 0 := by
    simp [binary,sub_eq_add_neg,mul_comm]
  rw [hx,hy] at h
  have hc := Real.cos_nonneg_of_mem_Icc
    (show t ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [Real.pi_pos],hu⟩)
  apply (sq_eq_sq₀ hc (affinity_nonneg _ _)).mp
  linarith only [h,Real.sin_sq_add_cos_sq t]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `guarantees` is given by `∀ x ∈ N, b ≤ R.law (x+e) true-R.law x true`. -/
def guarantees (R : Sensor E Bool) (e : E) (N : Submodule ℝ E) (b : ℝ) :=
  ∀ x ∈ N, b ≤ R.law (x+e) true-R.law x true

theorem discrimination (e : E) (N : Submodule ℝ E) (b : ℝ) :
    (∃ R : Sensor E Bool, guarantees R e N b) ↔ b ≤ Real.sin (separation e N) := by
  obtain ⟨L,hL,he⟩ := choose_phase e N
  obtain ⟨hl,hu⟩ := angle_range e N
  change (∃ R : Sensor E Bool, meets R e N (asks b)) ↔ _
  rw [(alternatives L hL he (asks_convex _) (asks_closed _)).1]
  constructor
  · rintro ⟨p,hp,hv,ha⟩
    exact le_trans hp (contrast hv.1 hv.2 hl hu ha)
  · intro h
    obtain ⟨hv,ha⟩ := exact_pair hl hu
    refine ⟨_,?_,hv,ha.le⟩
    change b ≤ binary (Real.sin (separation e N)) true - binary (-Real.sin (separation e N)) true
    simp only [binary,ite_true]
    linarith only [h]

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
