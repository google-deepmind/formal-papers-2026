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

public import Papers.quantum_learning_and_measurement.PaperAuditHeraldCost

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An unavoidable abstention rate for two queries
-/

noncomputable section
namespace QuantumLearning.GateTetra.Herald

open Set Filter Topology Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Kronecker
variable {F : Label → Mat Space} {R : Mat Space} {r t : ℝ}

lemma gap : threshold = b^2-c^2 := by unfold threshold; linarith [c_sq]

lemma residual : 1-threshold = 4*c^2 := by rw [gap]; linarith [c_sq]

lemma positive_b : 0 < b := by norm_num [b,a]


lemma supporting_line {B C x p e d : ℝ} (hb : 0 < B) (hs : 3 * C ^ 2 = 1 - B ^ 2)
    (he : p = 1 - d - e) (hx : 0 < x)
    (hc : 4 * B ≤ 4 * p / (4 * B * (x + 1) / (x + 4)) + 4 * e / (4 * B / (x + 4)) + 4 * d / B) :
    3*x*((4*B^2-1)/3-d) ≤ x*(x+4)*e + 12*C^2 := by
  have hm : 4*(x+1)*B^2 ≤ (x+4)*p + (x+4)*(x+1)*e + 4*d*(x+1) := by
    field_simp at hc
    linarith only [hc]
  rw [he] at hm
  linarith only [hm,hs]

/-- Every x > 0 gives one supporting line of the attainable region.
The bound is on the unconditional probability of a wrong answer. -/
theorem Trial.tangent (h : Trial F R) {x : ℝ} (hx : 0 < x) :
    3*x*(threshold-lost R) ≤ x*(x+4)*errors F R + 12*c^2 := by
  have hb := positive_b
  have hr : 0 < 4*b*(x+1)/(x+4) := by positivity
  have ht : 0 < 4*b/(x+4) := by positivity
  have hw : 4*b*(x+1)/(x+4) + 3*(4*b/(x+4)) = 4*b := by field_simp; ring
  have he : success F = 1-lost R-errors F R := by unfold errors; ring
  exact supporting_line hb c_sq he hx (h.cost hr ht hw)

lemma zero_limit {d m C e : ℝ} (he : e = 0)
    (h : ∀ x : ℝ, 0 < x → 3*x*(m-d) ≤ x*(x+4)*e + 12*C^2) : m ≤ d := by
  by_contra! hd
  have hy : 0 < m-d := sub_pos.mpr hd
  have h' := h ((4*C^2+1)/(m-d)) (by positivity)
  rw [mul_assoc,div_mul_cancel₀ _ hy.ne',he] at h'
  linarith only [h']

/-- Even if inconclusive answers are allowed and the effects are
asymmetric, at least this fraction of the uniform inputs must be rejected. -/
theorem Trial.no_error (h : Trial F R) (he : errors F R = 0) : threshold ≤ lost R := by
  exact zero_limit (C := c) he (fun _ hx => h.tangent hx)

theorem Trial.ceiling (h : Trial F R) (he : errors F R = 0) : success F ≤ 1-threshold := by
  have h' := h.no_error he
  unfold errors at he
  linarith only [h',he]

end QuantumLearning.GateTetra.Herald
end

end Papers.quantum_learning_and_measurement
