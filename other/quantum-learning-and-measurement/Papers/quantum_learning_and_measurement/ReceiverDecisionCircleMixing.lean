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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionCircleSettings

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Randomizing a sensor setting before the first pulse
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

open QuantumLearning.Receiver.Grain

variable {A : Type*} [Fintype A] {w : ℝ}

/-- `combine` is given by `fun i => w*p i+(1-w)*q i`. -/
def combine (w : ℝ) (p q : A → ℝ) := fun i => w*p i+(1-w)*q i

theorem combined_law (hw : w ∈ Icc (0 : ℝ) 1) {p q : A → ℝ} (hp : Law p) (hq : Law q) :
    Law (combine w p q) := by
  refine ⟨fun i => add_nonneg (mul_nonneg hw.1 (hp.1 i))
    (mul_nonneg (sub_nonneg.mpr hw.2) (hq.1 i)),?_⟩
  simp only [combine,Finset.sum_add_distrib,← Finset.mul_sum,hp.2,hq.2]
  ring

theorem share_root (hw : w ∈ Icc (0 : ℝ) 1) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    w * (Real.sqrt a*Real.sqrt b) + (1-w) * (Real.sqrt c*Real.sqrt d) ≤
    Real.sqrt (w*a+(1-w)*c) * Real.sqrt (w*b+(1-w)*d) := by
  let f := fun i : Bool => if i then w*a else (1-w)*c
  let g := fun i : Bool => if i then w*b else (1-w)*d
  have he := sub_nonneg.mpr hw.2
  have hf (i : Bool) : 0 ≤ f i := by
    unfold f
    split
    · exact mul_nonneg hw.1 ha
    · exact mul_nonneg he hc
  have hg (i : Bool) : 0 ≤ g i := by
    unfold g
    split
    · exact mul_nonneg hw.1 hb
    · exact mul_nonneg he hd
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ hf hg
  simp only [Fintype.sum_bool,f,g,ite_true,Bool.false_eq_true,ite_false,Real.sqrt_mul hw.1,
    Real.sqrt_mul he,mul_mul_mul_comm (Real.sqrt w) _ (Real.sqrt w),
    mul_mul_mul_comm (Real.sqrt (1-w)) _ (Real.sqrt (1-w)),Real.mul_self_sqrt hw.1,
    Real.mul_self_sqrt he] at h
  exact h

theorem combine_affinity (hw : w ∈ Icc (0 : ℝ) 1) {p q r s : A → ℝ}
    (hp : Law p) (hq : Law q) (hr : Law r) (hs : Law s) :
    w*affinity p q + (1-w)*affinity r s ≤ affinity (combine w p r) (combine w q s) := by
  simp only [affinity,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => share_root hw (hp.1 i) (hq.1 i) (hr.1 i) (hs.1 i)

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
