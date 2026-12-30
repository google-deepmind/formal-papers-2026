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

public import Papers.quantum_learning_and_measurement.ReceiverSkyReadout

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A left inverse for two tagged conditional probabilities
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `record` is given by `fun i => prob balanced (if i then first φ else second φ) true`. -/
def record (φ : ℝ) : Bool → ℝ :=
  fun i => prob balanced (if i then first φ else second φ) true

/-- `undo` is given by `Real.arcsin (2*x-1)/2`. -/
def undo (x : ℝ) : ℝ := Real.arcsin (2*x-1)/2
/-- `sine` is given by `undo (r true)/(-(oddMoment*major))`. -/
def sine (r : Bool → ℝ) := undo (r true)/(-(oddMoment*major))
/-- `cosine` is given by `undo (r false)/(-(oddMoment*minor))`. -/
def cosine (r : Bool → ℝ) := undo (r false)/(-(oddMoment*minor))

theorem action_positive : 0 < oddMoment := lt_of_lt_of_le (by norm_num) sine_range.1

theorem axis_small (φ : ℝ) : |first φ| ≤ 1/10^32 ∧ |second φ| ≤ 1/10^32 := by
  have ha := action_positive
  have hx := axis_positive.1
  have hy := axis_positive.2
  have h (a x : ℝ) (hp : 0 < a) (hu : a ≤ 2) (hb : |x| ≤ 1) :
      |-(oddMoment*a)*x| ≤ 1/10^32 := by
    rw [abs_mul,abs_neg,abs_of_pos (mul_pos ha hp)]
    exact ((mul_le_mul_of_nonneg_left hb (mul_pos ha hp).le).trans_eq (mul_one _)).trans
      ((mul_le_mul sine_range.2 hu hp.le (by norm_num)).trans (by norm_num))
  exact ⟨h _ _ hx (axis_limits.2.1.trans (by norm_num)) (Real.abs_sin_le_one _),
    h _ _ hy (axis_limits.2.2.2.trans (by norm_num)) (Real.abs_cos_le_one _)⟩

lemma undo_mass {x : ℝ} (hx : |x| ≤ 1 / 10 ^ 32) : undo (prob balanced x true) = x := by
  obtain ⟨hl,hh⟩ := abs_le.mp hx
  rw [undo,(balanced_mass x).1,show 2*((1+Real.sin (2*x))/2)-1=Real.sin (2*x) by ring,
    Real.arcsin_sin (by linarith only [Real.pi_gt_three,hl]) (by linarith only [Real.pi_gt_three,
        hh])]
  ring

theorem recover (φ : ℝ) :
    sine (record φ) = Real.sin φ ∧ cosine (record φ) = Real.cos φ := by
  constructor
  · change undo (prob balanced (first φ) true)/(-(oddMoment*major)) = _
    rw [undo_mass (axis_small φ).1,first,mul_div_cancel_left₀ _
      (neg_ne_zero.mpr (mul_pos action_positive axis_positive.1).ne')]
  change undo (prob balanced (second φ) true)/(-(oddMoment*minor)) = _
  rw [undo_mass (axis_small φ).2,second,mul_div_cancel_left₀ _
    (neg_ne_zero.mpr (mul_pos action_positive axis_positive.2).ne')]

theorem tagged_physical {u : ℂ} (hu : ‖u‖ ≤ 1) (he : u ^ 2 = Complex.I)
    {x : Tape Times} (hx : x ∈ constantSky) (last p : ℝ) :
    let A := signedReading (norm_one (α:=ℂ)).le
    let B := signedReading hu
    (fun i : Bool => (if i then A else B).law (x+received last p) true) =
      record (middle (last-100000) p) := by
  intro A B
  rw [received_eq]
  have h := physical_pair hu he hx (middle (last-100000) p)
  funext i
  cases i
  · exact congrFun h.2 true
  exact congrFun h.1 true

end QuantumLearning.Receiver.Decision.Sky


end

end Papers.quantum_learning_and_measurement
