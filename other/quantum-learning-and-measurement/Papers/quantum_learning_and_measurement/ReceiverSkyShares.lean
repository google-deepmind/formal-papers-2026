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

public import Papers.quantum_learning_and_measurement.ReceiverSkyPointer

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two information fractions, per input pair and conditional on infall
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

/-- `Offered` is given by `64615/10^40 < w ∧ w < 48337/10^39`. -/
def Offered (w : ℝ) :=
  64615/10^40 < w ∧ w < 48337/10^39
/-- `Incoming` is given by `25845/10^39 < z ∧ z < 19335/10^38`. -/
def Incoming (z : ℝ) :=
  25845/10^39 < z ∧ z < 19335/10^38

theorem share_intervals {w v : ℝ} (hw : Offered w)
    (hv : 6208 / 10 ^ 74 < v - 1 / 4 ∧ v - 1 / 4 < 38431 / 10 ^ 73) :
    0 < w ∧ w < v ∧ v < 1 ∧ Incoming (w/v) := by
  obtain ⟨hl,hu⟩ := hw
  have hp : 0 < v := by linarith only [hv.1]
  refine ⟨by linarith only [hl],by linarith only [hu,hv.1],
    by linarith only [hv.2],?_,?_⟩
  · rw [lt_div_iff₀ hp]
    linarith only [hl,hv.2]
  rw [div_lt_iff₀ hp]
  linarith only [hu,hv.1]

/-- `bitFraction` is given by `bitInfo (symbol w true) (symbol w false) / bitInfo (symbol 1 true)
(symbol 1 false)`. -/
def bitFraction (w : ℝ) := bitInfo (symbol w true) (symbol w false) /
    bitInfo (symbol 1 true) (symbol 1 false)

lemma measured_bit_fraction {w : ℝ} (hw : 0 < w) : bitFraction w = w := by
  rw [bitFraction,unique_bit hw,unique_bit one_pos,div_one]

/-- `qFraction` is given by `fisher (processBit (readKernel basis) w) t / fisher (processBit
(readKernel basis) 1) t`. -/
def qFraction (w t : ℝ) :=
  fisher (processBit (readKernel basis) w) t /
    fisher (processBit (readKernel basis) 1) t

theorem measured_q_fraction {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (hu : t < 1) :
    qFraction w t = w := by
  rw [qFraction,direct_read,direct_read,relative_fisher hw ht hu]

theorem information_shares {w v t : ℝ} (hw : Offered w)
    (hv : 6208 / 10 ^ 74 < v - 1 / 4 ∧ v - 1 / 4 < 38431 / 10 ^ 73)
    (ht : 0 < t) (hu : t < 1) :
    bitFraction w = w ∧ qFraction w t = w ∧
    bitFraction (w/v) = w/v ∧ qFraction (w/v) t = w/v ∧
    Offered (qFraction w t) ∧ Incoming (qFraction (w/v) t) := by
  obtain ⟨a,b,_,hc⟩ := share_intervals hw hv
  have h := div_pos a (a.trans b)
  rw [measured_bit_fraction a,measured_q_fraction a ht hu,measured_bit_fraction h,
    measured_q_fraction h ht hu]
  exact ⟨rfl,rfl,rfl,rfl,hw,hc⟩
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
