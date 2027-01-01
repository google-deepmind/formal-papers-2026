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

public import Papers.quantum_learning_and_measurement.ReceiverSkyIncoming

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Information delivered by the two tagged crossing records relative to one orbital bit
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Tidal.Flow

/-- `bitYield` is given by `bitInfo (Z true) (Z false) / bitInfo (symbol 1 true) (symbol 1
false)`. -/
def bitYield (Z : Bool → Pointer → ℝ) :=
  bitInfo (Z true) (Z false) / bitInfo (symbol 1 true) (symbol 1 false)

/-- `fitPrior` is given by `t * Z true j + (1-t) * Z false j`. -/
def fitPrior (Z : Bool → Pointer → ℝ) (t : ℝ) (j : Pointer) :=
  t * Z true j + (1-t) * Z false j

/-- `priorYield` is given by `fisher (fitPrior Z) t / fisher (fitPrior (symbol 1)) t`. -/
def priorYield (Z : Bool → Pointer → ℝ) (t : ℝ) :=
  fisher (fitPrior Z) t / fisher (fitPrior (symbol 1)) t

lemma symbol_yields {z t : ℝ} (hz : 0 < z) (ht : 0 < t) (hu : t < 1) :
    bitYield (symbol z) = z ∧ priorYield (symbol z) t = z :=
  ⟨measured_bit_fraction hz,relative_fisher hz ht hu⟩

theorem orbit_shares {b r t : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ)
    (ht : 0 < t) (hu : t < 1) :
    let S := events last p r b
    let w := exclusiveRate last p r
    let v := arrivals last p r
    bitYield (eventRecord r S false) = w ∧ priorYield (eventRecord r S false) t = w ∧
    bitYield (eventRecord r S true) = w/v ∧ priorYield (eventRecord r S true) t = w/v ∧
    Offered w ∧ Incoming (w/v) := by
  intro S w v
  have hw : Offered w := unique_range last p hr
  have hv : 6208/10^74 < v-1/4 ∧ v-1/4 < 38431/10^73 := count_bounds last p hr
  obtain ⟨a,c,_,h⟩ := share_intervals hw hv
  have he := symbol_yields a ht hu
  have hf := symbol_yields (div_pos a (a.trans c)) ht hu
  unfold S
  rw [orbit_record hb hr last p false,orbit_record hb hr last p true]
  exact ⟨he.1,he.2,hf.1,hf.2,hw,h⟩

theorem orbit_percentages {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ) :
    let Z := eventRecord r (events last p r b)
    64615/10^38 < 100*bitYield (Z false) ∧ 100*bitYield (Z false) < 48337/10^37 ∧
    25845/10^37 < 100*bitYield (Z true) ∧ 100*bitYield (Z true) < 19335/10^36 := by
  have aux {w z : ℝ} (hw : Offered w) (hz : Incoming z) :
      64615/10^38 < 100*w ∧ 100*w < 48337/10^37 ∧
      25845/10^37 < 100*z ∧ 100*z < 19335/10^36 := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hw.1,hw.2,hz.1,hz.2]
  obtain ⟨a,_,c,_,hw,hz⟩ :=
    orbit_shares hb hr last p (by norm_num : (0:ℝ)<1/2) (by norm_num)
  intro Z
  unfold Z
  rw [a,c]
  exact aux hw hz
end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
