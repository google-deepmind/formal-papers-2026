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

public import Papers.quantum_learning_and_measurement.ReceiverSkyRegionSplit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Exact replay selects three initial positions with perfectly distinguishable readouts
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory

variable {r v w : ℝ} {U : Bool → Set ℂ} {q : ℂ → Pointer → ℝ}

theorem position_representatives
    (hs : ∀ i, MeasurableSet (U i) ∧ U i ⊆ impact r)
    (hv : ∀ i, Grain.fraction r (U i) = v) (hw : ∀ i, Grain.fraction r (U i \ U (!i)) = w)
    (hp : 0 < w) (hu : w < v) (hq : ∀ z, Law (q z))
    (hi : ∀ j, IntegrableOn (fun z => q z j) (impact r))
    (he : ∀ i, readAverage r (U i) q = symbol (w / v) i) :
    ∃ z : Pointer → ℂ, (∀ i, z i ∈ part U i) ∧ ∀ i j, j ≠ i → q (z i) j = 0 := by
  let k := fun t => readAverage r (part U t) q
  have hint (i j) : IntegrableOn (fun z => q z j) (part U i) :=
    (hi j).mono_set (part_good hs hv hw hp hu i).2.1
  have hl : ∀ i, Law (k i) := fun i =>
    average_law (part_good hs hv hw hp hu i).2.2 hq (hint i)
  have ha : replay (symbol (w/v)) k := by
    intro i j
    exact (averaged_readout hs hv hw hp hu hi i j).trans (congrFun (he i) j)
  have hv' : 0 < v := hp.trans hu
  have hid := replay_identity hl ha (div_pos hp hv') ((div_lt_one hv').mpr hu)
  have hwit (i : Pointer) : ∃ z ∈ part U i, ∀ j : Pointer, j ≠ i → q z j = 0 := by
    obtain ⟨hm,_,ha⟩ := part_good hs hv hw hp hu i
    exact average_witness hm ha hq (hint i) (congrFun hid i)
  choose z hz hez using hwit
  exact ⟨z,hz,hez⟩

lemma only_symbol {f : Pointer → ℝ} {i : Pointer} (hf : Law f)
    (h : ∀ j, j ≠ i → f j = 0) : f = pointe i := by
  have ha := hf.2
  rw [Finset.sum_eq_single i (fun j _ hj => h j hj) (by simp)] at ha
  funext j
  by_cases e : j = i
  · subst j
    simpa [pointe] using ha
  simpa [pointe,Ne.symm e] using h j e

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
