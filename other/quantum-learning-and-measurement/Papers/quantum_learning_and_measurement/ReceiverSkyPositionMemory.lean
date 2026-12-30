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

public import Papers.quantum_learning_and_measurement.ReceiverSkyRepresentatives

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Lower bound for encoders that see the entire initial separation
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open MeasureTheory QuantumLearning.Tidal.Flow

variable {V H A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype A]

/-- A single instrument reads the stored quantum state. The encoder can depend
on the original separation vector, including both orientation and magnitude. -/
def positionLaw (u : ℂ → A → V) (M : Instrument V H Pointer) (z : ℂ) (j : Pointer) :=
  ∑ a, ‖M.op j (u z a)‖^2

lemma position_law {u : ℂ → A → V} (hn : ∀ z, ∑ k, ‖u z k‖ ^ 2 = 1)
    (M : Instrument V H Pointer) (z : ℂ) : Law (positionLaw u M z) :=
  decode_law (u:=fun _ => u z) (fun _ => hn z) M none

theorem full_position_memory [FiniteDimensional ℂ V]
    {b r : ℝ} (hb : smallKick b) (hr : 0 < r) (last p : ℝ)
    {u : ℂ → A → V} (hn : ∀ z, ∑ k, ‖u z k‖ ^ 2 = 1)
    {M : Instrument V H Pointer}
    (hi : ∀ j, IntegrableOn (fun z => positionLaw u M z j) (impact r))
    (he : ∀ i, readAverage r (events last p r b i) (positionLaw u M) =
      observableLabels r (events last p r b) i) :
    3 ≤ Module.finrank ℂ V := by
  obtain ⟨hp,hu,_,_⟩ := share_intervals (unique_range last p hr) (count_bounds last p hr)
  have hh := (record_distribution hb hr last p).2.2
  obtain ⟨z,_,hz⟩ := position_representatives (orbit_meas hb last p r)
    (event_mass hb hr last p) (unique_mass hb hr last p) hp hu
    (position_law hn M) hi (fun i => (he i).trans (congrFun hh i))
  have hit : decodeLaw (fun i => u (z i)) M = pointe :=
    funext fun i => only_symbol (position_law hn M (z i)) (hz i)
  choose v hv using nonzero_codewords hit
  have h := (separate_independent hv).fintype_card_le_finrank
  simpa [Pointer] using h

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
