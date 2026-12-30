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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSchedule
public import Papers.quantum_learning_and_measurement.ReceiverDecisionKeptLottery

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Changing only the readout when the sign is unknown
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

theorem one_schedule (N : Submodule ℝ (Tape Index)) :
    ∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N,
      (observe hu M).law x false = (1+Real.sin (separation earth N))/2 ∧
      (observe hu M).law (x+earth) true = (1+Real.sin (separation earth N))/2 ∧
      (observe hu dark).law x true = 0 ∧
      (observe hu dark).law (x+earth) true = Real.sin (separation earth N)^2 ∧
      (observe hu dark).law (x-earth) true = Real.sin (separation earth N)^2 := by
  obtain ⟨L,hN,he⟩ := choose_phase earth N
  obtain ⟨u,hu,hq⟩ := decompose_phase L
  obtain ⟨hl,hr⟩ := angle_range earth N
  obtain ⟨hv,ha⟩ := exact_pair hl hr
  obtain ⟨M,hm⟩ := achieve L hN he _ hv ha.le
  have eq : (observe hu M).law = (coherent L M).law := by
    rw [observe_law]
    funext x
    change outcome (implement M) (rotated (phaseSum u x)) = prob M (L.eval x)
    rw [implemented,hq]
  refine ⟨u,hu,M,fun x hx => ?_⟩
  rw [eq,show (coherent L M).law x = _ from congrArg Prod.fst (hm x hx),
    show (coherent L M).law (x+earth) = _ from congrArg Prod.snd (hm x hx),
    observe_law]
  simp [binary,dark_reading,← hq,sub_eq_add_neg,hN x hx,he]

theorem optimal_both (N : Submodule ℝ (Tape Index)) :
    ∃ (u : Index → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
      ∀ x ∈ N, averageSuccess (observe hu M) earth x = (1+Real.sin (separation earth N))/2 ∧
        eitherSign (observe hu dark) earth x = signOdds earth N ∧
        randomSign (observe hu dark) earth x = signOdds earth N ∧
        (observe hu dark).law x true = 0 := by
  obtain ⟨u,hu,M,h⟩ := one_schedule N
  refine ⟨u,hu,M,fun x hx => ?_⟩
  obtain ⟨h0,h1,hd,hp,hm⟩ := h x hx
  have htotal := ((observe hu dark).normalized x).2
  rw [Fintype.sum_bool,hd,zero_add] at htotal
  simp only [eitherSign,randomSign,averageSuccess,h0,h1,htotal,← sub_eq_add_neg,hp,hm,
    min_self,signOdds,hd]
  constructor
  · ring
  exact ⟨True.intro,by ring,True.intro⟩

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
