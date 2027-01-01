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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionEnlarge

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Intermediate measurements, conditioning and final instruments
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Confined

open Set Filter Topology
open scoped ComplexConjugate Real Topology

universe u
variable {A : Type*}
  {H F : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {Y J : Type u} [Fintype Y] [Fintype J] {f : A → H} {c : A → A → ℝ}

theorem History.record (r : History A f c) (M : Instrument H F Y) :
    History A (fun x => retain M (f x)) c := .move _ r

theorem History.feedback {u : A → Register Y H} (r : History A u c)
    (M : Y → H →ₗᵢ[ℂ] F) :
    History A (fun x => chooseControl M (u x)) c := .move _ r

theorem History.measure {B : Type u} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [CompleteSpace H] [CompleteSpace F] (r : History A f c)
    (K : Y → J → H →L[ℂ] F) (hk : complete K)
    (M : Y → Register J F →ₗᵢ[ℂ] B) :
    ∃ v : A → Register Y B, History A v c ∧
      ∀ x y, ‖v x y‖^2 = ∑ j, ‖K y j (f x)‖^2 := by
  refine ⟨_,(r.record (kraus K hk)).feedback M,fun x y => ?_⟩
  change ‖M y (stack (fun j => (K y j).toLinearMap) (f x))‖^2 = _
  rw [(M y).norm_map,stack_norm]
  rfl

variable [NormedAddCommGroup A] {Z : Type*} [Fintype Z]

/-- `readHistory` in intermediate measurements, conditioning and final instruments. -/
def readHistory (r : History A f (fun x y => ‖x - y‖)) (M : Instrument H F Z) :
    Sensor A Z where
  law x := outcome M (f x)
  normalized x := outcome_law M _ ((history_bound r).1 x)
  chord x y := (outcome_distance M (f x) (f y)).trans ((history_bound r).2 x y)

theorem records_condition [NormedSpace ℝ A] (r : History A f (fun x y => ‖x - y‖))
    (M : Instrument H F Z) {N : Submodule ℝ A} {e : A} {G : Set (Pair Z)}
    (hc : Convex ℝ G) (hg : IsClosed G) (h : meets (readHistory r M) e N G) :
    ∃ p ∈ G, Valid p ∧ Real.cos (separation e N) ≤ affinity p.1 p.2 := by
  obtain ⟨L,hN,he⟩ := choose_phase e N
  exact (alternatives L hN he hc hg).1.mp ⟨_,h⟩

end QuantumLearning.Receiver.Decision.Confined


end

end Papers.quantum_learning_and_measurement
