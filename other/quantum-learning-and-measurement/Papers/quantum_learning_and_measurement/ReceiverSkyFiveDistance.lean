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

public import Papers.quantum_learning_and_measurement.ReceiverSkyLinearWeights
public import Papers.quantum_learning_and_measurement.ReceiverSkyErrorBall

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# An exact error radius for each stellar comparison
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- Exact distance to the kernel of the five-sample comparison. This is one
background class that absorbs all the other pulses. -/
theorem exact_five (e : Tape Times) (g : ClockTrace) {i : Fin 5}
    (hh : ∀ j, ‖coefficient g j‖ ≤ ‖coefficient g i‖)
    (hn : 0 < ‖coefficient g i‖) :
    Metric.infDist e (rejectedBy g : Set _) = ‖responseFive g e‖/‖coefficient g i‖ := by
  apply le_antisymm
  · let b := responseFive g e / coefficient g i
    let v := slot (slots i) b
    have hv : e - v ∈ rejectedBy g := by
      change responseFive g (e - v) = 0
      rw [response_sub,show v = slot _ b by rfl,response_single]
      unfold b
      rw [mul_div_cancel₀ _ (norm_pos_iff.mp hn),sub_self]
    apply (Metric.infDist_le_dist_of_mem hv).trans
    rw [dist_eq_norm,sub_sub_cancel]
    have he : ‖v‖ = ‖b‖ := PiLp.norm_single 1 (fun _ : Times => ℂ) (slots i) b
    exact (he.trans (norm_div _ _)).le
  · apply (Metric.le_infDist (rejectedBy g).nonempty).mpr
    intro v hv
    have hz : responseFive g v = 0 := hv
    have hu := response_norm g i hh (e-v)
    rwa [response_sub,hz,sub_zero,mul_comm,← dist_eq_norm,← div_le_iff₀ hn] at hu


theorem norm_separates {e : Tape Times} {g : ClockTrace} (h : responseFive g e ≠ 0) :
    ∃ i : Fin 5, 0 < ‖coefficient g i‖ ∧
      (∀ j, ‖coefficient g j‖ ≤ ‖coefficient g i‖) ∧
      Metric.infDist e (rejectedBy g : Set _) = ‖responseFive g e‖ / ‖coefficient g i‖ := by
  obtain ⟨i,_,hd⟩ := Finset.exists_max_image Finset.univ
    (fun k => ‖coefficient g k‖) Finset.univ_nonempty
  have hh : ∀ j, ‖coefficient g j‖ ≤ ‖coefficient g i‖ := fun j => hd j (Finset.mem_univ j)
  have hn : 0 < ‖coefficient g i‖ := by
    by_contra! hu
    have h' := (response_norm g i hh e).trans (mul_nonpos_of_nonpos_of_nonneg hu (norm_nonneg _))
    exact (norm_pos_iff.mpr h).not_ge h'
  exact ⟨i,hn,hh,exact_five e g hh hn⟩

theorem five_formula {i j : Fin 12} (h : i ≠ j) (e : Tape Times)
    {q : ℂ} (hq : q ≠ 0) (he : ∀ k, e (slots k) = q * nominal i k) :
    ∃ k : Fin 5, 0 < ‖coefficient (nominal j) k‖ ∧
      (∀ a, ‖coefficient (nominal j) a‖ ≤ ‖coefficient (nominal j) k‖) ∧
      Metric.infDist e (rejectedBy (nominal j) : Set _) =
        ‖q‖*‖detPair (nominal i) (nominal j)‖/‖coefficient (nominal j) k‖ := by
  have hs : responseFive (nominal j) e ≠ 0 :=
    signal_five _ _ (independent_pair i j h) hq _ he
  have hd : responseFive (nominal j) e = q * detPair (nominal i) (nominal j) := by
    unfold responseFive detPair front back fiveRead
    simp only [he]
    ring
  obtain ⟨k,ha,hb,hc⟩ := norm_separates hs
  rw [hd,norm_mul] at hc
  exact ⟨k,ha,hb,hc⟩

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
