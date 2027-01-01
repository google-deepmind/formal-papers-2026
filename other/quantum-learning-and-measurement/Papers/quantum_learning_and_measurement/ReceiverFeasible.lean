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

public import Papers.quantum_learning_and_measurement.ReceiverProtocol
public import Papers.quantum_learning_and_measurement.ReceiverRealize

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The calibrated protected sign is a finite-outcome protocol
-/

noncomputable section
namespace QuantumLearning.Receiver

open _root_.Papers.quantum_learning_and_measurement.Phase GuardedPhase
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

/-- `signIndex` is given by `decide (i = 0)`. -/
def signIndex (i : Fin 2) : Bool := decide (i = 0)

theorem sign_index_sum {α : Type} [AddCommMonoid α] (f : Bool → α) :
    ∑ y : Fin 2, f (signIndex y) = ∑ y, f y := by
  rw [Fin.sum_univ_two,Fintype.sum_bool]
  rfl

/-- `realized` in the calibrated protected sign is a finite-outcome protocol. -/
def realized (z : Step → Orientation) (Z : Step → Mat Wire)
    (h : ∀ i, cross channelSpace (Z i)) : Instrument 200 2 where
  panel := exposures
  setting := z
  arms := Z
  readout := fun y => signPOVM (signIndex y)
  physical := h
  positive := fun y => sign_pos (signIndex y)
  complete := (sign_index_sum signPOVM).trans sign_sum


theorem calibrated_protocol {a : ℝ} {B : Instrument 200 2}
    {P : Direction → Bool → ℝ → ℝ} (hl : List.ofFn B.panel = template)
    (he : ∀ d y, B.law d y = P d (signIndex y)) (hc : Calibrated P a (1 / a ^ 2)) :
    ∃ f, Protocol 200 template f (1/a^2) ∧ Selective f 1 ∧ ∀ d, f d 0 = 0 := by
  let g := fun y => outcome (signIndex y)/a
  let f := fun d t => ∑ y, B.law d y t * g y
  have hf : f = fun d t => ∑ y, outcome y/a * P d y t := by
    funext d t
    dsimp only [f,g]
    simp_rw [he]
    rw [← sign_index_sum (fun y => outcome y / a * P d y t)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hs : (∑ y, B.nominal y * (g y)^2) = 1/a^2 := by
    let d := residual location
    rw [← hc.2.2.1 d,← sign_index_sum (fun y => (outcome y/a)^2 * P d y 0)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← B.zero d,he]
    exact mul_comm _ _
  have h : Protocol 200 (List.ofFn B.panel ++ []) f (∑ y, B.nominal y * (g y)^2) :=
    .measure B (by decide) le_rfl (fun y => .done [] (g y))
  rw [hs,List.append_nil,hl] at h
  exact ⟨f,h,hf ▸ hc.2.2.2,hf ▸ hc.2.1⟩

theorem Achieves.protocol {a : ℝ} (h : Achieves a) :
    ∃ f, Protocol 200 template f (1/a^2) ∧ Selective f 1 ∧ ∀ d, f d 0 = 0 := by
  obtain ⟨_,z,Z,hZ,hc⟩ := h
  exact calibrated_protocol (B := realized z Z hZ) exposures_eq (fun _ _ => rfl) hc

end QuantumLearning.Receiver


end

end Papers.quantum_learning_and_measurement
