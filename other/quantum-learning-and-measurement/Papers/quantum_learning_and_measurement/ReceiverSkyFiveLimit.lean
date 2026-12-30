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

public import Papers.quantum_learning_and_measurement.ReceiverSkyFiveKernel

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two unknown rivals exhaust all five readings under quadratic drift
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision.Sky

open Set Filter Topology
open QuantumLearning.Receiver.Grain
open scoped Real RealInnerProductSpace ComplexConjugate

open QuantumLearning.Receiver

/-- `twoRivals` is given by `∃ a b c w z : ℂ, ∀ l : Fin 5, e (slots l) = a+b*l.val+c*(l.val:ℂ)^2 +
w*nominal j l + z*nominal k l`. -/
def twoRivals (j k : Fin 12) (e : Tape Times) : Prop :=
  ∃ a b c w z : ℂ, ∀ l : Fin 5,
    e (slots l) = a+b*l.val+c*(l.val:ℂ)^2 + w*nominal j l + z*nominal k l

/-- Five complex readings leave two complex third differences. Any two of the
twelve distinct nominal rivals span both, even if all unselected pulses are
ignored. No perturbation or finite-precision argument is needed. -/
theorem any_two_rivals (j k : Fin 12) (h : j ≠ k) (e : Tape Times) :
    twoRivals j k e := by
  let f := fiveRead e
  let z := detPair f (nominal j) / detPair (nominal k) (nominal j)
  let r : ClockTrace := fun i => f i - z*nominal k i
  have hm : z*detPair (nominal k) (nominal j) = detPair f (nominal j) :=
    div_mul_cancel₀ _ (independent_pair k j h.symm)
  have hq : detPair r (nominal j) = 0 := by
    unfold detPair front back at hm ⊢
    unfold r
    linear_combination -hm
  obtain ⟨w,hu,hv⟩ := fit_one_rival r _ (nonflat_rival j) hq
  let s : ClockTrace := fun i => r i - w*nominal j i
  have ha : front s = 0 := by
    unfold front at hu
    unfold front s
    linear_combination hu
  have hb : back s = 0 := by
    unfold back at hv
    unfold back s
    linear_combination hv
  obtain ⟨a,b,c,hc⟩ := two_differences_zero s ha hb
  exact ⟨a,b,c,w,z,fun i => sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (hc i))⟩

/-- With signal e, a background of -e makes exactly the same input as the
null alternative with zero background. This covers arbitrary receivers. -/
theorem five_impostor (j k : Fin 12) (h : j ≠ k) (e : Tape Times)
    {α : Type} [Fintype α] (R : Sensor (Tape Times) α) :
    ∃ x y : Tape Times, twoRivals j k x ∧ twoRivals j k y ∧
      R.law x = R.law (y + e) := by
  exact ⟨0,-e,any_two_rivals _ _ h _,any_two_rivals _ _ h _,by rw [neg_add_cancel]⟩

theorem five_limit (j k : Fin 12) (h : j ≠ k) (e : Tape Times) :
    ¬ ∃ p, 1/2 < p ∧ ∃ (u : Times → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (M : Readout Bool),
        ∀ x : Tape Times, twoRivals j k x →
          p ≤ averageSuccess (tideReading hu M) e x := by
  rintro ⟨p,hp,u,hu,M,H⟩
  have he : e ∉ (⊤ : Submodule ℝ (Tape Times)) :=
    (identifiable _ _).mp ⟨p,hp,u,hu,M,fun x _ => H x (any_two_rivals _ _ h x)⟩
  exact he (Submodule.mem_top)

end QuantumLearning.Receiver.Decision.Sky

end

end Papers.quantum_learning_and_measurement
