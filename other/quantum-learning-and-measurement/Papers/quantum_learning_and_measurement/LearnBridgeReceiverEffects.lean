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

public import Papers.quantum_learning_and_measurement.LearnBridgeReceiverMeasure

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Event distance over positive contractions for finite controlled systems
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology ComplexConjugate Real
noncomputable section
namespace QuantumLearning.Stationary

variable {x y t s w v : ℝ} {m n : ℤ}
variable {ι : Type} [Fintype ι] {M : ℝ}

namespace Wick

open QuantumLearning.Control.Readout (Detector effect)
open QuantumLearning.Control (majorant majorant_sum)
open Calibration

variable {G : ℝ} {X : Type} {D : X → Spectrum ι M} {P Q : Spectrum ι M} {r : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {Ω : Type} [MeasurableSpace Ω] {μ : X → Measure Ω}

/-- `gaps` has type `Set ℝ` in event distance over positive contractions for finite controlled
systems. -/
def gaps (G : ℝ) (P Q : Spectrum ι M) : Set ℝ :=
  insert 0 {x | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : FiniteDimensional ℂ H) (R : Receiver ι H G),
    ‖R.input‖ = 1 ∧ R.observe.IsPositive ∧
    x = |(R.response P).re - (R.response Q).re|}

/-- `eventDistance` is given by `sSup (gaps G P Q)`. -/
def eventDistance (G : ℝ) (P Q : Spectrum ι M) := sSup (gaps G P Q)

theorem gaps_bound (G : ℝ) (P Q : Spectrum ι M) :
    metric G P Q ∈ upperBounds (gaps G P Q) := by
  rintro _ (rfl | ⟨H,hH,hI,hC,hF,R,-,-,rfl⟩)
  · exact metric_nonneg _ _ _
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (R.le_metric _ _)

theorem eventDistance_le (G : ℝ) (P Q : Spectrum ι M) :
    eventDistance G P Q ≤ metric G P Q :=
  csSup_le (Set.insert_nonempty _ _) (gaps_bound G P Q)

theorem eventDistance_nonneg (G : ℝ) (P Q : Spectrum ι M) :
    0 ≤ eventDistance G P Q :=
  le_csSup ⟨_,gaps_bound G P Q⟩ (Set.mem_insert _ _)

theorem Receiver.le_eventDistance [FiniteDimensional ℂ H] (R : Receiver ι H G)
    (hi : ‖R.input‖ = 1) (ho : R.observe.IsPositive) (P Q : Spectrum ι M) :
    |(R.response P).re - (R.response Q).re| ≤ eventDistance G P Q :=
  le_csSup ⟨_,gaps_bound G P Q⟩ (Or.inr ⟨H,_,_,_,inferInstance,R,hi,ho,rfl⟩)

theorem eventDistance_symm (G : ℝ) (P Q : Spectrum ι M) :
    eventDistance G P Q = eventDistance G Q P := by
  suffices h : gaps G P Q = gaps G Q P by rw [eventDistance,eventDistance,h]
  ext x
  constructor <;> rintro (rfl | ⟨H,hH,hI,hC,hF,R,hi,ho,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨H,_,_,_,inferInstance,R,hi,ho,abs_sub_comm _ _⟩
  · exact Or.inl rfl
  exact Or.inr ⟨H,_,_,_,inferInstance,R,hi,ho,abs_sub_comm _ _⟩

theorem eventDistance_triangle (G : ℝ) (P Q U : Spectrum ι M) :
    eventDistance G P U ≤ eventDistance G P Q + eventDistance G Q U := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl | ⟨H,hH,hI,hC,hF,R,hi,ho,rfl⟩)
  · exact add_nonneg (eventDistance_nonneg _ _ _) (eventDistance_nonneg _ _ _)
  exact (abs_sub_le _ (R.response Q).re _).trans
    (add_le_add (R.le_eventDistance hi ho _ _) (R.le_eventDistance hi ho _ _))

namespace Readout
open InnerProductSpace

theorem Setup.positive {α : Type} [Fintype α] [DecidableEq α] (D : Setup ι α G) :
    D.receiver.observe.IsPositive := by
  let u := vector D.detect
  let A := rankOne ℂ u u
  have hu : ‖u‖ = 1 := vector_norm D.detected
  have he : effect A = A := by
    simp only [effect,A,adjoint_rankOne,rankOne_comp,rankOne_apply,inner_self_eq_norm_sq_to_K,
      hu,RCLike.ofReal_one,one_pow,one_smul]
  change A.IsPositive
  rw [← he]
  exact A.isPositive_adjoint_comp_self

theorem Setup.event_le {α : Type} [Fintype α] [DecidableEq α] (D : Setup ι α G)
    (P Q : Spectrum ι M) : |D.probability P - D.probability Q| ≤ eventDistance G P Q :=
  D.receiver.le_eventDistance (vector_norm D.prepared) D.positive P Q

theorem Tuning.test_le (T : Tuning M G) (D : X → Spectrum ι M) :
    Contractive (T.settings D) (fun x y => eventDistance G (D x) (D y)) :=
  fun z x y => (T.test z.1 z.2).event_le (D x) (D y)


end Readout
end Wick
end QuantumLearning.Stationary
end

end Papers.quantum_learning_and_measurement
