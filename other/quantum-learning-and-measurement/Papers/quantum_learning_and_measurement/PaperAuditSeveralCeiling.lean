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

public import Papers.quantum_learning_and_measurement.PaperAuditSeveralSensor

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# No general tester beats the inverse dimension in the worst coordinate
-/

noncomputable section
namespace QuantumLearning.Several.Fisher

open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology Matrix WordFamily Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate


open StopBridge Reset.Precision CombFactor RepeatedReadout WordBinary WordDistance Reset.Ports

variable {p : ℕ} {A : Fin p → Type} [∀ i, Fintype (A i)]
    {H : ∀ i, A i → Mat (entries i)}

/-- Abbreviation for `classicalBit`. -/
abbrev bitSpace (_ : Fin p) := classicalBit
/-- `bitsLaw` is given by `transcript sensors H source`. -/
def bitsLaw (H : ∀ i, A i → Mat (entries i)) :=
  transcript sensors H source

/-- `worth` is given by `StopFilter.information (observe v (bitsLaw H))`. -/
def worth (H : ∀ i, A i → Mat (entries i)) (v : Params p) :=
  StopFilter.information (observe v (bitsLaw H))

omit [∀ i, Fintype (A i)] in
lemma sensor_law (H : ∀ i, A i → Mat (entries i)) (i : Fin p) (y : A i) :
    bitsLaw H ⟨i,y⟩ = toss i (rp (H i y) (liftBit i 1)) (rp (H i y) (liftBit i tilt)) := by
  funext v
  change rp (H i y) (Stream.tensor (onWord (sensors i) (source v))) = _
  rw [one_tensor]
  exact effect_law i (H i y) _

theorem budget (h : Test sensors bitSpace H) : ∑ j, worth H (axis j) ≤ 1 := by
  have he : ∑ i, ∑ y, bitsLaw H ⟨i,y⟩ 0 = 1 :=
    h.law_total (f := fun _ => source 0) (t := 0) (source_proc 0)
  unfold worth StopFilter.information
  rw [Finset.sum_comm,Fintype.sum_sigma,← he]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro y _
  change ∑ j, StopFilter.contribution (StopBridge.line (axis j) (bitsLaw H ⟨i,y⟩)) ≤ _
  simp only [sensor_law,toss_zero]
  exact toss_axes i (effect_sign i _ (h.positive i y)).1 (effect_sign i _ (h.positive i y)).2

theorem ceiling (hp : 0 < p) (h : Test sensors bitSpace H) :
    ∃ j, worth H (axis j) ≤ 1 / (p:ℝ) := by
  have he : ∑ j : Fin p, (1 / (p:ℝ)) = 1 := by
    simp [show (p:ℝ) ≠ 0 by positivity]
  have hh := (budget h).trans he.ge
  have hn : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hh
  exact ⟨j,hj⟩

end QuantumLearning.Several.Fisher
end

end Papers.quantum_learning_and_measurement
