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

public import Papers.quantum_learning_and_measurement.ReceiverDecisionSignLine

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The field enters affinely and the instantaneous cost is homogeneous on lines
-/

noncomputable section
namespace QuantumLearning.Receiver.Decision

open Set Filter Topology
open scoped RealInnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] InnerProductSpace.complexToReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `onLines` is given by `∀ x h : E, ∀ r s : ℝ, c (x+r • h) (x+s • h) = |r-s| * c (x+h) x`. -/
def onLines (c : E → E → ℝ) := ∀ x h : E, ∀ r s : ℝ,
  c (x+r • h) (x+s • h) = |r-s| * c (x+h) x

/-- Fields of `AffineDrive` for the field enters affinely and the instantaneous cost is
homogeneous on lines: `mid`, `lines`, `positive`. -/
structure AffineDrive (P : Segment E H) : Prop where
  /-- `AffineDrive.mid` in the field enters affinely and the instantaneous cost is homogeneous
  on lines. -/
  mid : ∀ x h t, ∀ v : H, P.energy (x+h) t v + P.energy (x-h) t v =
    P.energy x t v + P.energy x t v
  /-- `AffineDrive.lines` has type `∀ t, onLines (fun x y => P.rate x y t)`. -/
  lines : ∀ t, onLines (fun x y => P.rate x y t)
  /-- `AffineDrive.positive` has type `∀ x y, ∀ t ∈ Icc 0 P.time, 0 ≤ P.rate x y t`. -/
  positive : ∀ x y, ∀ t ∈ Icc 0 P.time, 0 ≤ P.rate x y t

/-- `expense` is given by `∫ r in (0:ℝ)..t, P.rate x y r`. -/
def expense (P : Segment E H) (t : ℝ) (x y : E) := ∫ r in (0:ℝ)..t, P.rate x y r

theorem expense_lines {P : Segment E H} (hP : AffineDrive P) (t : ℝ) :
    onLines (expense P t) := by
  intro x h r s
  unfold expense
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun z _ => hP.lines z _ _ _ _)

theorem expense_pos {P : Segment E H} (hP : AffineDrive P) (x y : E)
    {t : ℝ} (ht : t ∈ Icc 0 P.time) : 0 ≤ expense P t x y := by
  exact intervalIntegral.integral_nonneg ht.1
    (fun s hs => hP.positive x y s ⟨hs.1,hs.2.trans ht.2⟩)

theorem expense_le {P : Segment E H} (hP : AffineDrive P) (x y : E)
    {t : ℝ} (ht : t ∈ Icc 0 P.time) : expense P t x y ≤ cost P x y := by
  have h := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) ht.2
    (fun s (hs : s ∈ Icc t P.time) => hP.positive x y s ⟨ht.1.trans hs.1,hs.2⟩)
  unfold cost expense
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((P.smooth x y).intervalIntegrable 0 t) ((P.smooth x y).intervalIntegrable t P.time)]
  exact le_add_of_nonneg_right h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem expense_deriv (P : Segment E H) (x y : E) (t : ℝ) :
    HasDerivAt (fun u => expense P u x y) (P.rate x y t) t :=
  intervalIntegral.integral_hasDerivAt_right ((P.smooth x y).intervalIntegrable _ _)
    ((P.smooth x y).stronglyMeasurableAtFilter _ _) (P.smooth x y).continuousAt

end QuantumLearning.Receiver.Decision


end

end Papers.quantum_learning_and_measurement
