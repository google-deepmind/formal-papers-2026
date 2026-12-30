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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredScale

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Phase Phase.Metrology Finset MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge
namespace MeasurablePolicy

open Phase.Certification.Integrated.Sampling
open QuantumLearning.Reset.Reuse.Records

variable {E α β ι Ω : Type} [Fintype α] [Fintype β] [Fintype Ω]
  {W U : Submodule ℝ (E → ℝ)} {X : E → Mat α} {Y : E → Mat β}
  {P : Ω → E → ℝ}
open WordFamily StopHull StopTail
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq α] {T : Layout E}
/-- A branch may use a classical result from an arbitrary measurable
space before selecting the next prefix instrument. A null set may be
removed relative to the reference measure of that instrument. -/
inductive Policy (Ω : Type) [Fintype Ω] :
    Layout E → {α : Type} → [Fintype α] → [DecidableEq α] →
    (E → Mat α) → (Ω → E → ℝ) → Prop
  | measure {α : Type} [Fintype α] [DecidableEq α] (X : E → Mat α) {H : Ω → Mat α}
      (h : POVM H) : Policy Ω .done X (fun y x => rp (H y) (X x))
  | process {α I : Type} [Fintype α] [DecidableEq α] [MeasurableSpace I]
      {μ : Measure I} [IsFiniteMeasure μ] {good : I → Prop}
      {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {C : ∀ i, Operation α (A i)} {T : Layout E} {X : E → Mat α} {G : I → Ω → E → ℝ}
      (hn : Normalized μ C) (hg : ∀ᵐ i ∂μ, good i)
      (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) μ)
      (next : ∀ i, good i → Policy Ω T ((C i).push ∘ X) (G i)) :
      Policy Ω T X (Aggregate μ G)
  | step {α : Type} [Fintype α] [DecidableEq α]
      {b : Block E} {A : Fin b.count → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {C : ∀ i, Operation (b.rows i) (A i)} {child : Fin b.count → Layout E}
      {X : E → Mat α} {G : Fin b.count → Ω → E → ℝ}
      (hc : Prefix b.grid b.slice C)
      (next : ∀ i, Policy Ω (child i) (fun x => X x ⊗ₖ b.output C i x) (G i)) :
      Policy Ω (.node b child) X (marginal G)

theorem Policy.reduce (h : Policy Ω T X P) (hx : ∀ x, (X x).PosSemidef) :
    Archive Ω T X P := by
  induction h with
  | measure _ hh => exact .measure _ hh
  | @process α I _ _ _ μ _ good A _ _ C t X G hn hg hm _ ih =>
    have hr (i) (hi : good i) := ih i hi (fun x => (C i).push_psd (hx x))
    refine select (R := @Archive E _ _ Ω _ t)
      (fun hc h => .process hc h) (fun h k _ => scale h k)
      hn hg hm (responses_fg t (coordinates_fg X)) ?_ ?_ hr
    · exact fun i hi => response (hr i hi) ((contains X).push (C i))
    · exact fun i hi => distribution (hr i hi) (fun x => (C i).push_psd (hx x))
  | @step α _ _ b A _ _ C child X G hc _ ih =>
    refine .step hc fun i => ih i fun x => (hx x).kronecker ?_
    simpa only [line,one_smul] using (b.output_regular C x i).psd 1

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
