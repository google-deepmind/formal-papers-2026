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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredPrefix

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
variable {b : Block E} {child : Fin b.count → Layout E}
/-- Both boundary readouts and extra classical outputs at a stopping
time may have arbitrary measurable outcome spaces. -/
inductive Extended (Ω : Type) [Fintype Ω] :
    Layout E → {α : Type} → [Fintype α] → [DecidableEq α] →
    (E → Mat α) → (Ω → E → ℝ) → Prop
  | measure {α : Type} [Fintype α] [DecidableEq α] (X : E → Mat α) {H : Ω → Mat α}
      (h : POVM H) : Extended Ω .done X (fun y x => rp (H y) (X x))
  | process {α I : Type} [Fintype α] [DecidableEq α] [MeasurableSpace I]
      {μ : Measure I} [IsFiniteMeasure μ] {good : I → Prop}
      {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
      {C : ∀ i, Operation α (A i)} {T : Layout E} {X : E → Mat α} {G : I → Ω → E → ℝ}
      (hn : Normalized μ C) (hg : ∀ᵐ i ∂μ, good i)
      (hm : ∀ y x, AEStronglyMeasurable (fun i => G i y x) μ)
      (next : ∀ i, good i → Extended Ω T ((C i).push ∘ X) (G i)) :
      Extended Ω T X (Aggregate μ G)
  | step {α : Type} [Fintype α] [DecidableEq α]
      {b : Block E} {M : ∀ i, Report (b.rows i)} {child : Fin b.count → Layout E}
      {X : E → Mat α} {G : ∀ i, (M i).events.X → Ω → E → ℝ}
      (hp : OnPrefixes b M) (hm : ∀ i, (M i).Measurable (G i))
      (next : ∀ i j, (M i).events.good j →
        Extended Ω (child i) (fun x => X x ⊗ₖ (M i).output (source b i) j x) (G i j)) :
      Extended Ω (.node b child) X (marginal (fun i => (M i).expected (G i)))

theorem Extended.reduce (h : Extended Ω T X P) (hx : ∀ x, (X x).PosSemidef) :
    Archive Ω T X P := by
  induction h with
  | measure _ hh => exact .measure _ hh
  | @process α I _ _ _ μ _ good A _ _ C t X G hn hg hm _ ih =>
    refine Policy.reduce (.process hn hg hm ?_) hx
    exact fun i hi => finite (ih i hi fun x => (C i).push_psd (hx x))
  | @step α _ _ b M child X G hp hm _ ih =>
    refine MeasurablePolicy.step hp hm hx fun i j hj => ih i j hj fun x => ?_
    exact (hx x).kronecker (((M i).map j).push_psd (source_pos i x))

theorem Extended.of_policy (h : Policy Ω T X P) : Extended Ω T X P := by
  induction h with
  | measure _ hh => exact .measure _ hh
  | process hn hg hm _ ih => exact .process hn hg hm ih
  | @step α _ _ b A _ _ C child X G hc _ ih =>
    have he : OnPrefixes b (fun i => Report.single (C i)) :=
      (prefix_iff (b:=b) (M:=fun i => Report.single (C i)) (C:=C)
        (fun i => (Report.single_effect (C i)).symm)).mp hc
    have h := Extended.step (X:=X) (child:=child) he
      (fun i => Report.single_measurable (C i) (G i)) (fun i _ _ => ih i)
    simpa only [Report.single_expected] using h

theorem Extended.iff (hx : ∀ x, (X x).PosSemidef) :
    Extended Ω T X P ↔ Archive Ω T X P :=
  ⟨fun h => h.reduce hx,fun h => of_policy (finite h)⟩

theorem Extended.integrates (T : Layout E) : Integrates (@Extended E _ _ Ω _ T) :=
  fun hn hg hm h => .process hn hg hm h

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
