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

public import Papers.quantum_learning_and_measurement.StopBridgeMeasuredSelection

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
variable [DecidableEq α] [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {C : ∀ i, Operation α (A i)} {good : ι → Prop} {G : ι → Ω → E → ℝ}
/-- A probability law on a prescribed finite output alphabet, starting with
any subnormalized archive and retaining only the reported part of the record. -/
abbrev Family (Ω E : Type) := ∀ {α : Type} [Fintype α] [DecidableEq α],
    (E → Mat α) → (Ω → E → ℝ) → Prop

/-- `Scalable` is given by `∀ {α : Type} [Fintype α] [DecidableEq α] {X : E → Mat α} {P : Ω → E →
ℝ}, R X P → ∀ w : ℝ, 0 < w → R (fun x => w • X x) (fun y x => w * P y x)`. -/
def Scalable (R : Family Ω E) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] {X : E → Mat α} {P : Ω → E → ℝ},
    R X P → ∀ w : ℝ, 0 < w → R (fun x => w • X x) (fun y x => w * P y x)

/-- `Closed` has type `Prop` in the companion construction. -/
def Closed (R : Family Ω E) : Prop :=
  ∀ {α I : Type} [Fintype α] [DecidableEq α] [Fintype I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    {D : ∀ i, Operation α (B i)} {X : E → Mat α} {P : I → Ω → E → ℝ},
    Complete D → (∀ i, R ((D i).push ∘ X) (P i)) → R X (marginal P)

omit [Fintype Ω] in
theorem compactify [Finite Ω] {R : Family Ω E} (hc : Closed R) (hr : Scalable R)
    (hn : Normalized μ C) (hg : ∀ᵐ i ∂μ, good i)
    (hi : ∀ y x, Integrable (fun i => G i y x) μ)
    (hw : W.FG) (hs : ∀ i, good i → ∀ y, G i y ∈ W)
    (hr' : ∀ i, good i → R ((C i).push ∘ X) (G i)) :
    R X (Aggregate μ G) := by
  let _ := Fintype.ofFinite Ω
  obtain ⟨I,_,b,w,hb,hp,he,ht⟩ := sample_policy hn.integrable hg hi hw hs
  rw [← ht]
  refine hc (D:=fun i => rescale (w i) (C (b i))) ?_ ?_
  · unfold Complete
    simp only [rescale_pull (hp _).le,he,hn.total]
  · intro i
    have hi := hr (hr' (b i) (hb i)) _ (hp i)
    simpa only [Function.comp_def,rescale_push (hp i).le] using hi

end MeasurablePolicy
end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
