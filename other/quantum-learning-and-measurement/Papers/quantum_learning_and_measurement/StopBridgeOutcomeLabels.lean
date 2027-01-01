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

public import Papers.quantum_learning_and_measurement.StopBridgeSectorDensity

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
variable {X Y I D : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype D]
  {a₀ : Y → ℂ} {b₀ : X → Y → ℂ → ℂ} {N : Y → ℕ}

open Matrix UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker InnerProductSpace
variable [DecidableEq D] {H : Y → Mat (Slots n D)} {A : X → D → ℕ}


namespace Cuts

variable {B C E : Type} [Fintype B] [Fintype C] [Fintype E]
  [DecidableEq B] [DecidableEq C] [DecidableEq E]
  {q : X → ℝ} {v : X → Col D} {u : Col D} {W : Matrix (D × E) B ℂ}
  {c S R k ε η : ℝ}
open Transcript
variable {Z : Y → Type} [∀ y, Fintype (Z y)]
  {cap : ℕ} {F : Flow D B Y} {α : ℝ} {T : Y → ℝ}
variable {L : Run D Y} {G : ∀ y, Run D (Z y)}
open Sampling
variable {fresh : Bool} {s : ℝ} {J : Mat (D × D)} {P : Mat B}
  {A : Matrix C B ℂ} {M : I → Matrix C B ℂ} {L' : I → Type}
  [∀ i, Fintype (L' i)] [∀ i, DecidableEq (L' i)]

variable {R₁ R₂ : Reply D B n} {p : ℝ} {a : Col C}
  {K : Fin n → Mat (D × D)}
  {V : ∀ i, Matrix (L' i) B ℂ} {G' : ∀ i, Reply D (L' i) n}

open Operation
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {good : Ω → Prop}
  {C₀ I₀ : Ω → Type} [∀ x, Fintype (C₀ x)] [∀ x, DecidableEq (C₀ x)] [∀ x, Fintype (I₀ x)]
  {N₀ : ∀ x, I₀ x → Matrix (C₀ x) B ℂ} {G₀ : ∀ x, Reply D (C₀ x) n}

open QuantumLearning.Reset.Reuse
variable {t₀ : Set Ω}

variable {Λ : I → Type} [∀ i, MeasurableSpace (Λ i)]
  {ν : ∀ i, Measure (Λ i)} {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F₀ : (Σ i, Λ i) → U}


namespace Sector

omit [Fintype I] in
theorem label (i : I) : MeasurableEmbedding (@Sigma.mk I Λ i) := by
  have hinj : Function.Injective (@Sigma.mk I Λ i) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  refine ⟨hinj,fun t ht => MeasurableSpace.measurableSet_iInf.mp ht i,?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet (@Sigma.mk I Λ j ⁻¹' Sigma.mk i '' s)
  by_cases hij : i = j
  · subst j
    rwa [Set.preimage_image_eq s hinj]
  · have h₀ : @Sigma.mk I Λ j ⁻¹' Sigma.mk i '' s = ∅ := by
      ext x
      simp [hij]
    rw [h₀]
    exact MeasurableSet.empty

/-- `joint` is given by `∑ i, (ν i).map (Sigma.mk i)`. -/
def joint (ν : ∀ i, Measure (Λ i)) : Measure (Σ i, Λ i) :=
  ∑ i, (ν i).map (Sigma.mk i)

instance [∀ i, IsFiniteMeasure (ν i)] : IsFiniteMeasure (joint ν) := by
  unfold joint
  infer_instance

theorem joint_ae {p : (Σ i, Λ i) → Prop} (h : ∀ i, ∀ᵐ x ∂ν i, p ⟨i, x⟩) :
    ∀ᵐ y ∂joint ν, p y :=
  ae_finsetSum_measure_iff.mpr fun i _ => (label i).ae_map_iff.mpr (h i)

omit [NormedSpace ℝ U] in
theorem joint_measurable (h : ∀ i, AEStronglyMeasurable (fun x => F₀ ⟨i, x⟩) (ν i)) :
    AEStronglyMeasurable F₀ (joint ν) := by
  classical
  unfold joint
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact aestronglyMeasurable_zero_measure _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact ((label i).aestronglyMeasurable_map_iff.mpr (h i)).add_measure ih

omit [NormedSpace ℝ U] in
theorem joint_integrable (h : ∀ i, Integrable (fun x => F₀ ⟨i, x⟩) (ν i)) :
    Integrable F₀ (joint ν) :=
  integrable_finsetSum_measure.mpr fun i _ => (label i).integrable_map_iff.mpr (h i)

theorem joint_integral (h : Integrable F₀ (joint ν)) :
    (∫ y, F₀ y ∂joint ν) = ∑ i, ∫ x, F₀ ⟨i,x⟩ ∂ν i := by
  rw [joint,integral_finsetSum_measure (integrable_finsetSum_measure.mp h)]
  exact sum_congr rfl fun i _ => (label i).integral_map F₀

end Sector
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
