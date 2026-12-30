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

public import Papers.quantum_learning_and_measurement.StopBridgeCountedMass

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

open Matrix UnitaryMemory
open QuantumLearning.CombFactor hiding Register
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

variable {ι : Type} [Countable ι] {Λ : ι → Type} [∀ i, MeasurableSpace (Λ i)]
  {ν : ∀ i, Measure (Λ i)} {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F₀ : (Σ i, Λ i) → U}

variable {C₀ : ι → Type} [∀ i, Fintype (C₀ i)] [∀ i, DecidableEq (C₀ i)]
variable {A₀ : ∀ i, Sector (Λ i) B (C₀ i)}
  {Q₀ : ∀ i, Λ i → Reply D (C₀ i) n} {ok : ∀ i, Λ i → Prop}



namespace Sector.Counted


theorem norm_one (A : ∀ i, Sector (Λ i) B (C₀ i)) :
    ∀ᵐ y ∂reference A, ‖effect (maps A y)‖ ≤ 1 := by
  apply full
  intro i
  filter_upwards [(A i).unit_trace] with x hx
  have hp := effect_pos ((A i).kraus x)
  have ht : Matrix.trace (effect ((A i).kraus x)) = 1 :=
    Complex.ext hx (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  have hu := trace_bound hp
  rw [ht,one_smul] at hu
  exact (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one hp.nonneg).mpr
    (by rw [map_one];exact hu)

theorem effect_measurable (A : ∀ i, Sector (Λ i) B (C₀ i)) :
    AEStronglyMeasurable (fun y => effect (maps A y)) (reference A) :=
  recorded fun i => (A i).effect_integrable.aestronglyMeasurable

theorem Normalized.integrable (hn : Normalized A₀) :
    Integrable (fun y => effect (maps A₀ y)) (reference A₀) := by
  let _ := hn.finite
  exact (integrable_const (1:ℝ)).mono' (effect_measurable A₀) (norm_one A₀)

theorem Normalized.total (hn : Normalized A₀) :
    (∫ y, effect (maps A₀ y) ∂reference A₀) = 1 := by
  rw [reference,sum hn.integrable]
  refine (tsum_congr fun i => ?_).trans hn.tsum_eq
  simpa only [setIntegral_univ,maps] using (A₀ i).effect_event MeasurableSet.univ

end Sector.Counted
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
