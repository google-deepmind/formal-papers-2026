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

public import Papers.quantum_learning_and_measurement.StopBridgeOutcomeLabels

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

variable {A₀ : ∀ i, Sector (Λ i) B (L' i)}
  {Q₀ : ∀ i, Λ i → Reply D (L' i) n} {ok : ∀ i, Λ i → Prop}


namespace Sector

/-- `reference` is given by `joint (fun i => (A i).mass)`. -/
def reference (A : ∀ i, Sector (Λ i) B (L' i)) :=
  joint (fun i => (A i).mass)

instance : IsFiniteMeasure (reference A₀) := by
  unfold reference
  infer_instance

/-- `maps` is given by `(A y.1).kraus y.2`. -/
def maps (A : ∀ i, Sector (Λ i) B (L' i)) (y : Σ i, Λ i) :
    L' y.1 × B → Matrix (L' y.1) B ℂ := (A y.1).kraus y.2

/-- `Consistent` is given by `(∑ i, traceOut ((A i).op Set.univ)) = 1`. -/
def Consistent (A : ∀ i, Sector (Λ i) B (L' i)) :=
  (∑ i, traceOut ((A i).op Set.univ)) = 1

theorem family_integrable (A : ∀ i, Sector (Λ i) B (L' i)) :
    Integrable (fun y => effect (maps A y)) (reference A) :=
  joint_integrable fun i => (A i).effect_integrable

theorem Consistent.total (h : Consistent A₀) :
    (∫ y, effect (maps A₀ y) ∂reference A₀) = 1 := by
  refine (joint_integral (family_integrable A₀)).trans (Eq.trans ?_ h)
  refine sum_congr rfl fun i _ => ?_
  simpa only [setIntegral_univ,maps] using (A₀ i).effect_event MeasurableSet.univ

theorem recorded (hm : ∀ i, Reply.Recorded (A₀ i).mass (A₀ i).kraus (Q₀ i)) :
    Reply.Recorded (reference A₀) (maps A₀) (fun y => Q₀ y.1 y.2) :=
  fun P hp K hk => joint_measurable (fun i => hm i P hp K hk)

/-- `branch` is given by `Reply.average (reference A) (maps A) (fun y => Q y.1 y.2)`. -/
def branch (A : ∀ i, Sector (Λ i) B (L' i)) (Q : ∀ i, Λ i → Reply D (L' i) n) :
    Reply D B n :=
  Reply.average (reference A) (maps A) (fun y => Q y.1 y.2)

theorem controlled (hs : 0 ≤ s) (hn : Consistent A₀)
    (hm : ∀ i, Reply.Recorded (A₀ i).mass (A₀ i).kraus (Q₀ i))
    (ha : ∀ i, ∀ᵐ x ∂(A₀ i).mass, ok i x)
    (hg : ∀ i x, ok i x → Controller D cap S fresh s (Q₀ i x)) :
    Controller D cap S fresh s (branch A₀ Q₀) :=
  .sample hs (recorded hm) (joint_ae (p := fun y => ok y.1 y.2) ha)
    (family_integrable A₀) hn.total (fun y => hg y.1 y.2)

end Sector
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
