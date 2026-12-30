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

public import Papers.quantum_learning_and_measurement.StopBridgeLaboratory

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

theorem retain (hs : 0 ≤ s) (hn : Consistent A₀)
    (hm : ∀ i, Reply.Recorded (A₀ i).mass (A₀ i).kraus (Q₀ i))
    (ha : ∀ i, ∀ᵐ x ∂(A₀ i).mass, ok i x)
    (hg : ∀ i x, ok i x → Laboratory D cap S fresh s (Q₀ i x)) :
    Laboratory D cap S fresh s (branch A₀ Q₀) :=
  .store hs (recorded hm) (joint_ae (p := fun y => ok y.1 y.2) ha)
    (family_integrable A₀) hn.total (fun y => hg y.1 y.2)

theorem prepare (hs : 0 ≤ s) (hn : Consistent A₀)
    (hm : ∀ i, Reply.Recorded (A₀ i).mass (A₀ i).kraus (Q₀ i))
    (ha : ∀ i, ∀ᵐ x ∂(A₀ i).mass, ok i x)
    (hg : ∀ i x, ok i x → Decision D cap S B fresh s (Q₀ i x)) :
    Laboratory D cap S fresh s (branch A₀ Q₀) :=
  .decide hs (recorded hm) (joint_ae (p := fun y => ok y.1 y.2) ha)
    (family_integrable A₀) hn.total (fun y => hg y.1 y.2)

end Sector

theorem Finitary.controller (h : Finitary D cap S fresh s R₁) : Controller D cap S fresh s R₁ := by
  induction h with
  | finish hs hp => exact .finish hs hp
  | reset hs ha _ ih => exact .reset hs ha ih
  | split hs hv _ ih => exact .split hs hv ih
  | call hn hc hk hw _ ih => exact .call hn hc hk hw ih

theorem Laboratory.executed (h : Laboratory D cap S true S R₁)
    {a : Col B} (ha : weight a = 1) {A C : Mat (D × D) → ℝ}
    (he : ∀ J, Channel J → R₁ (project a) (fun _ => J) = (A J, C J)) :
    Executed cap S n A C := by
  obtain ⟨U,hu,hf⟩ := h.reduced
  exact ⟨B,inferInstance,inferInstance,a,U,ha,hu.controller,fun J hj =>
    (hf _ (Finite.outer_pos a) _ (fun _ => hj)).symm.trans (he J hj)⟩

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
