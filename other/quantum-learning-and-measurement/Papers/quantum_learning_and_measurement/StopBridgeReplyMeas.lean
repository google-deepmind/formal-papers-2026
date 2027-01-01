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

public import Papers.quantum_learning_and_measurement.StopBridgeReduced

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


namespace Reply

/-- `Recorded` is given by `∀ P, P.PosSemidef → ∀ K, (∀ i, Channel (K i)) → AEStronglyMeasurable
(fun x => G x (pass (N x) P) K) μ`. -/
def Recorded (μ : Measure Ω) (N : ∀ x, I₀ x → Matrix (C₀ x) B ℂ)
    (G : ∀ x, Reply D (C₀ x) n) :=
  ∀ P, P.PosSemidef → ∀ K, (∀ i, Channel (K i)) →
    AEStronglyMeasurable (fun x => G x (pass (N x) P) K) μ

/-- `average` is given by `fun P K => ∫ x, G x (pass (N x) P) K ∂μ`. -/
def average (μ : Measure Ω) (N : ∀ x, I₀ x → Matrix (C₀ x) B ℂ)
    (G : ∀ x, Reply D (C₀ x) n) : Reply D B n :=
  fun P K => ∫ x, G x (pass (N x) P) K ∂μ

omit [∀ x, DecidableEq (C₀ x)] in
theorem pass_mass (P : Mat B) (hi : Integrable (fun x => effect (N₀ x)) μ) :
    Integrable (fun x => (pass (N₀ x) P).trace.re) μ := by
  have h : IsLinearMap ℝ (fun M : Mat B => (M * P).trace.re) := by
    constructor <;> intros <;> simp [Matrix.add_mul]
  simp only [trace_pass]
  exact (LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ h)).integrable_comp hi

theorem Recorded.integrable (hm : Recorded μ N₀ G₀) (hg : ∀ᵐ x ∂μ, good x)
    (hi : Integrable (fun x => effect (N₀ x)) μ)
    (hf : ∀ x, good x → Reduced cap S fresh s (G₀ x))
    (hp : P.PosSemidef) (hk : ∀ i, Channel (K i)) :
    Integrable (fun x => G₀ x (pass (N₀ x) P) K) μ := by
  apply ((pass_mass P hi).const_mul (n+1:ℝ)).mono' (hm _ hp _ hk)
  exact hg.mono fun x hx => (hf x hx).bound (pass_pos _ hp) hk

omit [DecidableEq B] [DecidableEq C] [Fintype C] [Fintype D] [DecidableEq D] in
theorem precompose {G : Reply D C n} (hg : Form G) (M : I → Matrix C B ℂ) :
    Form (fun P K => G (pass M P) K) :=
  ⟨fun K => compose (hg.linear K) (Operation.linear M),fun _ => hg.multi _⟩

end Reply
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
