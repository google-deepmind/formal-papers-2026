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

public import Papers.quantum_learning_and_measurement.StopBridgeAverage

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


/-- Controller in the companion construction. -/
inductive Controller (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) :
    {B : Type} → [Fintype B] → [DecidableEq B] → Bool → ℝ → {n : ℕ} → Reply D B n → Prop
  | finish {B : Type} [Fintype B] [DecidableEq B] {fresh : Bool} {s p : ℝ} {n : ℕ}
      (hs : 0 ≤ s) (hp : p ∈ Set.Icc (0:ℝ) 1) :
      Controller D cap S fresh s (Reply.finish (B := B) (n := n) p)
  | reset {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      {fresh : Bool} {s : ℝ} {n : ℕ} {a : Col C} {G : Reply D C n}
      (hs : 0 ≤ s) (ha : weight a = 1) (hg : Controller D cap S true S G) :
      Controller D cap S fresh s (Reply.reset (B := B) a G)
  | split {B I : Type} [Fintype B] [DecidableEq B] [Fintype I]
      {L : I → Type} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
      {fresh : Bool} {s : ℝ} {n : ℕ} {V : ∀ i, Matrix (L i) B ℂ} {G : ∀ i, Reply D (L i) n}
      (hs : 0 ≤ s) (hv : Complete V) (hg : ∀ i, Controller D cap S fresh s (G i)) :
      Controller D cap S fresh s (Reply.split V G)
  | sample {B Ω : Type} [Fintype B] [DecidableEq B] [MeasurableSpace Ω]
      {μ : Measure Ω} [IsFiniteMeasure μ] {good : Ω → Prop}
      {L I : Ω → Type} [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)] [∀ x, Fintype (I x)]
      {fresh : Bool} {s : ℝ} {n : ℕ} {N : ∀ x, I x → Matrix (L x) B ℂ}
      {G : ∀ x, Reply D (L x) n} (hs : 0 ≤ s) (hm : Reply.Recorded μ N G)
      (ha : ∀ᵐ x ∂μ, good x) (hi : Integrable (fun x => effect (N x)) μ)
      (he : (∫ x, effect (N x) ∂μ) = 1)
      (hg : ∀ x, good x → Controller D cap S fresh s (G x)) :
      Controller D cap S fresh s (Reply.average μ N G)
  | call {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
      {fresh : Bool} {s : ℝ} {n : ℕ} {W : Matrix (D × E) B ℂ} {G : Reply D (D × E) n}
      (hn : Nonempty (D × E)) (hc : fresh = true ∨ 2 ≤ Fintype.card B)
      (hk : edge B D fresh ≤ cap) (hw : Wᴴ * W = 1)
      (hg : Controller D cap S false (s - edge B D fresh) G) :
      Controller D cap S fresh s (Reply.next W G)

theorem Reduced.split (hs : 0 ≤ s) (hv : Complete V)
    (hg : ∀ i, Reduced cap S fresh s (G' i)) :
    Reduced cap S fresh s (Reply.split V G') := by
  unfold Reduced at hg
  choose U hU hA using hg
  refine ⟨_,.split hs hv hU,fun _ hp _ hk => ?_⟩
  exact sum_congr rfl fun i _ => hA i _ (push_psd _ hp) _ hk

namespace Controller

theorem reduced (h : Controller D cap S fresh s R₁) : Reduced cap S fresh s R₁ := by
  induction h with
  | finish hs hp => exact ⟨_,.finish hs hp,fun _ _ _ _ => rfl⟩
  | reset hs ha _ ih => exact .reset hs ha ih
  | split hs hv _ ih => exact .split hs hv ih
  | sample hs hm ha hi he _ ih => exact .average hs hm ha hi he ih
  | call hn hc hk hw _ ih => exact .call hn hc hk hw ih

theorem realized (h : Controller D cap S true S R₁) (hS : 0 ≤ S) {a : Col B} (ha : weight a = 1) :
    Realized cap S n (fun J => (R₁ (project a) (fun _ => J)).1)
      (fun J => (R₁ (project a) (fun _ => J)).2) := h.reduced.realized hS ha

theorem bounded (h : Controller D cap S fresh s R₁) (hp : P.PosSemidef)
    (hk : ∀ i, Channel (K i)) : ‖R₁ P K‖ ≤ (n+1:ℝ) * P.trace.re :=
  h.reduced.bound hp hk

end Controller
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
