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

public import Papers.quantum_learning_and_measurement.StopBridgeRootSampling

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


mutual
  /-- A reply obtained from a controller by resets, calls and recorded measurements. -/
  inductive Laboratory (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) :
      {B : Type} → [Fintype B] → [DecidableEq B] → Bool → ℝ → {n : ℕ} → Reply D B n → Prop
    | basic {B : Type} [Fintype B] [DecidableEq B] {fresh : Bool} {s : ℝ} {n : ℕ}
        {G : Reply D B n} (hg : Controller D cap S fresh s G) : Laboratory D cap S fresh s G
    | clear {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
        {fresh : Bool} {s : ℝ} {n : ℕ} {a : Col C} {G : Reply D C n}
        (hs : 0 ≤ s) (ha : weight a = 1) (hg : Laboratory D cap S true S G) :
        Laboratory D cap S fresh s (Reply.reset (B := B) a G)
    | call {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
        {fresh : Bool} {s : ℝ} {n : ℕ} {W : Matrix (D × E) B ℂ} {G : Reply D (D × E) n}
        (hn : Nonempty (D × E)) (hc : fresh = true ∨ 2 ≤ Fintype.card B)
        (hk : edge B D fresh ≤ cap) (hw : Wᴴ * W = 1)
        (hg : Laboratory D cap S false (s - edge B D fresh) G) :
        Laboratory D cap S fresh s (Reply.next W G)
    | store {B Ω : Type} [Fintype B] [DecidableEq B] [MeasurableSpace Ω]
        {μ : Measure Ω} [IsFiniteMeasure μ] {good : Ω → Prop}
        {L I : Ω → Type} [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)] [∀ x, Fintype (I x)]
        {fresh : Bool} {s : ℝ} {n : ℕ} {N : ∀ x, I x → Matrix (L x) B ℂ}
        {G : ∀ x, Reply D (L x) n} (hs : 0 ≤ s) (hm : Reply.Recorded μ N G)
        (ha : ∀ᵐ x ∂μ, good x) (hi : Integrable (fun x => effect (N x)) μ)
        (he : (∫ x, effect (N x) ∂μ) = 1)
        (hg : ∀ x, good x → Laboratory D cap S fresh s (G x)) :
        Laboratory D cap S fresh s (Reply.average μ N G)
    | decide {B Ω : Type} [Fintype B] [DecidableEq B] [MeasurableSpace Ω]
        {μ : Measure Ω} [IsFiniteMeasure μ] {good : Ω → Prop}
        {L I : Ω → Type} [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)] [∀ x, Fintype (I x)]
        {fresh : Bool} {s : ℝ} {n : ℕ} {N : ∀ x, I x → Matrix (L x) B ℂ}
        {G : ∀ x, Reply D (L x) n} (hs : 0 ≤ s) (hm : Reply.Recorded μ N G)
        (ha : ∀ᵐ x ∂μ, good x) (hi : Integrable (fun x => effect (N x)) μ)
        (he : (∫ x, effect (N x) ∂μ) = 1)
        (hg : ∀ x, good x → Decision D cap S B fresh s (G x)) :
        Laboratory D cap S fresh s (Reply.average μ N G)

  /-- After a recorded outcome the controller may stop, reset or proceed with the next call. -/
  inductive Decision (D : Type) [Fintype D] [DecidableEq D] (cap : ℕ) (S : ℝ) :
      (B : Type) → [Fintype B] → [DecidableEq B] → {C : Type} → [Fintype C] → [DecidableEq C] →
        Bool → ℝ → {n : ℕ} → Reply D C n → Prop
    | stop {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
        {fresh : Bool} {s p : ℝ} {n : ℕ}
        (hs : 0 ≤ s) (hp : p ∈ Set.Icc (0:ℝ) 1) :
        Decision D cap S B fresh s (Reply.finish (B := C) (n := n) p)
    | clear {B C E : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
        [Fintype E] [DecidableEq E] {fresh : Bool} {s : ℝ} {n : ℕ} {a : Col E} {G : Reply D E n}
        (hs : 0 ≤ s) (ha : weight a = 1) (hg : Laboratory D cap S true S G) :
        Decision D cap S B fresh s (Reply.reset (B := C) a G)
    | proceed {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
        {fresh : Bool} {s : ℝ} {n : ℕ} {G : Reply D (D × E) n}
        (hb : Nonempty B) (hn : Nonempty (D × E)) (hc : fresh = true ∨ 2 ≤ Fintype.card B)
        (hk : edge B D fresh ≤ cap) (hg : Laboratory D cap S false (s - edge B D fresh) G) :
        Decision D cap S B fresh s (Reply.next (1 : Mat (D × E)) G)
end

theorem Laboratory.reduced (h : Laboratory D cap S fresh s R₁) : Reduced cap S fresh s R₁ := by
  refine Laboratory.rec (motive_1 := @fun _ _ _ f s _ R _ => Reduced cap S f s R)
    (motive_2 := @fun B _ _ C _ _ f s _ G _ => ∀ (I : Type) [Fintype I] (M : I → Matrix C B ℂ),
      Prepare.Works cap S f s M G) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros
    exact Controller.reduced (by assumption)
  · intros
    exact .reset (by assumption) (by assumption) (by assumption)
  · intros
    exact .call (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  · intro B Ω _ _ _ μ iμ good C I _ _ _ f s n N G hs hm ha hi he _ ih
    exact .average hs hm ha hi he ih
  · intro B Ω _ _ _ μ iμ good C I _ _ _ f s n N G hs hm ha hi he _ ih
    exact Prepare.Works.average hs hm ha hi he (fun x hx => ih x hx _ (N x))
  · intros
    exact .finish (by assumption) (by assumption) _
  · intro B C E _ _ _ _ _ _ f s n a G hs ha _ ih I _ M
    exact .reset hs M ha ih
  · intro B E _ _ _ _ f s n G hb hn hc hk _ ih I _ M
    exact .call M hn hc hk ih

theorem Laboratory.realized (h : Laboratory D cap S true S R₁) (hS : 0 ≤ S)
    {a : Col B} (ha : weight a = 1) :
    Realized cap S n (fun J => (R₁ (project a) (fun _ => J)).1)
      (fun J => (R₁ (project a) (fun _ => J)).2) := h.reduced.realized hS ha

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
