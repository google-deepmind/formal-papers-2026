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

public import Papers.quantum_learning_and_measurement.StopBridgeReplyRange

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


theorem Finitary.mono (h : Finitary D cap S fresh s R₁) (ht : s ≤ t) :
    Finitary D cap S fresh t R₁ := by
  induction h generalizing t with
  | finish hs hp => exact .finish (hs.trans ht) hp
  | reset hs ha hg _ => exact .reset (hs.trans ht) ha hg
  | split hs hv _ ih => exact .split (hs.trans ht) hv (fun i => ih i ht)
  | call hn hc hk hw _ ih => exact .call hn hc hk hw (ih (sub_le_sub ht le_rfl))

theorem Reduced.mono (h : Reduced cap S fresh s R₁) (ht : s ≤ t) :
    Reduced cap S fresh t R₁ := by
  obtain ⟨U,hu,he⟩ := h
  exact ⟨U,hu.mono ht,he⟩

theorem Reduced.zero {R₀ : Reply D B 0} (h : Reduced cap S fresh s R₀)
    (hp : P.PosSemidef) (hj : Channel J) : (R₀ P (fun _ => J)).2 = 0 := by
  have hh := (h.in_range hp (fun _ => hj)).2
  symm
  simpa only [Set.mem_Icc,Nat.cast_zero,zero_mul,le_antisymm_iff.symm] using hh

theorem Reduced.emits (h : Reduced cap S true S R₁) (hS : 0 ≤ S)
    (hp : P.PosSemidef) (ht : P.trace = 1) {A C : Mat (D × D) → ℝ}
    (he : ∀ J, Channel J → R₁ P (fun _ => J) = (A J, C J)) :
    Executed cap S n A C := by
  obtain ⟨Y,iy,dy,a,U,ha,hu,hh⟩ := h.mixed hS hp ht
  refine ⟨Y,iy,dy,a,U,ha,hu,fun J hj => ?_⟩
  exact (hh _ hj).trans (he _ hj)

omit [∀ x, DecidableEq (C₀ x)] in
theorem Prepare.Works.integrable (hm : Reply.Recorded μ N₀ G₀)
    (hg : ∀ᵐ x ∂μ, good x) (hi : Integrable (fun x => effect (N₀ x)) μ)
    (hf : ∀ x, good x → Prepare.Works cap S fresh s (N₀ x) (G₀ x))
    (hp : P.PosSemidef) (hk : ∀ i, Channel (K i)) :
    Integrable (fun x => G₀ x (pass (N₀ x) P) K) μ := by
  apply ((Reply.pass_mass P hi).const_mul (n+1:ℝ)).mono' (hm _ hp _ hk)
  filter_upwards [hg] with x hx
  obtain ⟨F,hF,he⟩ := hf x hx
  rw [← he _ hp _ hk,← Prepare.root_trace]
  exact hF.bound (push_psd _ hp) hk

end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
