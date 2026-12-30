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

public import Papers.quantum_learning_and_measurement.StopBridgeKnownMeter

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




namespace Sequential
variable {f : ℕ → Ledger} {H : Type} {P₀ C₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}

namespace Loop
variable {M : Loop D H} {root h : H} {x : (M.choice h).X}
  {y : (M.record h x).X} {P : M.State h} {cuts : List ℕ} {b k L : ℕ} {Q : ℝ}

open Phase.Certification.Finite
variable {T₁ V₁ : Mat D} {T₂ : Mat B} {K₁ : Fin n → Mat (D × D)}

open Operation
variable {B₁ : Register} {Y₁ : Events} {C₁ : Y₁.X → Register}
  {M₁ : Instrument B₁ Y₁ C₁} {V₂ : Mat B₁.X}


/-- `post` in the companion construction. -/
def post (M : Loop D H) (V : Mat D) : Loop D H :=
  {M with after := fun h x => rewire (channelTail (r:=(M.extra h x).X) V) (M.after h x)}

theorem Core.post (hl : M.Core) (hv : V₁ᴴ * V₁ = 1) : (M.post V₁).Core where
  before := hl.before
  reward := hl.reward
  ready := hl.ready
  after _ _ hx hg := rewire_valid (tail_unitary _ hv) (hl.after _ _ hx hg)
  reset := hl.reset

/-- `targets` is given by `fun i => channelTarget V (K i)`. -/
def targets (V : Mat D) (K : Fin n → Mat (D × D)) := fun i => channelTarget V (K i)

theorem targets_valid (hv : V₁ᴴ * V₁ = 1) (hk : ∀ i, Channel (K₁ i)) :
    ∀ i, Channel (targets V₁ K₁ i) := fun i => post_channel (hk i) hv

/-- `Follows` is given by `∀ h P K, (M.post V).truncated b n h P K = M.truncated b n h P (targets
V K)`. -/
def Follows (M : Loop D H) (V : Mat D) (b : Bool) (n : ℕ) :=
  ∀ h P K, (M.post V).truncated b n h P K = M.truncated b n h P (targets V K)

variable {b₀ : Bool}

theorem rewire_apply {G G' : ∀ x, Reply D (C₁ x).X n}
    (he : ∀ x P K, G x P K = G' x P (targets V₁ K))
    (P : Mat B₁.X) (K : Fin n → Mat (D × D)) :
    (rewire V₂ M₁).run G P K = M₁.run G' (push V₂ P) (targets V₁ K) := by
  unfold Instrument.run Reply.average
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [he,rewire_pass]

theorem Follows.observe (hh : M.Follows V₁ b₀ n) (h : H) (x : (M.choice h).X)
    (P : Mat (M.Output h x)) (K : Fin n → Mat (D × D)) :
    (M.post V₁).observe ((M.post V₁).truncated b₀ n) h x P K =
    M.observe (M.truncated b₀ n) h x (channelTarget V₁ P) (targets V₁ K) := by
  exact rewire_apply (M₁:=M.after h x) (V₂:=channelTail V₁) (V₁:=V₁)
    (G:=fun y => (M.post V₁).truncated b₀ n (M.step h x y))
    (G':=fun y => M.truncated b₀ n (M.step h x y)) (fun y => hh (M.step h x y)) P K

theorem Follows.choose (hh : M.Follows V₁ b₀ n) (h : H) (x : (M.choice h).X)
    (P : Mat (M.Output h x)) (K : Fin (n + 1) → Mat (D × D)) :
    (M.post V₁).action b₀ (n+1) h x P K =
    M.action b₀ (n+1) h x P (targets V₁ K) := by
  rw [action,action]
  change (if M.go h x then Reply.next (E:=(M.extra h x).X) (1:Mat (M.Output h x))
    ((M.post V₁).observe ((M.post V₁).truncated b₀ n) h x)
    else Reply.finish (reward (M.approve h x) b₀)) P K = _
  rw [Loop.choose]
  split
  · refine congrArg (· + P.trace.re • ((0:ℝ),1))
      ((hh.observe h x (send (K 0) (push (1:Mat (M.Output h x)) P)) (Fin.tail K)).trans ?_)
    rw [← target_send]
    rfl
  rfl

end Loop
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
