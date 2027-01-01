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

public import Papers.quantum_learning_and_measurement.StopBridgeStops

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
variable {A' : Mat (D × D) → Prop} {p : ℝ}
variable {H : Stops D} {P Q : Mat (D × D) → ℝ}

/-- `costOn` is given by `∑ y, L.output J y * (L.length y:ℝ)`. -/
def costOn (L : Run D Y) (J : Mat (D × D)) := ∑ y, L.output J y * (L.length y:ℝ)

/-- `Realized` in the companion construction. -/
def Realized (cap : ℕ) (S : ℝ) (M : ℕ) (P Q : Mat (D × D) → ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Run D Y) (T : Y → ℝ),
    Adaptive D cap S L ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧ (∀ y, L.length y ≤ M) ∧
      ∀ J, Channel J → accept (L.output J) T = P J ∧ costOn L J = Q J

/-- `Physical` is given by `∀ J, A J → Channel J`. -/
def Physical (A : Mat (D × D) → Prop) := ∀ J, A J → Channel J

theorem physical_gates : Physical (UnitFault D ε) := by
  rintro _ ⟨V,hv,rfl⟩
  exact unitary_channel _ hv.1

theorem physical_channels : Physical (ChannelFault D ε) := fun _ h => h.1

theorem Realized.risk (h : Realized cap S n P Q) (hp : Physical A')
    (ha : P (choiOp 1) = 1) (hc : ∀ J, A' J → P J ≤ η) :
    η ∈ Risk.misses A' cap n S := by
  obtain ⟨Y,hY,L,T,hl,ht,hn,hh⟩ := h
  exact ⟨Y,hY,L,T,hl,ht,((hh _ (unitary_channel _ (by simp))).1).trans ha,
    fun J hJ => ((hh _ (hp J hJ)).1).trans_le (hc J hJ),hn⟩

namespace Stops

/-- `Truncates` is given by `∀ M, Realized cap S M (H.approved M) (H.charge M)`. -/
def Truncates (H : Stops D) (cap : ℕ) (S : ℝ) :=
  ∀ M, Realized cap S M (H.approved M) (H.charge M)

theorem horizon (h : H.Truncates cap S) (hp : Physical A') (hr : H.Reliable A' η) :
    AtHorizon A' cap S η H.target := by
  intro M
  obtain ⟨Y,hY,L,T,hl,ht,hn,hh⟩ := h M
  have h1 := hh _ (unitary_channel (1:Mat D) (by simp))
  refine ⟨Y,hY,L,T,hl,ht,h1.1,(h1.2.trans (H.target_charge M)).le,?_,hn⟩
  intro J hJ
  exact ((hh _ (hp _ hJ)).1).trans_le
    ((H.truncated (hp _ hJ) M).trans (by linarith [hr J hJ]))

end Stops
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
