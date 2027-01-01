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

public import Papers.quantum_learning_and_measurement.StopBridgeCoinPad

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

namespace Build
open Bits
variable {B₀ C₀ Z₀ : Type} [Fintype B₀] [DecidableEq B₀] [Fintype C₀] [DecidableEq C₀]
  {b k j t L : ℕ} {Q s d p : ℝ} {fresh : Bool}
  {P₁ P₂ : Mat (D × D) → Mat B → ℝ} {J : Mat (D × D)}
  {V : I → Matrix C B ℂ} {U : Run D Y}

variable {P R : Mat (D × D) → ℝ}

open Phase.Certification.Finite
variable {A : Type} [Fintype A] [DecidableEq A] {r₀ : Ket D} {V₀ : Matrix D A ℂ}
  {K : I → Mat D} {o : Aux D → Lab A} {ρ : Mat (Lab A)}

variable {A' : Mat (D × D) → Prop} {M : Set ℝ} {v₀ u₀ : ℝ}

variable {perfect : Bool}

namespace Coin
variable {R₀ : Run D X} {T₀ : X → ℝ}


/-- `Lottery` in the companion construction. -/
def Lottery (b k L : ℕ) (S Q p : ℝ) (n : ℕ) (P : Mat (D × D) → ℝ) :=
  ∃ (Y : Type) (_ : Fintype Y) (U : Run D Y) (T : Y → ℝ) (F : Y → Bool),
    Schedule D b k L S Q U ∧ (∀ y, U.length y = if F y then n else 0) ∧
    (∀ y, F y = false → T y = 1) ∧ (∀ y, T y ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ J, Channel J → accept (U.output J) (fun y => if F y then 1 else 0) = p ∧
      accept (U.output J) T = (1-p) + p * P J ∧ costOn U J = p * n

theorem lottery [Nonempty D] (hl : 0 < L) (hs : 0 ≤ S) (hq : 0 ≤ Q)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (h : Plan b k L S Q n P) :
    Lottery b k L S Q p n P := by
  obtain ⟨Y,iy,U,T,hU,hn,ht,hf⟩ := pad_plan hl hs hq h
  obtain ⟨X,ix,R,hR,hr⟩ := pad (D:=D) hl hs hq b k 0
  refine ⟨Σ i, index X Y i,inferInstance,mix p R U,decision (fun _ => 1) T,Sigma.fst,
    valid hp hs hq hR hU,?_,?_,admissible (fun _ => ⟨zero_le_one,le_rfl⟩) ht,?_⟩
  · rintro ⟨i,u⟩
    cases i
    · exact (Nat.zero_add _).trans (hr u)
    · exact (Nat.zero_add _).trans (hn u)
  · rintro ⟨i,u⟩ hi
    cases i
    · rfl
    · cases hi
  intro J hj
  have hd : (fun y : Σ i, index X Y i => if y.1 then (1:ℝ) else 0) =
      decision (fun _ => 0) (fun _ => 1) := by
    funext ⟨i,u⟩
    cases i <;> rfl
  have h₁ {Y : Type} [Fintype Y] (x : Run D Y) (hx : x.Valid) :
      accept (x.output J) (fun _ => 1) = 1 := by
    simpa [accept] using (hx.law J hj).total
  rw [hd,acceptance hp,acceptance hp,mean hp,exact_cost hR hr hj,exact_cost hU hn hj,
    hf _ hj,h₁ R hR.adaptive.valid,h₁ U hU.adaptive.valid]
  simp [accept,add_comm]

theorem Lottery.realized (h : Lottery b k L S Q p n P) :
    Realized k S n (fun J => (1-p) + p * P J) (fun _ => p * n) := by
  obtain ⟨Y,iy,U,T,F,hU,hn,_,ht,hf⟩ := h
  exact ⟨Y,iy,U,T,hU.adaptive,ht,fun y => (hn y).trans_le
    (by split <;> simp),fun J hj => (hf J hj).2⟩

end Coin
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
