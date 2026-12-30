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

public import Papers.quantum_learning_and_measurement.StopBridgeMachineCoin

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

namespace Loop.Campaign
open Engine
variable {U : Campaign D H cap S}

open Build
variable {b k L : ℕ} {Q : ℝ} {perfect : Bool} {M : Set ℝ}


/-- `trials` is given by `{c : ℝ | ∃ S, c ∈ fixed true A k S (Weak.miss (dim D))}`. -/
def trials (A : Mat (D × D) → Prop) (k : ℕ) :=
  {c : ℝ | ∃ S, c ∈ fixed true A k S (Weak.miss (dim D))}

theorem trials_lower [Nonempty D] (ha : Physical A') (h : c ∈ trials A' k) :
    ∃ n S, Weak.miss (dim D) ∈ Risk.misses A' k n S ∧ (n:ℝ) ≤ c := by
  obtain ⟨S,H,U,n,p,h,hu,hp,hc⟩ := h
  have he : p = 1 := hp
  exact ⟨n,S,misses_eq ha k n S ▸ (show Weak.miss (dim D) ∈ misses A' k n S from
    ⟨H,U,h,he ▸ hu⟩),hc⟩

theorem trials_upper [Nonempty D] (ha : Physical A')
    (h : Weak.miss (dim D) ∈ Build.levels A' b k L S n) : (n:ℝ) ∈ trials A' k := by
  have hu := Build.subset ha h
  rw [← misses_eq ha] at hu
  obtain ⟨H,U,h,he⟩ := hu
  exact ⟨S,H,U,n,1,h,he,rfl,le_rfl⟩

theorem broad (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J) :
    Weak.range ε Resources.constant (trials A' (Fintype.card D)) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  have hp : Physical A' := fun J hj => (ha J hj).1
  apply Weak.range_of Resources.constant_pos hs.range hs.upper
  · exact trials_upper hp (Weak.unrestricted ha hs.range hs.upper)
  intro x hx
  obtain ⟨n,S,h,hn⟩ := trials_lower hp hx
  exact (Weak.necessary hs h).trans (mul_le_mul_of_nonneg_left hn Resources.constant_pos.le)

theorem small (hs : Standard A' ε) (ha : ∀ J, A' J → ChannelFault D ε J)
    (hd : 1 / ε ^ 2 ≤ dim D) :
    Weak.range (ε^2) (2*Resources.constant) (trials A' 1) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := hs.size;omega)
  have hp : Physical A' := fun J hj => (ha J hj).1
  have hc := mul_pos (by norm_num : (0:ℝ) < 2) Resources.constant_pos
  have he := hs.range
  apply Weak.range_of hc (by positivity) (by nlinarith [hs.upper])
  · exact trials_upper (b:=2) (L:=1) (S:=0) hp ⟨0,Weak.qubit ha he hs.upper⟩
  intro x hx
  obtain ⟨n,S,h,hn⟩ := trials_lower hp hx
  exact (Weak.qubit_necessary hs h le_rfl hd).trans (mul_le_mul_of_nonneg_left hn hc.le)

end Loop.Campaign
end Sequential
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
