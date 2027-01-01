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

public import Papers.quantum_learning_and_measurement.StopBridgeProductRisk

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

namespace Product
open QuantumLearning.StopBridge
variable {J : Mat (D × D)} {X₀ : Mat B} {G₀ : Mat C} {D₀ E₀ : Type}
  {W₀ : Matrix C B ℂ} {u₀ : Col B} {R : ℕ → Mat (D × D)}

variable {B' Y' : I → Type} [∀ i, Fintype (B' i)] [∀ i, DecidableEq (B' i)]
  [∀ i, Fintype (Y' i)] {R' : ∀ i, Matrix (B' i) B ℂ} {G' : ∀ i, Flow D (B' i) (Y' i)}
  {F' : Flow D (D × E) Y} {M' : Matrix Y B ℂ}

variable {P P₀ : Mat (D × D) → ℝ} {A' : Mat (D × D) → Prop}



variable {perfect : Bool} {M : Set ℝ} {F₀ : Bool → Mat (Slots n D)}


/-- `range` is given by `0 < r ∧ x / 1752193 ≤ -log r ∧ -log r ≤ 24 * π * x`. -/
def range (x r : ℝ) :=
  0 < r ∧ x / 1752193 ≤ -log r ∧ -log r ≤ 24 * π * x

theorem lower_log (h : exp (-d) ∈ M) (hp : 0 < sInf M) :
    d ≤ -log (sInf M) := by
  have hb : BddBelow M := by
    by_contra h'
    exact hp.ne' (Real.sInf_of_not_bddBelow h')
  have hh := log_le_log hp (csInf_le hb h)
  rw [log_exp] at hh
  linarith only [hh]

theorem every_channel (hd : 2 ≤ Fintype.card D) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    range (Short.scale (Fintype.card D) n ε) (Noise.risk D n ε) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hp := (exp_pos _).trans_le (Noise.risk_sandwich n (Noise.available D) hd he he').1
  exact ⟨hp,lower_log (channel_possible hn he he') hp,Noise.joint_exponent n hd he he'⟩

theorem every_unitary (ho : ordinary D ε) (hn : 0 < n) :
    range (Short.scale (Fintype.card D) n ε) (Short.risk D n ε) := by
  have hD : Nonempty D := Fintype.card_pos_iff.mp (by have := ho.1;omega)
  have hp := (exp_pos _).trans_le (Short.risk_sandwich ho n).1
  exact ⟨hp,lower_log (unitary_possible hn ho.2.1 ho.2.2.1) hp,Short.each_budget ho n⟩

theorem every_qubit (hd : Fintype.card D = 2) (he : 1 / 2 < ε) (he' : ε < 1) (n : ℕ) :
    0 < Short.risk D n ε ∧ n * Arc.rate ε ≤ -log (Short.risk D n ε) ∧
      -log (Short.risk D n ε) ≤ 60 * Arc.rate ε * n := by
  obtain ⟨hp,hh⟩ := Arc.joint_exponent hd.ge he he' n
  have he₀ : 0 ≤ ε := by linarith
  exact ⟨hp,lower_log (by rw [qubit_rate he₀ he'];exact qubit_upper hd he₀ _) hp,hh⟩

theorem every_perfect (hd : Fintype.card D = 2) (hn : 0 < n) :
    0 ∈ Short.misses D n 1 ∧ Short.risk D n 1 = 0 := by
  have hp := qubit_upper hd zero_le_one n
  rw [one_pow,sub_self,zero_pow hn.ne'] at hp
  refine ⟨hp,IsLeast.csInf_eq ⟨hp,?_⟩⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D by omega)
  have hv := shift_qualifies (ε:=1) hd.ge i (show ‖(-1:ℂ)‖ = 1 by simp)
    (by rw [show (-1:ℂ)-1 = -(2:ℂ) by ring,norm_neg,Complex.norm_ofNat,mul_one])
  rintro η ⟨H,hH,_,hc⟩
  exact (law_nonneg hH _ true).trans (hc _ hv)

end Product
end Build
end Cuts
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
